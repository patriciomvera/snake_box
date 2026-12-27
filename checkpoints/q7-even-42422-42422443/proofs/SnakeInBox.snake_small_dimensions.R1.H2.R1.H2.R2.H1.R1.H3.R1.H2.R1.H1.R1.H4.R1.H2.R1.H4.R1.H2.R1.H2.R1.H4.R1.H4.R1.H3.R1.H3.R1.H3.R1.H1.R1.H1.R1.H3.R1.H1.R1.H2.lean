import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140204511707326) (lf 7305586271203111387150) (lf 90117)) (node (lf 17044242358287) (lf 17046757502) (lf 990882084283973668) (lf 17044242358287)) (node (lf 11511308765289616048152) (lf 117653516222516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 1044959917650018318) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1646745) (lf 3211553) (lf 693635712783958036) (lf 1646745)) (node (lf 88253503491431971867082756) (lf 14630469660) (lf 990910671586295896) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 9371909862027747311674) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1022421579755667488) (lf 1876069) (lf 1876069))) (node (node (lf 1450129) (lf 3375433) (lf 6493974572352735019030) (lf 1450129)) (node (lf 12550758563) (lf 119857371365406) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 139654889193596) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 1044959920737026108) (lf 1941675) (lf 1941675))) (node (node (lf 12416393367) (lf 3473789) (lf 8117423161029972967450) (lf 12416393367)) (node (lf 62125695688745) (lf 9372080991117006307372) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995510293) (lf 9372081014206750490710) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 7969687071156861091852) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204359) (lf 3195139) (lf 7010483402019495477262) (lf 1204359)) (node (lf 105014166282391) (lf 1117010364392734806) (lf 7969840213335401267248) (lf 105014166282391)) (node (lf 105016045559987) (lf 1144052852273938484) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 1022424877485293588) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476885643) (lf 3440941) (lf 8117306064141126238228) (lf 11476885643)) (node (lf 88858040197222780681601030) (lf 119852807913500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 13825343566) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1022435873675477028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 3178841) (lf 792716004097916950) (lf 12013756563)) (node (lf 103915460059277) (lf 963857187447930910) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832722117) (lf 9150566958536455831630) (lf 14832722117) (lf 14832722117)) (node (lf 1941733) (lf 1044959921408114758) (lf 1941733) (lf 1941733))) (node (node (lf 85232590831888008332066826) (lf 1089564) (lf 7010501426313609642016) (lf 85232590831888008332066826)) (node (lf 3959857203) (lf 125356003328046) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 9298194966416557129828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 7010501415318493364236) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3244301) (lf 7010609502809062080526) (lf 1613957)) (node (lf 10625473221738958618640) (lf 10603446300) (lf 8560136028093227171896) (lf 10625473221738958618640)) (node (lf 68723570860085) (lf 9371873831031705026614) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 1022424877619511318) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 43433863667727) (lf 3359031) (lf 7231952420594004721684) (lf 43433863667727)) (node (lf 2751782949) (lf 1144034160575987740) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 126458199326806) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 846773493613166640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 47832447049751) (lf 3424613) (lf 990874387702579222) (lf 47832447049751)) (node (lf 26941189316623) (lf 8412724190796216795166) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 1135026961187029076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17114718439) (lf 8117206980551277395980) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 95666572230702) (lf 7969822190140798730272) (lf 18143888236557)) (node (lf 93091568025198314593337364) (lf 9298122879135705120814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 1022401787203895308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 7010609501709550452748) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335897) (lf 3211543) (lf 6789077440436839301140) (lf 335897)) (node (lf 3422871587) (lf 123151745187868) (lf 8117459208518689669180) (lf 3422871587)) (node (lf 34638576148527) (lf 119859250413626) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800609) (lf 1130506870898262042) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1140973581) (lf 3309887) (lf 8560181044298291658772) (lf 1140973581)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 138553498501216) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 738675007592628250) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 11543412780) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159128375440) (lf 9150566962934502342742) (lf 123159128375440) (lf 123159128375440)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 51129237020685) (lf 15033491552) (lf 891800693458386976) (lf 51129237020685)) (node (lf 105015777091735) (lf 1144016568389681204) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843141784) (lf 1022399588314824718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389369917) (lf 5682263785514463297550) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 155659) (lf 8523849849) (lf 8559964868217642598414) (lf 155659)) (node (lf 52228882915343) (lf 113258758275150) (lf 8117360117232259432486) (lf 52228882915343)) (node (lf 136351858475176) (lf 1026938369496236084) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 1022407285298987028) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1006739467) (lf 3195173) (lf 6789122476433113088020) (lf 1006739467)) (node (lf 125905424130211) (lf 917532) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551833759) (lf 9371954898024021098554) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304280612) (lf 1022438072430329888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3422724115) (lf 3490127) (lf 7231844335302459260950) (lf 3422724115)) (node (lf 26941055131661) (lf 10604118046) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521035) (lf 1117005965339295822) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1022438074443595838) (lf 1859787) (lf 1859787))) (node (node (lf 14563877013) (lf 3383707) (lf 8560172040397571784730) (lf 14563877013)) (node (lf 11216124826914795094032) (lf 100067235512366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726246480931749908) (lf 8486529214475047567450) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 6125039685380314759180) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597579) (lf 3416479) (lf 720654012013346830) (lf 1597579)) (node (lf 105014032031887) (lf 1035951068658057312) (lf 7305766433879904206896) (lf 105014032031887)) (node (lf 103916399648923) (lf 9297996782744185028662) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 990873288526495764) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 24740957921293) (lf 3457327) (lf 6936723450620822208532) (lf 24740957921293)) (node (lf 127005338443943) (lf 7516880924) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 14362001492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1044959919126413348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190542357) (lf 3342681) (lf 828744801116946454) (lf 46731190542357)) (node (lf 130304812916909) (lf 8412679154799943008286) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941701) (lf 9298167932724164952142) (lf 1941701) (lf 1941701)) (node (lf 1941677) (lf 124809066037336) (lf 1941677) (lf 1941677))) (node (node (lf 120407194820755) (lf 5637373959) (lf 6494001599448057430048) (lf 120407194820755)) (node (lf 12282388643) (lf 138550143057966) (lf 12282388643) (lf 12282388643)) (node (lf 118761685926086) (lf 1135033558256975974) (lf 118761685926086) (lf 118761685926086)) (node (lf 7986798647) (lf 8117315066942334484492) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3211535) (lf 855762000834707470) (lf 319495)) (node (lf 10625756950164884619280) (lf 981871586225405980) (lf 7969885253729721565240) (lf 10625756950164884619280)) (node (lf 33538661785629) (lf 8412724203990356328502) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 124804636852246) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81605370723245044590043142) (lf 3178809) (lf 8560117993903508357140) (lf 81605370723245044590043142)) (node (lf 3288670245) (lf 125351842578460) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 139652339056726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 1022424879364341808) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 84023517546408279848181766) (lf 3424615) (lf 6125039693076896153626) (lf 84023517546408279848181766)) (node (lf 61026049777679) (lf 9150611968144450551838) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 1144037459110920276) (lf 16040714439) (lf 16040714439)) (node (lf 17114718383) (lf 5682263784414951669772) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025429) (lf 12214919222) (lf 7010609512704666730528) (lf 33537051025429)) (node (lf 31339772796967) (lf 9298167915131978907694) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297449857048) (lf 1022413881831981068) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121530463204868280) (lf 8560136003903971360780) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1187975) (lf 3326231) (lf 8117243013746342936596) (lf 1187975)) (node (lf 12013838499) (lf 138546787024924) (lf 990895278423507004) (lf 12013838499)) (node (lf 69823216705583) (lf 136351925076026) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1022438072027676698) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473613) (lf 3178821) (lf 990873288190951444) (lf 3288473613)) (node (lf 8560118009301034123428) (lf 1026907583170379806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 136354743648356) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1022438074040942648) (lf 892971) (lf 892971))) (node (node (lf 1253401) (lf 3424627) (lf 6936768489915630878746) (lf 1253401)) (node (lf 105015105872015) (lf 125355869110316) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1008923971792142422) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 7231799293808627335180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663780156267462668) (lf 15436144742) (lf 8560262115688654241824) (lf 85837127663780156267462668)) (node (lf 855785096552530070) (lf 14630469684) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51133398278171) (lf 1022407284896333838) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104127525053) (lf 6789068429939049660430) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548883) (lf 8523817057) (lf 7010456380421731205134) (lf 548883)) (node (lf 52231030431767) (lf 9060614228) (lf 846767995719483430) (lf 52231030431767)) (node (lf 136351858360472) (lf 119854284357684) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605853) (lf 792714906532446228) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1812062219) (lf 3326245) (lf 8117288049742616723476) (lf 1812062219)) (node (lf 8412490009117514285188) (lf 113255335444508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 9372062984415078187066) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 134705812644005) (lf 1044959918857977888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5570224147) (lf 3473749) (lf 720658410059857942) (lf 5570224147)) (node (lf 59926672416781) (lf 927828390294700062) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 8265105228598277226574) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3506559) (lf 8117540254620284813338) (lf 1269787)) (node (lf 797232803100295312) (lf 837765195719196718) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317923927) (lf 8486529217773582450784) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852433461) (lf 7010483400919983849484) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 6936768483318561112078) (lf 7158066364012550996100)) (node (lf 855771900802187414) (lf 1035953267681312868) (lf 882802290296651824) (lf 855771900802187414)) (node (lf 9224227824150620029098) (lf 119858981978166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 1044959918052671508) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9887652997285959254020) (lf 3211569) (lf 7010555462912068419604) (lf 9887652997285959254020)) (node (lf 127005875298467) (lf 1008923970718318620) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940559313576148996) (lf 15435874388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071984270166999238) (lf 1022421580158320678) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83418980732527781374738436) (lf 3473755) (lf 8117414151631694954518) (lf 83418980732527781374738436)) (node (lf 6936768500368374268044) (lf 9371909846634584522782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1941645) (lf 1144027563506401358) (lf 1941645) (lf 1941645)) (node (lf 7584211023) (lf 1044959922884509788) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073868947) (lf 927828393717252126) (lf 6936768493214165762080) (lf 120409073868947)) (node (lf 837769598262853778) (lf 8265069182209072152622) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211594469526) (lf 1135043453861691504) (lf 118211594469526) (lf 118211594469526)) (node (lf 66528440164409) (lf 7305703363693911605260) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1368199) (lf 3408145) (lf 8560181040999756775438) (lf 1368199)) (node (lf 88521290481808) (lf 94561490010140) (lf 990893079400251448) (lf 88521290481808)) (node (lf 139100906021037) (lf 1035927977370370102) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 1022405086678351898) (lf 1843297) (lf 1843297))) (node (node (lf 113810124955787) (lf 3359035) (lf 8117414150532183326740) (lf 113810124955787)) (node (lf 7046832169) (lf 1135033558256893980) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 14630649946) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 1022438073504071728) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 100615985504407) (lf 3309929) (lf 7010483408616565243930) (lf 100615985504407)) (node (lf 91277957943850287122137102) (lf 9372062969021915398174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1117019159478976596) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 6789068428839538032652) (lf 7584194665) (lf 7584194665))) (node (node (lf 51131384569883) (lf 12483354682) (lf 846764697184600096) (lf 51131384569883)) (node (lf 65424767508519) (lf 12214255668) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903762043081) (lf 1022424876948422668) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007707) (lf 8560172032700990390284) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3277083) (lf 6125012668180596998164) (lf 1187973)) (node (lf 8338730055520019054755) (lf 1144014369366392860) (lf 990896377935134782) (lf 8338730055520019054755)) (node (lf 69823216672799) (lf 927843785336537146) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 1044959918455324698) (lf 1859683) (lf 1859683))) (node (node (lf 10805715087) (lf 3293509) (lf 6493947550754970746902) (lf 10805715087)) (node (lf 3959808043) (lf 102265185058846) (lf 3959808043) (lf 3959808043)) (node (lf 1646791) (lf 136354877866086) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 1022421581634715708) (lf 909355) (lf 909355))) (node (node (lf 5972893719) (lf 3252619) (lf 6936804518712649908250) (lf 5972893719)) (node (lf 7010555477762724118670) (lf 139649520484396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 1026938370301657174) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8559964867118130970636) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121435) (lf 1106032) (lf 6789194542823244169252) (lf 34636831121435)) (node (lf 31339772813353) (lf 917556) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1022418280012775438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 8559955861018387841038) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 8389533793) (lf 6125039686479826386958) (lf 1204357)) (node (lf 88521357615255) (lf 1008923973335646294) (lf 8560118009296671146032) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 1144039658134208564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 828743703551475732) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13624254603) (lf 3260711) (lf 6936714443421567451156) (lf 13624254603)) (node (lf 1368103) (lf 113257214492700) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 119860592590926) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1022420480512458788) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161191059) (lf 3408215) (lf 6789149499130388987926) (lf 14161191059)) (node (lf 90673421238057828838834188) (lf 927828392173748254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 9298122896727891165262) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1130531062973005892) (lf 8389501029) (lf 8389501029))) (node (node (lf 50031738724379) (lf 8926396423) (lf 8560280126788628873242) (lf 50031738724379)) (node (lf 97318457376912) (lf 11677630510) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 1135030259722092640) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 8560009903114404757516) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 565253) (lf 3260681) (lf 792711606051405838) (lf 565253)) (node (lf 1318945) (lf 139646433361927) (lf 1044931877553291312) (lf 1318945)) (node (lf 9224227823600260169882) (lf 136351656640566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 1022408384944848918) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 774698310208405636) (lf 3375413) (lf 8117360107336654782484) (lf 774698310208405636)) (node (lf 8486322021408760414342) (lf 1008926169741606940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026930679425286276) (lf 17046683732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1022438072832983078) (lf 1908841) (lf 1908841))) (node (node (lf 83572884127876) (lf 3318163) (lf 882787996645490710) (lf 83572884127876)) (node (lf 8707709974640019669132) (lf 981871587702292510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1135024762163740756) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 5682236762817187397644) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983952621714) (lf 1026915279751708679) (lf 792721501656055840) (lf 981886983952621714)) (node (lf 31339638464533) (lf 1135002771931168814) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 124807724097604) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 6936804511016068513804) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335877) (lf 3277077) (lf 1044913185855619086) (lf 335877)) (node (lf 1008894837821472912) (lf 1008901980485435420) (lf 855787289602146364) (lf 1008894837821472912)) (node (lf 138551150198956) (lf 9372080996614564446262) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 1022413882771505178) (lf 6510338137) (lf 6510338137))) (node (node (lf 7600842263877932630150) (lf 3506491) (lf 855765299369590804) (lf 7600842263877932630150)) (node (lf 12416524455) (lf 1144050653250650140) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 125359358771296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1130531061630828592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171532435) (lf 3457387) (lf 8117288053041151606810) (lf 118208171532435)) (node (lf 105015240155303) (lf 1144008871808237612) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101190345) (lf 1144050653250650196) (lf 15101190345) (lf 15101190345)) (node (lf 958563) (lf 7969660049559096819724) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 1106004) (lf 7305793446681575456800) (lf 33537319477261)) (node (lf 93696104730988573316399126) (lf 1116992771199516724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570696) (lf 124803965763596) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056411) (lf 990868890144440332) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3408159) (lf 7010456383720266088468) (lf 1253521)) (node (lf 55528894275619) (lf 1144016568389681180) (lf 1044942872669569092) (lf 55528894275619)) (node (lf 105015911309487) (lf 1116994970223018042) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 1130500274231050272) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 3227975) (lf 7305604289999667413014) (lf 11879456909)) (node (lf 11611234443) (lf 9371783745845017919518) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 16912449648) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1022438074309378108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825475609) (lf 3375485) (lf 7010609509406131847194) (lf 3825475609)) (node (lf 8781505959783715618958) (lf 9371909854331165917228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 9371981935014948159574) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 6789095450437302304780) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165847) (lf 16912539772) (lf 7231952429390097743908) (lf 52229017165847)) (node (lf 11511025036863824265240) (lf 963883575726948404) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 1022425976594284558) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800639) (lf 6789077437138304417806) (lf 8523800639) (lf 8523800639)))))) (node (node (node (node (node (lf 286725) (lf 17114808510) (lf 7969669057857863204878) (lf 286725)) (node (lf 34636696870935) (lf 963883579015348302) (lf 1044925280483524644) (lf 34636696870935)) (node (lf 136901614297257) (lf 136347495596084) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126020317460381850) (lf 1022399588717477908) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1646761) (lf 3244321) (lf 8559982885914686996500) (lf 1646761)) (node (lf 88255274378863047984037892) (lf 15033171996) (lf 8560280160873489334360) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 9298140900131284402234) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1204243) (lf 3408207) (lf 6789122477532624715798) (lf 1204243)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 963883575726997582) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1022424880303865918) (lf 1958115) (lf 1958115))) (node (node (lf 14563877015) (lf 3506557) (lf 855768597904474138) (lf 14563877015)) (node (lf 62125695672361) (lf 11677368366) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 1008926170815397978) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131093) (lf 8117261023746805940236) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1335431) (lf 3227907) (lf 7231844330904412749838) (lf 1335431)) (node (lf 105014166282383) (lf 1144031962157006934) (lf 8117414165925346115632) (lf 105014166282383)) (node (lf 105016045559979) (lf 102266795671606) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553499295962) (lf 1022425976996937748) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 13624369291) (lf 3457325) (lf 738671709057744916) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 123151745450012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 136353267253326) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 990882084619517988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161240211) (lf 3211609) (lf 8560081966206000955414) (lf 14161240211)) (node (lf 103915728511141) (lf 1026907583170641950) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624713357) (lf 9298140911126400680014) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 1130531063107223622) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590957989897477251090) (lf 229383) (lf 8117306070738196004896) (lf 85232590957989897477251090)) (node (lf 3557187619) (lf 126455514972206) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1135032458745348196) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 8117306059743079727116) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1105927) (lf 3260685) (lf 8117414147233648443406) (lf 1105927)) (node (lf 87046200935750735069642768) (lf 927828389891653660) (lf 7969876246530466807864) (lf 87046200935750735069642768)) (node (lf 33539064438813) (lf 1035927976699134006) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 1022425977131155478) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81604190059559036492267526) (lf 3408183) (lf 7969822183543728963604) (lf 81604190059559036492267526)) (node (lf 3288670247) (lf 1135030259721961500) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 14362214486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 1022420481317765168) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84022336846697872777953286) (lf 3457381) (lf 8560280124589605617686) (lf 84022336846697872777953286)) (node (lf 34637904994319) (lf 1008893185466564638) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 1144034160575987796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 639588119208902668) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 1089588) (lf 8117396142730743578656) (lf 33537319477275)) (node (lf 93091568025196665124454420) (lf 9371909855430677545006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297584173080) (lf 1022405085738827788) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905574121688) (lf 7969840193544191967244) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 598041) (lf 3227927) (lf 6936651393026784149524) (lf 598041)) (node (lf 87650737709102135901454371) (lf 125351036878876) (lf 891816086621175868) (lf 87650737709102135901454371)) (node (lf 34638576148511) (lf 123157785346106) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321697) (lf 1022421579353014298) (lf 6510321697) (lf 6510321697))) (node (node (lf 2214731791) (lf 3350935) (lf 8117540251321749930004) (lf 2214731791)) (node (lf 12416589993) (lf 819741997224329246) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 139653010145376) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 972878681226281016) (lf 893027) (lf 893027))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 6936723453919357091866) (lf 7896026202252887867526)) (node (lf 131403519221903) (lf 117659287601196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 5903633720499123699724) (lf 811091) (lf 811091))) (node (node (lf 51131384569877) (lf 15301910628) (lf 8560181050895361425440) (lf 51131384569877)) (node (lf 101717107859607) (lf 13825065012) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454455960) (lf 1022401787338113038) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 114852565098911132447113276) (lf 5903624714399380570126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286731) (lf 8523849841) (lf 5903651735997144842254) (lf 286731)) (node (lf 52231030431771) (lf 1144027564110495822) (lf 8560081975002093977638) (lf 52231030431771)) (node (lf 136351858475160) (lf 1117010363385823284) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332555816989) (lf 1022408384810631188) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1812045835) (lf 3227941) (lf 6936696429023057936404) (lf 1812045835)) (node (lf 125905692565667) (lf 16643981340) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551768223) (lf 8486529196882861523002) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 1130524463487221792) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5570207763) (lf 3375445) (lf 7305631311597431685142) (lf 5570207763)) (node (lf 24741897609229) (lf 136350046027806) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 1135020364117213262) (lf 1695947) (lf 1695947)) (node (lf 1859755) (lf 124807321206846) (lf 1859755) (lf 1859755))) (node (node (lf 12416458905) (lf 3408255) (lf 8117459189826991996954) (lf 12416458905)) (node (lf 11216124826914660876304) (lf 8486322024702932336686) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 1144034160576168026) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8560009904213916385294) (lf 1335443)) (node (lf 105014031999119) (lf 1117015861816655968) (lf 8117423173124600873008) (lf 105014031999119)) (node (lf 103916399583387) (lf 113261912113206) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034719) (lf 1022438071625023508) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 80999653353768227677749252) (lf 3506479) (lf 747678908312502292) (lf 80999653353768227677749252)) (node (lf 127005875314855) (lf 136347495596060) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 14630469716) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1022413883576811558) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3359067) (lf 7010609507207108591638) (lf 46732801155093)) (node (lf 103915460010125) (lf 8486466131094915432478) (lf 103915460010125) (lf 103915460010125)) (node (lf 1613965) (lf 9371954909019137376334) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 1044959922616074328) (lf 1957999) (lf 1957999))) (node (node (lf 102815008776331) (lf 123154228576284) (lf 6789149504627947126816) (lf 102815008776331)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 118761685926038) (lf 1144040757645934694) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986667575) (lf 747674510265991180) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3244303) (lf 8560172033800502018062) (lf 581639)) (node (lf 10625756950164750401552) (lf 1008893184392282140) (lf 891813887597920312) (lf 10625756950164750401552)) (node (lf 68723570810925) (lf 1008906379606097974) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 137998776385558) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 81605370723245044522893318) (lf 3227961) (lf 7010609506107596963860) (lf 81605370723245044522893318)) (node (lf 3825541157) (lf 1117018059967332380) (lf 3825541157) (lf 3825541157)) (node (lf 118211393167559) (lf 123159932829786) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 1022425978875985968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 3457383) (lf 6493974574551758274586) (lf 84023517546408279781031942)) (node (lf 91276186993368266130636814) (lf 1134993975838375966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893165199) (lf 1035953265466703956) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 5903624713299868942348) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129237069845) (lf 100064618512438) (lf 7231970441589584003104) (lf 51129237069845)) (node (lf 34638441930791) (lf 1144009971320356910) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 1022418279878557708) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904768684216) (lf 8117423153333391573004) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1253511) (lf 3162395) (lf 675621314274443284) (lf 1253511)) (node (lf 11476983971) (lf 139646432870428) (lf 8560280145480326545468) (lf 11476983971)) (node (lf 69823216705567) (lf 138550948364346) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304993) (lf 1130524463084568602) (lf 15101304993) (lf 15101304993))) (node (node (lf 3288604689) (lf 3195205) (lf 8560280123490093989908) (lf 3288604689)) (node (lf 3154485291) (lf 86868935213086) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 138553766936676) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 990893081346408504) (lf 909411) (lf 909411))) (node (node (lf 1677910037) (lf 3473779) (lf 7305703371390492999706) (lf 1677910037)) (node (lf 131404458746023) (lf 11543642156) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698602707) (lf 9298167937122211463254) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 7305586270103599759372) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 917509) (lf 990879885260718112) (lf 1302559)) (node (lf 828762948696850582) (lf 15033172020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909905947) (lf 1022408384407977998) (lf 52232909905947) (lf 52232909905947)) (node (lf 1139548161054703836) (lf 6936642382528994508814) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548899) (lf 8523751521) (lf 7231817309306648477710) (lf 548899)) (node (lf 52231030431759) (lf 136348368306260) (lf 8117423167627042734118) (lf 52231030431759)) (node (lf 1531963) (lf 1135026961187029044) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1130500273425743892) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 9597722763) (lf 3162407) (lf 720657310548230164) (lf 9597722763)) (node (lf 1026913085091496068) (lf 963883575726948380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1144019321196232862) (lf 9372080998813587701818) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 1022408385884373028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10134659219) (lf 3490133) (lf 8560009908611962896406) (lf 10134659219)) (node (lf 59926403915789) (lf 7896134291938117009438) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 8412679181188222074958) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 1022438074846249028) (lf 7584194661) (lf 7584194661))) (node (node (lf 32437673631771) (lf 3539327) (lf 972862188216320026) (lf 32437673631771)) (node (lf 97318457409704) (lf 9150422825756193669166) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775720983) (lf 1026943867859796064) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 7969714092754625363980) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 106501) (lf 3178761) (lf 7231916388498450808846) (lf 106501)) (node (lf 855771900802187406) (lf 126451354222599) (lf 8560172052492199690288) (lf 855771900802187406)) (node (lf 9224227824150620029082) (lf 123157516910646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 1130531059751780372) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 9887652997286160605188) (lf 3244337) (lf 7231916391796985692180) (lf 9887652997286160605188)) (node (lf 127005875364007) (lf 117655261069340) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 917588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166999206) (lf 1022424878693253158) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 846759199626461206) (lf 83418980840614172431630340)) (node (lf 8707709976289488486564) (lf 8265123216608507674654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832672909) (lf 9372062995410194464846) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 127558583386206) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868939) (lf 963857190736281630) (lf 7231916398394055458848) (lf 120409073868939)) (node (lf 31339638579221) (lf 8486430111093989425198) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1144052852273938544) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 8117360102938608271372) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3178773) (lf 972855591146553358) (lf 1630343)) (node (lf 1008894837821472912) (lf 11543085084) (lf 8560280143281303289912) (lf 1008894837821472912)) (node (lf 12685099180) (lf 9150620988537844842550) (lf 12685099180) (lf 12685099180)) (node (lf 53332690051161) (lf 1130491477735243802) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 113811198828687) (lf 3391803) (lf 846758100114833428) (lf 113811198828687)) (node (lf 7046897705) (lf 1144040757645852700) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 124806381682736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118208171548823) (lf 3359083) (lf 7231844337501482516506) (lf 118208171548823)) (node (lf 91277957943849737030778894) (lf 9372080983420424912926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071970524325265550) (lf 138546787516500) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194609) (lf 6936642381429482881036) (lf 7584194609) (lf 7584194609))) (node (node (lf 18143888187405) (lf 102262098051079) (lf 8560136014899087638560) (lf 18143888187405)) (node (lf 34638307581975) (lf 963870381587218484) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1022425976460066828) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 8117459182130410602508) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3391773) (lf 6493947549655459119124) (lf 1253509)) (node (lf 1351717) (lf 12482723868) (lf 8560262135479863541828) (lf 1351717)) (node (lf 69823216607263) (lf 9298086856935755857978) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491))) (node (node (lf 11879456911) (lf 3342661) (lf 6936669408524805292054) (lf 11879456911)) (node (lf 11745468587) (lf 837756397747126302) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 138553901154406) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1022424880169648188) (lf 811083) (lf 811083))) (node (node (lf 2214797333) (lf 3449251) (lf 8117396139432208695322) (lf 2214797333)) (node (lf 8781505959783715651750) (lf 9371873825534146887724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 9150611998930776129622) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 5903651734897633214476) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165851) (lf 16644087928) (lf 6936768495413189017636) (lf 52229017165851)) (node (lf 31339772813337) (lf 16643981364) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584816600607743361050) (lf 1022420479036063758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9335178535360133824700) (lf 5682272792713718054926) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 8121098337) (lf 6493974567954688507918) (lf 1335429)) (node (lf 88521357615247) (lf 1026938371845161046) (lf 7010609521500759752752) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 1135033558256894004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 1022420479438716948) (lf 15101305051) (lf 15101305051))) (node (node (lf 10403045515) (lf 3309863) (lf 7010501419716539875348) (lf 10403045515)) (node (lf 56628540153895) (lf 1135020364117164060) (lf 56628540153895) (lf 56628540153895)) (node (lf 5570617411) (lf 123159127523406) (lf 5570617411) (lf 5570617411)) (node (lf 8707908163813707907236) (lf 1022421580024102948) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403111059) (lf 3424599) (lf 747680007824130070) (lf 10403111059)) (node (lf 103915728511147) (lf 9150512888952648220702) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 9371909873022863589454) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 1022435875957178438) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738740763) (lf 3489890311) (lf 1044919782925385754) (lf 50031738740763)) (node (lf 97318323159184) (lf 117659421818926) (lf 97318323159184) (lf 97318323159184)) (node (lf 65426780905495) (lf 1144037459111051360) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3293449) (lf 8560081961807954444302) (lf 1155205)) (node (lf 53328528793629) (lf 139647037456496) (lf 7231970454783723536440) (lf 53328528793629)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1022413882503069718) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1171471) (lf 3424565) (lf 792714904586289172) (lf 1171471)) (node (lf 8486322024707362447494) (lf 1035947767908483100) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 124805710594086) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10000416900) (lf 3342687) (lf 891795195900248086) (lf 10000416900)) (node (lf 8707709976289488437388) (lf 9150566932148176764958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 1144031961552699476) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735119) (lf 5903597691702104670220) (lf 8523735119) (lf 8523735119))) (node (node (lf 981886983952621706) (lf 11678031918) (lf 8560081971703559094304) (lf 981886983952621706)) (node (lf 64325255864341) (lf 1144009971320127534) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 1022395190134030348) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238745) (lf 8117396131735627300876) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 204817) (lf 3293461) (lf 5682272796012252938260) (lf 204817)) (node (lf 123156108083344) (lf 426012) (lf 7969876248729490063420) (lf 123156108083344)) (node (lf 138551150198956) (lf 113262180548666) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690018337) (lf 1022418280818081818) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7600842271574581174406) (lf 3522875) (lf 8117450179329202356244) (lf 7600842271574581174406)) (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 126458870415456) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150634525732254580904) (lf 1022420481854636088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118209782145171) (lf 3506539) (lf 720660609083113498) (lf 118209782145171)) (node (lf 97318524477583) (lf 9371765739143089799212) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101190289) (lf 1144052852273938516) (lf 15101190289) (lf 15101190289)) (node (lf 1007735) (lf 8117234002149041668108) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521677) (lf 14630821978) (lf 882793494203629600) (lf 51129505521677)) (node (lf 105015777091763) (lf 12482723892) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008925627905540248) (lf 137998105296908) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 8560280119092047478796) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3490079) (lf 7305604288900155785236) (lf 1384593)) (node (lf 55528357437477) (lf 13825064988) (lf 990900775981645894) (lf 55528357437477)) (node (lf 105015911309471) (lf 1144016568389894202) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892579) (lf 1022418281220735008) (lf 1892579) (lf 1892579))) (node (node (lf 1187981) (lf 3260743) (lf 8117261029244364079126) (lf 1187981)) (node (lf 11745452195) (lf 113260301500446) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 17046683760) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1130524465366270012) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 3391869) (lf 8117414153830718210074) (lf 5973155865)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 1135024762163953750) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 6936669403027247153164) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 17046683653) (lf 7969822192339821985828) (lf 34636831121423)) (node (lf 11511308765289750364184) (lf 113257214492724) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1126020867820241098) (lf 1022435872199081998) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523604031) (lf 6936651389728249266190) (lf 8523604031) (lf 8523604031)))))) (node (node (node (node (node (lf 90119) (lf 140204511707326) (lf 8117243010447808053262) (lf 90119)) (node (lf 52228882915351) (lf 1008919575289135182) (lf 6789194543922755797030) (lf 52228882915351)) (node (lf 136901614297241) (lf 139646433132596) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 1022401787740766228) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767374980) (lf 3277089) (lf 6125039689778361270292) (lf 7379454317793767374980)) (node (lf 88255274414891845003001860) (lf 15301640220) (lf 1044953867785846872) (lf 88255274414891845003001860)) (node (lf 105015642808479) (lf 9371927876426256826426) (lf 105015642808479) (lf 105015642808479)) (node (lf 59930162274341) (lf 1022425977802244128) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1543675923) (lf 3440975) (lf 6936696430122569564182) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 125354929586206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 981897974504915022) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1022425979815510078) (lf 1958091) (lf 1958091))) (node (node (lf 10805780629) (lf 3539325) (lf 8117450182627737239578) (lf 10805780629)) (node (lf 11215841098488869093392) (lf 1116988373152989230) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 9298167939321234718810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131061) (lf 693631314737446924) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204363) (lf 3260675) (lf 7969714093854136991758) (lf 1204363)) (node (lf 87421577519247) (lf 1026943869269082208) (lf 846773493277622320) (lf 87421577519247)) (node (lf 105016045559963) (lf 837769593765707830) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 972858890016981012) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 8560027921910960783380) (lf 7453250302387237781643)) (node (lf 88859811120682653817520134) (lf 125351037141020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 138552290541646) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022438072698765348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 7305739397988488773654) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 8043744273325080887326) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832722061) (lf 9371927887421373104206) (lf 14832722061) (lf 14832722061)) (node (lf 2072813) (lf 990910671921840216) (lf 2072813) (lf 2072813))) (node (node (lf 85232590957989897477251082) (lf 1105948) (lf 738678306127511584) (lf 85232590957989897477251082)) (node (lf 3959873587) (lf 11677859886) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1144039658134306916) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 6494001588452941152268) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 122887) (lf 3293453) (lf 846754801579950094) (lf 122887)) (node (lf 10625756950164884652056) (lf 86867055984668) (lf 8117450199120411656248) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 8486466144289054965814) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 1022435872735952918) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81605370651179753903570950) (lf 3424567) (lf 8117396136133673811988) (lf 81605370651179753903570950)) (node (lf 3825541159) (lf 1144037459110920220) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 136353804124246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 846773495223779376) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 1044917583902130198) (lf 84023517438318590189256710)) (node (lf 25841409253391) (lf 9371954882630858309662) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 123152819290196) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 8559928838321111941132) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129505521691) (lf 1105972) (lf 828750298675085344) (lf 51129505521691)) (node (lf 93091568025198314593222676) (lf 9371927869829187059758) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103972048106303450790821912) (lf 1022407284762116108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905574121656) (lf 8117414146134136815628) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 598057) (lf 3277079) (lf 7231799298206673846292) (lf 598057)) (node (lf 11208532131) (lf 126450682724380) (lf 8117540273311982485564) (lf 11208532131)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 1022424877887946778) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288473615) (lf 3547567) (lf 972858889681436692) (lf 3288473615)) (node (lf 15637815465) (lf 10603626526) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 126459138850916) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1022435875017654328) (lf 1007725) (lf 1007725))) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 8117315074638915878938) (lf 7896026205551489900678)) (node (lf 96218744414351) (lf 119858310889516) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 9371927891819419615318) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 6493929530858903093260) (lf 811059) (lf 811059))) (node (node (lf 51131384569869) (lf 15301927012) (lf 8117540257918819696672) (lf 51131384569869)) (node (lf 105015642841239) (lf 688180) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1130488178395004942) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 6124985643284297842702) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548875) (lf 8523849825) (lf 6493947546356924235790) (lf 548875)) (node (lf 34636696838159) (lf 117656804573268) (lf 8560118003799113007142) (lf 34636696838159)) (node (lf 1116994424628641944) (lf 1135024762163740724) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605909) (lf 792714904921833492) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 2885787659) (lf 3260709) (lf 7010483405318030360596) (lf 2885787659)) (node (lf 125905692598437) (lf 16912449564) (lf 125905692598437) (lf 125905692598437)) (node (lf 860289795624386718) (lf 1135009369001164858) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130307766132901) (lf 124805307940896) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812127763) (lf 3391829) (lf 7969714098252183502870) (lf 1812127763)) (node (lf 33538393350181) (lf 138549069316126) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 1144027563506171982) (lf 1663171) (lf 1663171)) (node (lf 1663147) (lf 1044959920871243838) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 3441023) (lf 891797394923503642) (lf 14563942553)) (node (lf 97318524526761) (lf 819750797209681966) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721043) (lf 9372063002007264231514) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564565) (lf 6789122472035066576908) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8117315068041846112270) (lf 1597587)) (node (lf 7010483411371519295630) (lf 1144037459715145824) (lf 8560145030894435418160) (lf 7010483411371519295630)) (node (lf 105015911276699) (lf 12214501430) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 1130524462681915412) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9887580933094851559428) (lf 3522863) (lf 6789194534027151147028) (lf 9887580933094851559428)) (node (lf 100617059360931) (lf 138546787287068) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042054213) (lf 15033172052) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3391835) (lf 7305757412386998288406) (lf 46732801187861)) (node (lf 130304812884133) (lf 963857189192777758) (lf 130304812884133) (lf 130304812884133)) (node (lf 1941725) (lf 9150611994532729618510) (lf 1941725) (lf 1941725)) (node (lf 7584211047) (lf 124809334472796) (lf 7584211047) (lf 7584211047))) (node (node (lf 120407194820747) (lf 10604290078) (lf 6936723457217891975200) (lf 120407194820747)) (node (lf 12550824099) (lf 927837186387722286) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 9298276032309361573990) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2039929) (lf 6936768482219049484300) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3260687) (lf 8117459183229922230286) (lf 1171591)) (node (lf 123705863954585) (lf 1134993975837704220) (lf 8117540271112959230008) (lf 123705863954585)) (node (lf 68723570810909) (lf 8486529194683838267446) (lf 68723570810909) (lf 68723570810909)) (node (lf 105784551419033653416149022) (lf 1044959918186889238) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 113810124972175) (lf 3277113) (lf 7231970434992514236436) (lf 113810124972175)) (node (lf 7046766629) (lf 126451354222620) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 125358956118106) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1130512369932877872) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87421443301523) (lf 3506535) (lf 6789122479731647971354) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 1144001175227334686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 125351842578516) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712428351662) (lf 6124985642184786214924) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537051025421) (lf 100063074762759) (lf 7969840204539308245024) (lf 33537051025421)) (node (lf 34638441930775) (lf 9372062977818008420398) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 1022420478901846028) (lf 136904298930391) (lf 136904298930391)) (node (lf 1024123) (lf 855760901323079692) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3195163) (lf 8559964871516177481748) (lf 1384583)) (node (lf 12013854883) (lf 12214255644) (lf 8560172060188781084734) (lf 12013854883)) (node (lf 34638307647519) (lf 139650460008506) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101272225) (lf 124804905287706) (lf 15101272225) (lf 15101272225))) (node (node (lf 10035244966473436872716) (lf 3227973) (lf 1044916484390502420) (lf 10035244966473436872716)) (node (lf 3959791659) (lf 100066161770526) (lf 3959791659) (lf 3959791659)) (node (lf 12101532535098123534404) (lf 139653278580836) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1007727) (lf 124806918553656) (lf 1007727) (lf 1007727))) (node (node (lf 2214797335) (lf 3506547) (lf 8117360110635189665818) (lf 2214797335)) (node (lf 131403384938639) (lf 136350985551916) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 8117243009348296425484) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454295) (lf 1089648) (lf 8560280130087163756576) (lf 18144022454295)) (node (lf 855784546461073558) (lf 15301640244) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961290) (lf 1022413881966198798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703804) (lf 8117234003248553295886) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599345) (lf 8117261024846317568014) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 981902375571374166) (lf 1044926379995152422) (lf 86441664369572614550798350)) (node (lf 34638710399003) (lf 123152819290164) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555767837) (lf 828743701940862996) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 10403029131) (lf 3211559) (lf 8560009907512451268628) (lf 10403029131)) (node (lf 1026915284114751620) (lf 981897974504865820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019320927797406) (lf 13825114190) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 134705543946405) (lf 1022413883442593828) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403094675) (lf 3539285) (lf 738672808569372694) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 8043708244528061857822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 963883577471844430) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 124807723860036) (lf 8389533805) (lf 8389533805))) (node (node (lf 50029859676187) (lf 3277185) (lf 8560262112390119358490) (lf 50029859676187)) (node (lf 797232803100295312) (lf 9297996778346138517550) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 1035951067114553440) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 8117288045344570212364) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 172037) (lf 3211529) (lf 7305703364793423233038) (lf 172037)) (node (lf 855771900802154638) (lf 126452897808486) (lf 891809489551409200) (lf 855771900802154638)) (node (lf 9224227824150619963546) (lf 126456051843126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689936415) (lf 1022401787874983958) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 11610988683) (lf 3260721) (lf 7305703368091958116372) (lf 11610988683)) (node (lf 6715398561535624495238) (lf 1135024762163740700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565910847266820) (lf 16643981396) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1044962122311188646) (lf 1022425978204897318) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 8117423158830949711894) (lf 83418980840616371656237060)) (node (lf 8707655931444491223180) (lf 8412697169198452523038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611341) (lf 9372081009808703979598) (lf 15906611341) (lf 15906611341)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143))) (node (node (lf 837756402512576650) (lf 94561490010119) (lf 7305703374689027883040) (lf 837756402512576650)) (node (lf 33538930286629) (lf 9298086850338686091310) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 124805710831654) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032761) (lf 792710506539778060) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 139271) (lf 3195157) (lf 990869989656068110) (lf 139271)) (node (lf 123156108132504) (lf 1144008871808172060) (lf 1044936275599802424) (lf 123156108132504)) (node (lf 138551150198956) (lf 9298194941127789690934) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338141) (lf 1022407285701640218) (lf 6510338141) (lf 6510338141))) (node (node (lf 6420178585566483398790) (lf 3440955) (lf 8560136008302017871892) (lf 6420178585566483398790)) (node (lf 11342766245) (lf 136347495825436) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 138553095848026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 138000521216048) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 118209782161559) (lf 3391851) (lf 7305631313796454940698) (lf 118209782161559)) (node (lf 105015240155307) (lf 95669054717996) (lf 105015240155307) (lf 105015240155307)) (node (lf 1843407) (lf 139646433362004) (lf 1843407) (lf 1843407)) (node (lf 7584161841) (lf 7010429357724455305228) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537319477269) (lf 13825515598) (lf 8117423164328507850784) (lf 33537319477269)) (node (lf 65424633159703) (lf 1035927976698888244) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1022438071088152588) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072827) (lf 8560181039900245147660) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3490077) (lf 6789095454835348815892) (lf 1384581)) (node (lf 29140078338083) (lf 102260219002908) (lf 990899676470018116) (lf 29140078338083)) (node (lf 11732412989545260630046) (lf 9371873833230728282170) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 843875) (lf 1022408385615937568) (lf 843875) (lf 843875))) (node (node (lf 1187983) (lf 3162439) (lf 7010456384819777716246) (lf 1187983)) (node (lf 11611234467) (lf 8412553054010376405022) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1022425979681292348) (lf 811051) (lf 811051))) (node (node (lf 3825410069) (lf 3187075) (lf 828747000140202010) (lf 3825410069)) (node (lf 8781442908838841073806) (lf 8265105209906579554348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 1035945569556414550) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 6125012663782550487052) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 16644104312) (lf 8560081973902582349860) (lf 18144022421519)) (node (lf 66524279136309) (lf 16912449588) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825607806998102042) (lf 1022421578547707918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 5903633721598635327502) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 1729451534465302624) (lf 6789122473134578204686) (lf 1597573)) (node (lf 105014166282395) (lf 1035945571099918422) (lf 7231970450385677025328) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 139646433361972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218715) (lf 855765299705135124) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11476787339) (lf 3326247) (lf 7231862348601457147924) (lf 11476787339)) (node (lf 56628003266595) (lf 1144027563506122780) (lf 56628003266595) (lf 56628003266595)) (node (lf 97322144410151951708749891) (lf 125358150811726) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013723795) (lf 3473751) (lf 6936768487716607623190) (lf 12013723795)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 1810635) (lf 8265123242996786741326) (lf 1810635) (lf 1810635)) (node (lf 8389500973) (lf 1022438074980466758) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707979) (lf 102263507337244) (lf 6493992592248802672672) (lf 50031738707979)) (node (lf 1466419) (lf 119858445107246) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9372081019704308629600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 6789140486433576091660) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1220741) (lf 3326217) (lf 6936804512115580141582) (lf 1220741)) (node (lf 53328528793625) (lf 86864908501020) (lf 8117414170323392626744) (lf 53328528793625)) (node (lf 33539064504365) (lf 139650191573046) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 792716006044074006) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 25840603766799) (lf 3473717) (lf 8560081965106489327636) (lf 25840603766799)) (node (lf 8486322024707295297670) (lf 119854284357660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56629748359235) (lf 123159664394326) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10201768068) (lf 3514795) (lf 8560181045397803286550) (lf 10201768068)) (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1008926169741606996) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 6493893502061884063756) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983751221386) (lf 11678048302) (lf 6936804522011184791584) (lf 981886983751221386)) (node (lf 33538661720085) (lf 963865985285799982) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022398488668962828) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 828739303558807564) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 335889) (lf 3326229) (lf 5903633724897170210836) (lf 335889)) (node (lf 2617548835) (lf 5637570588) (lf 8117450201319434911804) (lf 2617548835)) (node (lf 16912982188) (lf 12482936890) (lf 16912982188) (lf 16912982188)) (node (lf 6510338081) (lf 846761398985261082) (lf 6510338081) (lf 6510338081))) (node (node (lf 7600842271574514024582) (lf 3244351) (lf 8560172037099036901396) (lf 7600842271574514024582)) (node (lf 11879653541) (lf 94568603549726) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 15033303136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129196200) (lf 1022421581366280248) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 118209782210711) (lf 3539307) (lf 8560009910810986151962) (lf 118209782210711)) (node (lf 131403519221927) (lf 102266124582956) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843401) (lf 8265123247394833252438) (lf 1843401) (lf 1843401)) (node (lf 974947) (lf 666609716973174796) (lf 974947) (lf 974947))) (node (node (lf 51131384602653) (lf 14630838362) (lf 8560172043696106668064) (lf 51131384602653)) (node (lf 101717107957911) (lf 963872580610506804) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570648) (lf 1044959917515800588) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 1044912086343991308) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3522847) (lf 7969687075554907602964) (lf 1646737)) (node (lf 55528894308389) (lf 688156) (lf 8560280150977884684358) (lf 55528894308389)) (node (lf 140200551866551) (lf 963872582355566650) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 1022420480244023328) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3293511) (lf 693636812295585814) (lf 11879587985)) (node (lf 12550791339) (lf 10603888670) (lf 12550791339) (lf 12550791339)) (node (lf 1777865) (lf 138555109113976) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 103360737558588) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 3416479) (lf 846761398649716762) (lf 10268893333)) (node (lf 1450033) (lf 1144008871808729132) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1144031961552912470) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 17046741118) (lf 846766896207855652) (lf 52229017165839)) (node (lf 94300641405253634983526424) (lf 1135020364117164084) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020867820241050) (lf 124804099981326) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 115457101795695841518534718) (lf 7010438366023221690382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155655) (lf 140204511707326) (lf 675618015739559950) (lf 155655)) (node (lf 34636696870927) (lf 113257214492679) (lf 6936768496512700645414) (lf 34636696870927)) (node (lf 101717040758936) (lf 981902372551442484) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555817045) (lf 1022405086275698708) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1138699) (lf 3522851) (lf 6493974571253223391252) (lf 1138699)) (node (lf 88255274414894044227608580) (lf 15435874332) (lf 1044956066809102428) (lf 88255274414894044227608580)) (node (lf 140200551833775) (lf 1008908578629353530) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280644) (lf 1022435873407041568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812111379) (lf 3457359) (lf 7010483406417541988374) (lf 1812111379)) (node (lf 1417261) (lf 126454441230366) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 1035941170838667342) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 1022435875420307518) (lf 1958059) (lf 1958059))) (node (node (lf 12416393365) (lf 3359103) (lf 882790195668746266) (lf 12416393365)) (node (lf 11216124826914795126824) (lf 1144009971319865390) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974708232082422267924) (lf 9371954915616207143002) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 8559982881516640485388) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335435) (lf 3326211) (lf 8117288046444081840142) (lf 1335435)) (node (lf 105014032031895) (lf 1026943869403299936) (lf 8560136023695180660784) (lf 105014032031895)) (node (lf 103916399648939) (lf 9150422830154240180278) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034767) (lf 1022435872601735188) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1155085) (lf 3440943) (lf 6494001592850987663380) (lf 1155085)) (node (lf 88859811120685952419553286) (lf 126450682986524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161633475) (lf 139651802185806) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 124805576376356) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1220629) (lf 3277145) (lf 7969822184643240591382) (lf 1220629)) (node (lf 103915728511117) (lf 8265105202209998159902) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810629) (lf 1008919573745631310) (lf 1810629) (lf 1810629)) (node (lf 16980484269) (lf 1022438076188426328) (lf 16980484269) (lf 16980484269))) (node (node (lf 102815008776339) (lf 8926167068) (lf 8560027928508030550048) (lf 102815008776339)) (node (lf 12550856883) (lf 136351119769646) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 9298276031209849946212) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 6936723446222775697420) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3162383) (lf 8117423154432903200782) (lf 188423)) (node (lf 10625756950164884652048) (lf 963857187447488540) (lf 8560172056890246201400) (lf 10625756950164884652048)) (node (lf 68723570860061) (lf 9371909859828724056118) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232641437727) (lf 1022438071759241238) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 81605370723237347941498886) (lf 3473719) (lf 828743701605318676) (lf 81605370723237347941498886)) (node (lf 7046766631) (lf 1035953265466703900) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1130506872374657072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 6051252716781923729434) (lf 84023517546404981246148614)) (node (lf 34637770711055) (lf 8486529181489698734110) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 1135030259721961556) (lf 13893197967) (lf 13893197967)) (node (lf 17114718415) (lf 5534689831825006821388) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944730714125) (lf 123154228576308) (lf 8560118000500578123808) (lf 15944730714125)) (node (lf 1499191) (lf 1008901981559586862) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1022408384273760268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905573990584) (lf 846753702068322316) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 79791760605869320014184452) (lf 3293463) (lf 7305586274501646270484) (lf 79791760605869320014184452)) (node (lf 11476967587) (lf 7516618780) (lf 972880879913992252) (lf 11476967587)) (node (lf 34638576082975) (lf 12483166266) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305049) (lf 1022425977399590938) (lf 15101305049) (lf 15101305049))) (node (node (lf 2214731789) (lf 3359043) (lf 8560262109091584475156) (lf 2214731789)) (node (lf 15637881001) (lf 963857187447668766) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 15301738596) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 990893079735795768) (lf 893003) (lf 893003))) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 747682206847385626) (lf 7896026205551422750854)) (node (lf 105015105904783) (lf 123156845821996) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 8412724221582542372950) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6936651388628737638412) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280084) (lf 15436128358) (lf 972865486751203360) (lf 85837127663781805736280084)) (node (lf 855785096552530086) (lf 14362001460) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52233044189211) (lf 1130491476929937422) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104664395965) (lf 6493920524759159963662) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286739) (lf 8523817073) (lf 6936669404126758780942) (lf 286739)) (node (lf 52228882882575) (lf 123154228576340) (lf 8117414160427787976742) (lf 52228882882575)) (node (lf 1116994424628641944) (lf 1144031961552699444) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 51133398294557) (lf 1022413882368851988) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 5033271307) (lf 3309861) (lf 7969714097152671875092) (lf 5033271307)) (node (lf 774711505958748292) (lf 17046683676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019321196298414) (lf 1144016568390123578) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 134705812644037) (lf 137999447474208) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3422740499) (lf 3424597) (lf 8117288050842128351254) (lf 3422740499)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 8043744299713359953998) (lf 1794251) (lf 1794251)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14564139161) (lf 3473791) (lf 8560181047596826542106) (lf 14564139161)) (node (lf 97318524526737) (lf 102266258800686) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 9372081016405773746266) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 6936696424625011425292) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 3547567) (lf 747675609777618958) (lf 1597603)) (node (lf 720663361889681550) (lf 1035953267547095140) (lf 7305793455477668479024) (lf 720663361889681550)) (node (lf 105015911211163) (lf 117659958689846) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 124804502634516) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9887652990688889487364) (lf 3178801) (lf 6936768486617095995412) (lf 9887652990688889487364)) (node (lf 127005338427555) (lf 981902372551442460) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953868501719538221060) (lf 15301640276) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 1022420480646676518) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 7969840199041750106134) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 9298122870339612098590) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810573) (lf 9371981930616901648462) (lf 1810573) (lf 1810573)) (node (lf 8523751535) (lf 138003474006108) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073901723) (lf 10604306462) (lf 8117315077937450762272) (lf 120409073901723)) (node (lf 12550824083) (lf 7896134300734210031662) (lf 12550824083) (lf 12550824083)) (node (lf 118761685827734) (lf 9372081023002843512934) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121147449) (lf 7231916387398939181068) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1237127) (lf 3326223) (lf 891790797853736974) (lf 1237127)) (node (lf 123705863954577) (lf 1144001175226662940) (lf 972878680890736696) (lf 123705863954577)) (node (lf 68723570745373) (lf 9150611981338590085174) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186910) (lf 1130531059885998102) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 96217938911371) (lf 3309881) (lf 7969840197942238478356) (lf 96217938911371)) (node (lf 3825606697) (lf 1117019159478976540) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 126458467762266) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 1022435874480783408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 118207768879251) (lf 3539303) (lf 6936696432321592819738) (lf 118207768879251)) (node (lf 91277957943850287122169870) (lf 9298275992726942973982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1117018059967332436) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211049) (lf 6493920523659648335884) (lf 7584211049) (lf 7584211049))) (node (node (lf 51129237069837) (lf 12483338298) (lf 8117414157129253093408) (lf 51129237069837)) (node (lf 31339772698647) (lf 9372080992216517935150) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 1022421578413490188) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 8117450174931155845132) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3244315) (lf 5903651739295679725588) (lf 1646727)) (node (lf 12013887651) (lf 100063074762780) (lf 8560181067388035842110) (lf 12013887651)) (node (lf 69823216672815) (lf 927843783457488954) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709823844512) (lf 137999044821018) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 9731956877) (lf 3260741) (lf 5903651740395191353366) (lf 9731956877)) (node (lf 3154468899) (lf 8486322015906839314462) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 15435956326) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387))) (node (node (lf 3825410071) (lf 3539315) (lf 792718203121172506) (lf 3825410071)) (node (lf 131404458745999) (lf 138550008840236) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 675616916227932172) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454287) (lf 917511) (lf 1044923081460269088) (lf 18144022454287)) (node (lf 1515577) (lf 15435874356) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1130500273023090702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054572732) (lf 666610816484802574) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 693632414249074702) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 1008923970718318597) (lf 6936804530807277813808) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665770) (lf 1144037459110920244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1022418280415428628) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11476770955) (lf 3227943) (lf 6493992585651732906004) (lf 11476770955)) (node (lf 1026915284316102788) (lf 1008919572671741980) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4765294659) (lf 117661569302606) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022418281489170468) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12013707411) (lf 3359063) (lf 8560027923010472411158) (lf 12013707411)) (node (lf 90673421238059478307651596) (lf 8265069173412979130398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 9150548944137946316878) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 1044959921273897028) (lf 7584194605) (lf 7584194605))) (node (node (lf 50029725442067) (lf 3309953) (lf 990876586725834778) (lf 50029725442067)) (node (lf 97318457409680) (lf 113261375242286) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 9298194964217533874272) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 720652912501719052) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 303109) (lf 3227913) (lf 8117360104038119899150) (lf 303109)) (node (lf 855771350710796430) (lf 138547525812336) (lf 8560181059691454447664) (lf 855771350710796430)) (node (lf 9224218816401005428890) (lf 12214730806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 1022407285433204758) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 11611021453) (lf 3309873) (lf 7969786154746709934100) (lf 11611021453)) (node (lf 8486285992611741450374) (lf 1144031961552699420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369543875) (lf 16912449620) (lf 15369543875) (lf 15369543875)) (node (lf 1071983720075411622) (lf 1022435873809694758) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 83572884127876) (lf 3277151) (lf 855766398881218582) (lf 83572884127876)) (node (lf 8707709976289488486540) (lf 8486484145493424947230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970471896088716) (lf 1117010363385823316) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449927759) (lf 5534662810227242549260) (lf 7449927759) (lf 7449927759))) (node (node (lf 981871590588432522) (lf 11543814188) (lf 8117360113933724549152) (lf 981871590588432522)) (node (lf 33538930286613) (lf 963865983540953134) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106603593) (lf 124807187226684) (lf 48934106603593) (lf 48934106603593)) (node (lf 8120901689) (lf 8560081960708442816524) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335879) (lf 3227925) (lf 8560280120191559106574) (lf 335879)) (node (lf 123156108132496) (lf 11677319196) (lf 8117423179721670639676) (lf 123156108132496)) (node (lf 16912982202) (lf 1144014369366868022) (lf 16912982202) (lf 16912982202)) (node (lf 53332690051105) (lf 1022408385213284378) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 7600770206283894702214) (lf 3473723) (lf 8117423157731438084116) (lf 7600770206283894702214)) (node (lf 11879653543) (lf 139646433361948) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 139652607492186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 1044959919931719728) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 100615985488019) (lf 3441003) (lf 7969714100451206758426) (lf 100615985488019)) (node (lf 97318524510351) (lf 11543150636) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695889) (lf 1135043453861691476) (lf 1695889) (lf 1695889)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51129505521685) (lf 1089620) (lf 855771896439357472) (lf 51129505521685)) (node (lf 93696104730989123407855654) (lf 100063074762804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930329) (lf 1130524462145044492) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 8117540246923703418892) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3522845) (lf 6936669407425293664276) (lf 1646725)) (node (lf 55528357404707) (lf 1008908577555300380) (lf 8560280149878373056580) (lf 55528357404707)) (node (lf 11732696719070832541726) (lf 963872580610719802) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 811075) (lf 1022413883174158368) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3211591) (lf 7231817313704694988822) (lf 10805715085)) (node (lf 12550774955) (lf 9297996769550045495326) (lf 12550774955) (lf 12550774955)) (node (lf 1646789) (lf 16643981424) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 972880880249536572) (lf 614443) (lf 614443))) (node (node (lf 5972893717) (lf 3219847) (lf 8560117997202043240474) (lf 5972893717)) (node (lf 8781505959783715651726) (lf 963864885774172204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995625029) (lf 9298194958719975735382) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 6493947545257412608012) (lf 2056371) (lf 2056371))) (node (node (lf 34636831121431) (lf 16912523388) (lf 6936804524210208047140) (lf 34636831121431)) (node (lf 66524279119913) (lf 17046683700) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1022424877082640398) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800687) (lf 6493929531958414721038) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 6936696425724523053070) (lf 1138823)) (node (lf 88521357582479) (lf 117656804786262) (lf 7305757426680649449520) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 1144050653250650164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 1022421578950361108) (lf 16980353243) (lf 16980353243))) (node (node (lf 13624270987) (lf 3375405) (lf 7969732111551181389844) (lf 13624270987)) (node (lf 56628540203047) (lf 117653516222492) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 126457662455886) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3490135) (lf 7231916392896497319958) (lf 14161207443)) (node (lf 95119232770189) (lf 9371873817837565493278) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663117) (lf 981897975981359182) (lf 1663117) (lf 1663117)) (node (lf 16980484325) (lf 124807858077766) (lf 16980484325) (lf 16980484325))) (node (node (lf 85231410240267290920763402) (lf 229381) (lf 6936714450018637217824) (lf 85231410240267290920763402)) (node (lf 3691421747) (lf 123156980039726) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 9150621013826612281444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 6936714439023520940044) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1351813) (lf 3195149) (lf 828740403070435342) (lf 1351813)) (node (lf 53328528793617) (lf 837756396002066460) (lf 846777891324133432) (lf 53328528793617)) (node (lf 33539064504349) (lf 927841584434233398) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 1022420479572934678) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 43432789811215) (lf 3522869) (lf 6936804515414115024916) (lf 43432789811215)) (node (lf 1384489) (lf 1135026961187029020) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 125358687682646) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 1022418282294476848) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1237015) (lf 3375461) (lf 972859989193064470) (lf 1237015)) (node (lf 34637904994343) (lf 9371927861033094037534) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339946054) (lf 1117012562409111636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 6936615359831718608908) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888236565) (lf 1008901982968873006) (lf 7010591498306157215776) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 9150548926545760272430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 1022399588180606988) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 8560117989505461846028) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598033) (lf 3162391) (lf 6493929535256949604372) (lf 598033)) (node (lf 2886000675) (lf 119852807651356) (lf 7969885255928744820796) (lf 2886000675)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (node (lf 6510321753) (lf 1022420479841370138) (lf 6510321753) (lf 6510321753))) (node (node (lf 1187857) (lf 3277119) (lf 8117459186528457113620) (lf 1187857)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 1022424879901212728) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 8117306067439661121562) (lf 6715326495144419672198)) (node (lf 105015240155279) (lf 113261241024556) (lf 105015240155279) (lf 105015240155279)) (node (lf 1843345) (lf 981902374027870294) (lf 1843345) (lf 1843345)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 15033475168) (lf 8117459193125526880288) (lf 33537050976269)) (node (lf 105015777091751) (lf 102262098051124) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117012018962432152) (lf 1022398488803180558) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566525) (lf 5534689832924518449166) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1384601) (lf 3178785) (lf 8117261028144852451348) (lf 1384601)) (node (lf 55528894341157) (lf 14362001436) (lf 1044943972181196870) (lf 55528894341157)) (node (lf 105015911243935) (lf 9298122885732774887482) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 1130506871300915232) (lf 1859747) (lf 1859747))) (node (node (lf 1319057) (lf 3342663) (lf 8559982887014198624278) (lf 1319057)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 1908937) (lf 139654620758136) (lf 1908937) (lf 1908937)) (node (lf 1941707) (lf 124807186989116) (lf 1941707) (lf 1941707))) (node (node (lf 10805780631) (lf 3441021) (lf 8560136011600552755226) (lf 10805780631)) (node (lf 62125695688749) (lf 9372062976718496792620) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 9372062999808240975958) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126034062429536434) (lf 7305604284502109274124) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 52231030448159) (lf 17046683655) (lf 972867685774458916) (lf 52231030448159)) (node (lf 11511308765289750265880) (lf 1144027563506122804) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126020867820175514) (lf 137998239514638) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17114808558) (lf 7231799294908138962958) (lf 17114808558) (lf 17114808558)))))))
set_option maxRecDepth 524288 in
private def p37857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387c6e781d31d014fb610d92f0a7d719ac12d51a187621dfa84dc7d305e2118420b4fa1a13646840e98fa09287250c4b188bc914325044b988a0a7d322a446b53e788ae0ce2963d2c70ed14f9613f8e98a7c70d5c1af8438a7c31c1c19a53df8b9a1f0a4a4c94912e624129eec96312854f6e0c183eaa7b311c461153d7910a092241bc971106e019a9eacae108d22bc21acc359056d4f4e0a985aaa7a31fec67149219242217e4ba885ea79f175c04253cd929624c29e5c8830491259e4be89670ed14f2612193a9a752218a9e3c33f17114f162e481312787248c42ac97710a9172627385c8a783220c12553bf895a4c7a9dec10502894eee9dd86250c4e18a468d53bba77634ac31c8d6ca77718ec31f8d10a77334743228d5ca76f35943168d24a76b18bc3198d0ea767338c665863b197920fe0c1815e8bfb17f441f53b189b2154a9d7c7a10f523162462c97311894eb63c7896992e625a43b4492592e224929d5c87f108f25d442353a992e2220a68cd3a91a32358a9d4c63b0c8a348a9d3cc6b08ca30ea9d2c94b11ad4e8e4bb883ea74305741f5539f89fa1f0a9cec0ff0109344e31d863f1a25289e4858584944b28945138084a7374a6c4615399809a0dea445c97111154e5e07a8084a72b063c04249338f4618ec2b485ef126624f446c899108361bc43fe41bb8eea4e4a0dcc1bb004a06e29c9c5cd0b55346631f8d18a7230bb4222841aa71f106c9c385f4a71b15ac25284d4a7170fb41f3811b030205829c4c3af075a4d029c3c8db11ca24d2400c7d70e8220029bac7ab26e94e1607e8258923725cc48d53838df2255429f4909927a24229c0c8e511b54dfe463894b92c6252a9bed2bb12f14dc63ed9370a6f74ce438753378cea4cda9bcc0f301ad4dde38487790c014dd60a083d8a6e71304351537188621dc43f6536f838a075c83c536d8dae4dae1718410a6d313ec042486b92ea21aa9b3c885107320e403348cb92e2232a4aac95512fa240a467c939119d167e2b4859ea6cb1ab436d495992b21be29a1c7db0efa0eb41d793430c0525ee2b88030905320a44bd5363874e20aa9b0c2fd0e1d4d7e3ed84810e92201a495c98912554ade3ed81b30a364adc3ed8303036610da9aec4d304ad4d6e08d8166a6631f6c1d39330900b16d42cf45dd8fb60e9c23d84328bb3176404085dc872f1f6c4024393872e01ec1c94805890620129acc7db0906200a9abc7db035e4a4a9aac15d07d94c560df9314a6a7145c2898030a6a3134c35b855306d203d406a46a78cea1a9a9a7c50b26014d362438800a6970b6c16a869892a719ec33f82b6906320c44a986f8a6931be41a6895512fa2292416c82d12654d1e4be892ca68b028c0d893438a3200c29a0c5110a1a00c295cd2b912594cfe01681b6a67b028c253812300614cee228872706654ce633e867f00614a9e31092a6a6031ca498048d38cf21e5c38f8698915b034c17e847f06ed20ae0ae83e88a7719d446988d7105220ac452894712b20d4c353853b0df120be41788ac914f229c4b989488817102c37c533789821a9a99ac0f907314cce37c893112c62562998c47b08614ace95987fca65f0d4c37b8540a65b0bc41d2841ea65715942ce53298e061bec3cb8698a64f063c2085325925626244bc48a992c622a2991c2b50e8a0ae2990c051056a1d1496d531f87fe019c466883992be20e298ec3ab0efe047c1f4531b893e135a1aec0510d560d7415b5319807e0b541328292a62f0f8420340b980760c9c05c531582e6041c0978245262721542fec977110106962b585fc8347069400481a2a623046408b877ea61f017402c808b015504f601e813ca61b1df42d452f38d5a13d4979530b8cf61abc387530984ca0a42983c0530946142c26a530580a20bcc17a82b6a6071c8436c51d9a3b2478c27091dca3b3139427491d8a6031f6c17b870ea5ff1d0c97ec50b0e1d4bbe17992eea5e7014497952fb80a20b640424137822a04da97cc48d0e92124297bc115030e04da97ac2f30e52143c38752f3857200bc26c52f183160942977c74506e94bb602984f501094bae20686cf05254ba6193839aa5cf1f5c3bf52e588121e5414952e386564b72970d2dd0e520cca96fc42503694b7601d80b8911325dc44452db85aa014413282b8a5b30d6402882d70575000600680050002019c261883311eb25d447a52d78aba021296ac8d312fa21e2969c46701820852968c7d50e3e1e5c3f652cf8f9e1e9423887fca59b13fc04248d1a5961f8c4bc883111a2259420b86f50ed14b2e37186e925931da420b92c792d225cc46a52c5822604ea94fc7d9253d4b0e03c85daa58315942da859ca57f1d2c2a952bd835206b401852bb9312234295cc82913154ade3be8602a5174a2c30152b5899e00c2959d29d08354ac60ae85aaa55f08c41af822ea55b19e434b52ab90c625c442552a98fb2143c30052a78e4a1fc2952c4f90f854a8e0cd841ea5431f642b5929f8a2a17ea94ac7d925294a764c5929b92fa234a94cc3a1082d4a5e27d86dca52b1454949c56b0c05102e4be89548813102c03f8408a5231f442b3860d0bd94a3e24f84ef0f2a12e2946c7d10336106a4c3c989130d4a2e2b885730061095e33d874505661ada12ac25500f2095a944c4a309b91b5e03c807f07351b5636a80830dad) (ReplayFast.packedGroup 6 0x4a66026944ea51719e49ed4997803e4ec24c4d40b271524ce3e9893292fb1f6494546e58dca4b2a34bc6790d2d25de3d3937292eb0b7c97249738fa64a8a4b8c675287125be3eb934c92db075ca0c496b8fb64f8a4b2c1d527dd258e3e9929892c3011c9de435980a20d624afc7cf27e525763e9939092b7060498b495988c24cb24abc2df080d251604a92de927b03e4974441b8fa6106a343c6730d0d04be01a812e8d4719d43514283806e0a0a142c03705090a0601b8280896300e425844af807212ba259c039096502be01980ae816300cc05840ab806602aa056c033015902ce01980b2828f011c0a34145808e05120a5c0470295052602381488287011c0a14133806a04ca061c0450185031e02280c6818b011406240cb808a032a064c04501910a8e02482a2854b012415242a180920a8209ac035026912d601c84b4850f00dc14342a780920a9a098c0350261131602584c4898f012c26344c38096130a264c04b09911a9633a86a490e725f4439490d92fa2432428c98910a112764c4849c922f26244a248fb9312245a460c989118120964af882491df257c477489992be2262446c95f1119210e4af8842916b257c45a484d92be213247cc95f11f5208e4b8882291db25c4476489792e2225a431c97110c5215e4b8885691cb25c447c426391ca098a45fc8e5117d21f6472887c90ef239443b491f927a247a489c93d122521ee49e887a90eb24f443a495192c625624a0c96312c122ee4b988ba921f25cc487493b92e62502471c8e3127523ce47188f29253238c49448ff91c623fa49cc93912a1238649c88e0916f24e445b489b9272226a447c939111d240649c8996904325dc41048eb92ee23aa436c97710d9207e4ba881e912725d4449476992de1da2473c96d0ed1221e4b5876890a325943b446f992ba1be241ec95b0df120ee4ab86f889db2404276449d91ce1272131c88704c503b642880ec80cf20f403348359076019a419c83500cd209e4198066802b209c00a4825904a0052411c823002920864108014a56711a439e87cf03320bc495948db91b623944c987fc925b190c235819b08321d9c3e7841b0dee1d8437887fd131625f449685f4882f1f4c20b441f8fa6107a20cc7d3083110763e9841c8fc71f343f147fd8f9e1ff22f8c7d10be117d63e885f48bdb1f442f645ef8fa217ba2f9c7d10be51a263398688a86b014ca1a5431809a50c241fc04f107d4de60269378a71b014c9c6435d85ae0d72990c2d526414c8e0289322817303e405c534b8cf24d2a98dc05326354cee17b933a915b1d2c456535b809e4d6a953c7d5254d4a4e3ec9292834b1f640d2530985aa4c2297bc03d25ed4bce16d92f2826f00f409b5451812a4b8a15ac05105690ade02882b68573014415c42bd80a20af226cc05309b1137602984dc89af014c26b44d580a6135226dc05309b54a26029928890071f5c40147ff8fae1ffa403c7d7100d0aee02882ba852300fc14845ff8fb217fa21cc7db0871180e3ec86028bf71f642fd46018fb218023f7c7d50fdd09c633f8270895319f4254413b807a04ea06cc04d01b1037602680dc8d6f19ec35b52c5807a4b120b0c04f02c1058e027816282cf013c0b34165809e059206dc04d01b5035602680d481af013406b4139807a04e20afc04f02bd1a6633c86988d6b19ec35a46b38cf61aca358c67b0d610a3e01f828e852f00fc14b4293807e0a4a14ac03f052912e602084b888631f6c21844338fb610ca21ac7db086910de3ed84368d3719e434d469d8cf21a723f9c7d50fe51fc63ea87f08fdb1f543f647eb8faa1faaa1bc04d286d008e01f8022a6ef1f649bb495380a2254a947c041251d25564aa86f8903f207c00a544f81aa513604e944b813e1c3aa24ccf917520dfc5b7544789b219f4252877ea88b3d8c82e81c721dd50fe3bf8125287d510e385830306021dfca20c56d0ade00c2a1fc70b287d4f160bb8039278950fe38480a5267150f69039217079e4472a1dd2610d42483aa1cc7350d4950de07a8547286150d625184d6a8671db43e15431813e035aa17c2fd08f20ddaa16c04d00a20dd2a15c7950cf21a643e282df282950a6217870ea84f1c6c13f8314a84b0e9c23d9354a83f507ca09c0530b5d4f6e33f870b05260cd2943c4052825480694392010d0649d2952c40527b61f2a34bc795254a1a5aa11c5ab28431dbc3e353b18052145c9d8541f8b5e16ac25284d6a83b3f2c86b81d323a9506e0c6825aa79f17549e75419837e074c7c15417830606043e354158f861f140c78406a827100c042541199e61304663540fa81e075c0ed8f5ca81f43a40e98fd8804701b40118292a81b3e4484681e123a9502e027805107d950268058f3b038e3f8a811d023221208048a95185a2b2443c1009026a1b7007c01081b69f9f436c8c281c71f9d0546202815107d1501e33a87390f520a7c35254058ede16943e348a7914e0d32a01c3ef0f891a2e3c387190ce61f3449f88b912f21a2c1e185810fc5228e4b188a2a803141494853ff838e39429fec03d007e386c74c83b91db54fee2608f1ea7f3452c84381c71f154a661789298a7ef45247c481c721094fd618d870e9f4300f401d803f1f414fce2b4863b0bdd241e4b18906a7e34fbc7c781c7229d4fbe0df81d31ef54f162bf93c49d03)) (q (ReplayFast.packedGroup 6 0x151c294870eabff1aa42a884d6abf7039c0198047020a20cc42a95faabfb074c05955fb83a604c2afcc107037e04c213ec27d09654c0e27a86ad26064bf426b55f791fe21a2afac57f092e12ba89dc04b008e44eaaf9c0830102101aaf8c0fb0ac1550603f9540abdf050c00782a0abdb062c12d55eb87320b8caf4c2e50f95579e27a84daabcb087440155e38e92122c40355e18e52541aaefc8f310b95776041807b0ac1576e35d84b0abb3139441b55d782021584aeac0830731574e3a282b30d65574628f85310e1d573e0bb81050b2a051aae6c54b01b1572e4a58886ab93176c2aa84d4ab8f00bc14955c582421dfaae1c1312aaa2582ae0c2e100564c44adfc691052556f6031805f00ca0a04447885b108a56ee0978009015556e63e086dcab6f1ab436c55b58b16176aad9c693097156c608381c7026124de4268936ab5f1a3c94786deab5b02840db55aba62204eaad4c089018a02b4ad3d3a31091569609795550289568e1dc812f10b2210c44680ad00160a12063c089018d21be08681a1028a218c43755a18d1e12e2acfc09301de035aacec77b07d5566e28a8602a56b5104abe85a902b24ad2accc2dd0525565e16f8290ab2b07d40b69585021a212c4318144ab27097414282a50d021a7c36d536980824da2ac8c48f01a61242ac7c56b0b5556362ba877eab1715a42b28d40ab134b1c4b15587874a2342ac2c0910189560e01a8039006e4272ac0c57d026155feabf8c1f0f223562abfc7830f0a3012abed4410b55529e3c594a6aaf71df42d5557984ba0a02abbc325052155d62218a5aaae755cc21e843f14a555ce5ae844914e555c61af80f3072155be2268a52aadb119c17892d325aa106aab5c80d19f155a617b95612a61559e09d82f72ab954863ed9520aacb062409e556385ee10d2ab0c771086d09d61d182750785557ea8e8cf8aa7f0e9ca9f555d875e10daaadc5b5025a15942c2555982fe0592aabc0f101b5555642a8860aaa71d0c3875551812a06daaa7c73d0ff955361009020aa9704b41e05549873e537a48cc3a707d120162da8565100a1e440968918aa8f0b3441c5545889e51c63c49470aa870e9ca94c47d2a5254aaaa0c079073154fe23c953d85fa10e2a9dc12d0b1154e649085c4aa6f048c2ba8029036d54d63c987c2aa67510c21855318e4e11443f6552f85660fb2a96c11b02c154ae23e8806aa531c1c21c552788d6319aa92c7270fd9548e4088cf6aa430e9c3bf551f84e612ac34e551d901a3372a8dc12d03d154663a184d30d61545e0968ad6aa2b09fc3c78688aa270e7c4b455118dee107aa87c67312d15436220896292df1d244b7550b8f261f1a4b9c46705e225caa84c6e90fc5541e179870eaa0b066c20e550384fe0efaa80c4c10a8553fe0ca94fd8ace17baa7dc2dd073153e6214877ea9ef030465054f5902e33daa79c195151153c611d8a88a9df510c21b54ed8f2a528aa70c6f30bd91c763c5871d29c124662c2890d921a2462a75c093006153a639a94df131a4b3a499c1991265525e3c59496a96f1e54a5b54e7828213042d04b43969a20345a154e582fa057aa71c7a9053e501c9bfd37f07ad538622587e2a9bf19d43d48968a5d31cfc97454dd81821cfc1a754db90a225e29b3d3670481536641b884aa9af020ca6ac07f0bc520162b28804a9a71414060873f0a8153461d28418a99f060c0b24bdf889a111c5ef54cd917e1da2a65c2d905754dee03d807f04a510be0d981b1085e4deaa64c193083144fe21281b8a0a744fc0fa9052865b0cb438754c782fe057a2cec5650b39531603c85e2a9870e8420e54c185da106aa5fc74b0e1d52f617b8430a977025c96e54b983160212a27c50f289d52de36787c2a96b1d043ff54b38f2225a2a58c0270761528e36794a2a95f20b42f754ad825a079aa51c6b10d6a1bec3a2934b29460ad2a55c7450d6152a6134828ea94f04b422685890fc6244c4c154a581ea0ddaa51c2650d3152860c9945aa93f1884a35549d8e821adc358949b85b61b7aa4cd3871259525e22687e2a92b12bc47980668b3b16e42ce54938e3e1e5c3f546978da21a5aa48c09b01a9523e3c993ef291b14043e3548ba9021f0aa44c11b290f06040af5485a71600b426b5483831e178aa40c2e70db151fe17386dca8fb0b8c203547b8a0a15a44a3894d268e242448f85f50a8608042d054798b3a246c497547785fa10c246dc46b11b624b2a3ac09b01b951ce9888138a4ab1edc3d99254a50b4a149275325a64a1f8aa38c71d0fc551be0a3946d90be209a9a8c07f0ba61f2c9a887c6a8d71c943f554698136035aa33c6ff0fd5519608d81b4a8c71d243ff54618e92201aa2fc7250c3e1faaa2dc2f128b5517628a861d0bf5516e22387e326fa106aa2cc0f501b5506628294192521515e4838930a8ab1c943f652858f6a4a12a29c7250fe1513e30d85faa8731c143ff54199262241c2a053f385ba0a5a9f7c7930f894f8e17286d8a7b7159c9dec5050bd9160e2c193b1921e24ba9c8c4d7005a057a9c7c11b02bd0e2e41a88b707154e2e2d785a90ade057a9b9c56b0bf54d463ca86d8a69b1c643f1532d85e2107a98bc7470ffd2416482891b0b394bae07980daa5d30bac4a852e58816251a29dc73f0a754b7e3a19350a5971f4c9c752a385be4baa468c7cd11a1) (q (ReplayFast.packedGroup 6 0x336466d86bd2cde3bbc2978ddc9ddf074c0e08e311ce2559497b8eeead1b26ac3d686790cf65a34b4ac4ff0db55a363b6968ca9ab396c72a83b91c09389e4d587ad0cf219ec71384fd2d2a535436d56a98a96135ab53c6831d055a960b68144ad4723bc43256959c4e13f44d587ad0cf219fc2f1956500fe063c14996952d1e5a8640d8bf0871703ac1c5569f8096011c7214ee58b02075c52e4ea18c1632aa713c9ab0f5a389c040808309fe10447774e2793561eb433c867b1c4e1b542df96951e55389eb4f89ab2d42389c75096950cca3a42750ce2700fe04f4b4f968b05ce2f9433296849c4f01fc09e89ab1c4e5a54795968b05ce3a8477283b917c95a8633e867909721eb433d867f05261b6cb508f111d423cac3418caead4319ec33c87ad0db616f4777841103025a74654569f8e4e4a2c4d587ad0cf219ec14e941b04b6020403f86db1ddd5a763bc85aa9ddf3bbc3d987b51dc93bbe77787b71e555a56b4a86790cf633bc35e8ce6ad3719e433d9699959a1af456456958cf219ec36086c719c953c6a788b0893575a549cf89aaad2710749dcc6f70be526aeb498727277226aab45c6790cfe0b8414953b98e1619e433d86d927c65a2a4f2d3b10b0926ae39396952d265a64385876d0f8a1f0c4d5808300da01d429793b893bb18942b485ee93575a54b4c96930eda1f14a0a872713561f0c9cf969b0cf2279433f829308a210ec385867b0a5e517c19a839912de5a7c9dc89d1140227744f4969d0f421cd431488daad3f19ec00b801913da273c4f389db037a1aec0cc8e70ad3b1deca058485135d5a6e4d289a1250d27964f289e3250d5a66393928aad2f19e433e84b8a51701c403d80fb02024a2ab4ac9ab0e0633dc40987ff19fd5a4e3b687270fd559fe01e967ead231dec33d867f07d20fac24282b6ad1f3aa471883b91ddd2b56038807304b52b3e33c867b15972b2c56a86bb159d2aa60c3813c954b19e433d8aa515515a2603388f309692a9655386bb1549299e33c867b14ce299435d8a62ad03262c94d8418aceb19e433d806f00da1b624d5ccdf135659d26ead6811baa074c715568183ae076c6de429d853a062c038825aacdf3cc40e29680935726ac3b693cb8e4e14bc3f54f29906e4f2a4d5d39f13563ca4393966f2d1e2784b44568f93be19e433d807b25164f8c66c8cdb19ba2e7c35d84691e195a26b378f291356277c385877b0cf619fc393968f27725a4415b9688ad234fbc4d58f290ef60b6cb44c3e72d114ee60c7808505c64ee2b47c9df0cf619fc3b694330f8e0b9c94382b72d1319ec66d8b9f186611a414f8eb0acdf26ac3bd86790cf61db43939689071a4f8ca0a940b13be59bab44c7030e1619e419a931906e559be33c867b071e4a1c9f193eea7730b7c19a4a05856e0faa4d5ca0513564e7e3b684ff273d4a963228b16945306b40d49338944b192c6884a058e061c243bc867b009e01340298a290b62154c50c966f140926ae39387f508a219e433d89ab09261244b4786790cfe0f7c2018293144a0e3c4ef9286944b1c0c385833506ea00ec0779286935719e433f96911356271e16f8292935726ac3b687270fd61c2cb4449abad22117c794876d08761dec33d867f05c60d64b499415254a121408089aa937f1fd49dd93b893570fbc33c9287144a271c4d589bf0f1e0e844b188d511760f040968a0ead2719e433d9480ad2319e433d968fa7de1b643b693ef2d1b1c9c3f5870b05ca5a2e17096898a5e0cd2b43c12d19595a1673d8e730772381a794c45118c50e8e78f8f290b2a3922177c2290aa50a76b3c95ec84c70bbc14e82790746098ab41c2e7080d5a067388f3103ae076c7188ddd2cff045404a9338acfb19e433d967b810201fc36c567980f603f407b928aaceb59d467156778eda1faab3ac7030ffd59ce49a9381083159c628285f0acdf19149fd566d82021582b35c747100d4d9627a9364aa73101c20883c70f5a54e40a3566989c6125c2bf84c70b8a23e449356678e464ab2b32c1830b4e13cc2ef536585b64d9224fc49f0971598e34a84b8acc30b6415c565f84ca0a3a218c3ad060210c2b2ec69d05c24ab2b2dc729067159668149111041a475ab2bc0f129215956027804d046d594e0d793432c995946386830112f617eab27c50f0c3617fab26c1af2c9610e29a1c77d2685592e3868301060625f2b24c0fd2835591e16f8296ac8b1e4ca9849778cea25dab21c747072d59061cf87ab10a158feaa4892eac7b1e4ca2f563b82824442b1cc18102c94d0e301851b268558de2b585a8a78320dc9e05357a6ae06bc3868438a5ff19ec97f56358a1e4a4ab19c3a70861221e4a88886ac630b8414b562f873e2142b16c6cf0f9158ae483853eac530fbc2d987c6ac4f0bb420b5625831a588e07f8258ac4305842448162ac3f047408f961aac3b19b4129561b8f761dfab0cc02b004a053cabe5553868e0a82983c4d909aa4c1caa95617823e04743bf5615812603bc96e959f01aa584e285874b2bc15846261884f91fe213ab07c74506e514d62bf81050265149629a85250e1d58361d68301086d582e09783f9119e216aaefc4e1092e04c4aef84aeac13223c47856078d420a8ab02c3d30d420a9244ec6a10546132447f889ca5fb12e439092fcac07217c4498143054207ac19e80d4ac03) (ReplayFast.packedGroup 6 0xcdc291930aa64f196c912530f881204660128021003200ac0168ec31d8e0eac08c91f305820b349039227261e1ab427a932728821dfc3de947ea61f04648f982c1240e0f7c90d82cd244e0eac1e39709223a019403082bf02063b0c763921f261e10143de87c12622488485785952a72573c2bf8861243a4e8caaa530f823247cc1669227261e5cde0c79736a61f487c9879220ad2b019415f8497098e1a7cb4a530f82065c2488e83c700c216540a3886111d621549d1811923e60b0490383df24360b3491383ab2aaa487424b930f04fb019403085350afe09f2aaad709223a01740168ec31d8e13ec25c868f26221dfc857812322d2080caaa857d244614cc7d69779838e5d4abbbd21d2eeb13ec25c576bab664872993c4f509b11b463d985c482333b1c76183ab0da204643bf802b057e0a4c3ca83c72e1244740308103264e4884bb5802b057e0a4c34a921d0d0221844758065155242bc2bf84b4a61f2aa48574119a44e0b1c90383df24360f1cb84911d057e00ac3b781190ade048c857916904064c3c91097752ccf0a3cb338292aeeb063c15f8021003213e4042855f0bb54c3e0309709223a040c0a1886127460afc015828f05260c1c39192ad2aaa15f49879222aee714bc7d6530faeea4c3cbb95775838e5dce2998facaaab0184b84911d0206050c43088552aaa56c40e597719f5a5dbe2999222aedb063c3e085010bbd5dae0a397698b264892368cec31d8e570485783ab078e5c2488e82bf020600ac14986910d261dfc90e856f024645a4368818f031648848d8857f037e07b4aaa46d1ae1244740328061057e040c01684110d9e1f04368922109b215fc90f85952a715c2615f8ec31d8e5da4b84921707c6481c16382c1244e5d6c8f95769857e5c2490b8181080d5d9e010801909ee4e72b84c2d3244e0b1490382cb23e63b0c7639708aecb163c9125709ae12585abb1c7bf2c2d5d86010801927395d7e16091f2ae8f5d1c818575d81ae40c2badc02b2b7e585abacc2b9240d5d5e0fa81ef223a046c8b4575585b60f9aba9c08b01594f260b681ed27920512ba8c2e701095b764678866aaab05acaaa96dcae9f0b64203552d843254b2ba6c4f901095d2e044974981c20312ba3c36924355d16b0b8160ae870f943bf574185ee4cc2b9fc5390a96487cb9ec4970b32130ab9dc113045605821edc3db0efd5ce617092ecae6f0b9c208573589fa19b42f05733812a4b82b98c1152df9576602595d8ae5f00640108084876309a41d855bba74656eab96c00901595cae025849729295ca617386daae4f07e4b5257258ab64f3ab91c7430d6557e62aa85d8813305ccafc4097812e026438755b389f656cab2fc2d52cbd5c86100834101855c7e1009584adaf00d4b6b571d843e5852b8dc4970d421312b8cc22929215c5e0c1952cae2b03bc96e5713807603dc04245478a8e1534387455189c2125c26184af11d623da2a7c48909160ad2177c74705de201a1b1c54f0aa21c3a1abc35706c61c3ab88c4df11d257d2b87c59502895c3608383b9025d5c2e27a86ad28695c263489318ab8f01f403d95c709715c1e01b8171008e13acaa3570582da04340f693c902855c0e08d883eae030b2c1e683f8adff00a406c56fd831204e2961c07d25855bee01380d4adf30b0412e8284adef0b9c16f8698ab8705ac08282050396570aaaad55502613ca60758f28adeb02741ab80d8a627075c121931302614b3608092ccade70d6c15b802701b15bc601c84e710715bbe04880c292cb25947a481c31ea55bb63cb8292853b1c9c3b6829d0fd95b4eb6981d903863702afec0e72bf95bae66c86bb19b55ba6795865b1e655b9e04d9338adcb038caca56e398c6119461956e19c363a5c76d83bd1c2d352e3608d4aadbf05acb6ec10502855b6e3bd8223043e0fb2b6cc6c119c95b5e41c885902615b56077809301a95b4e72f81c11b995b4607396cf811602aab66c6790cfe566270dd6cd1c360ed470456cd876e0ee474c56cb807200dc74e56c9ad9207540e18e04ad93386c0df8e5eab772154add56c7806a00e471056c3ad8637340e98e1aad870754b6156c581260362b61c1d91b793af6b618ed705863af2b61c2d1058e3aaab60c86502895afe74181bf1cc94f160df810727895af64a888d708395aee33c867b2d7313fca4056b780f601e420856b58102020c20856b39e5a07147364acf8cf22b3ab57c17f2d37088412856798bce391a777c1850279354620c81e710ea23626a7cd4f0d76354273dc66b0fd5389e08a813a9b271aec6784ad58cf219ec65a8caf0d7a32c2567cacf2d361b1c5424ac78d821b1c563429d853a1db4a4f49ab908e030a2fec5fd04850a7633c867b0e4e26ac3d68e271dde0a746c98ad51cf63a44b3c86db0a021edc743567980fe04f477787271356389c14e8d9315aa3a44b45968517d52b563d686790cf619fc56a967904b6020403f818505261b6cb478bea9b27389c4d58d918cf219ecb46429d9dde389c4d587ad0cf219ec393829d2d5639ccb578e911b2636443418e832d6313dcb4b4d939dde1c9c14e89ab0f5a5abc7488e271b255abe33c867b2d5b0b9c36d80810821364e33c8d92ad5719e433f89c6ad1b364c6c886c71b29364e35e86c11b254bde95d88b89ddf5a3471389ab0cf219ec54189df13c2)))) (q (q (ReplayFast.packedGroup 6 0x74c0eb89759f5a14bc911484989fe5d84857806109fe151488e88491f5a0784911816b008e47cc01a8059020600ac0c6818b2442485c1dc813310b2216c44688cf12ea0a04143957900261a049039305243e54e49b2930f878e1eb41fe530589c64c3a4bac05901525bc419dc52724390cc61988701067521260b591f300b2040c012802100565c4c07b92dd031a062c97083072442485c17983b90266214c42c885f111a55e490382b5260a0f1c35695cf243d1516010811b22d206fc0e391b11f5a05fcb89406180c244747618ec72eb514d6015802d0096012429a921f240e056c27a86ad09b114d60258049243e54e490343f7ac3e199c2f140b789aa156c2ed4061a15e01640818025003200b409f816b00c2487c27a80b7243a0fdc2739221244a10348d8884925da063c98e8867113614d4818854b09ae036434f86ad067a481ca1e82a68a6b05ac27392210032040c91284f5081a46c442492ed263a21840158ec31d8e25d47d685310a6a15142a4870f063e0a3a29ac01925da13d4016853492eb02244ba484983f2017c0b580f501f640c47d681d3011225d4440884910c2090c062862d2e4d25d60e9805f0d1b4e8c056440d831a5d821fbc061243e42bc0b58047006a01641fb868d00f2037c413885f081a4c1c07f91b0881b1f044ba83c708191a360b58047006a016400c802d25da4c74432868d10714c760c691b1031e4c1e0819225027e07e4b9381430b160f1c979943c8d1b06348d884f501c640c42a5853589aa173c2b043f780c2487c05b921d215e00ac910857f07ee0a3c98e921726461a34340857f09ea05ac023803500b2040c012802d1d863b1c25a88e911d623cc42f89231066217429a94a3063e4c1c2c5814707ea1712a51cfad066e038417995cd20614c8e2bf816b008e016408180df2dae03fc8d881d301f63eb298ec02b051e1a040b58047006a0164b4484f5003200b47618ec701be4bb40c591b101ce038c7d69031063e57fcae843f780560a4a030d0af005a0fdc03092212ed602fe2ca816b008e00d402c8103004a00ac24b857f05261a0425988e911d623d442f80bf10654c3e2ca804700b2040c012885310b223d442f8839017f130cb8780df0a7202fc0f5975c80c30fdc03090af0056140405b921d262a4c3c1495315878e04fc01080190056037c042818f031a485ca1e91b1079a0ad40719746a61f1a0424b816b008e00d402c806711e612c21fbc4e1016e4872030d0af02d600d40309221016e48741fb92ab8b3248921fbd2ab12ea485c24b8501008e01640818021003200ac0a383f710ce219434f88cf11f220e426180df0a7202140c691b101ce038c7d690312d8a30bc1ff896f19920a4c40492d128214aae24b8501008e016408180210032162c0a383f710c2219434f88eb1072037c04285d30db61a0425849758a02011c02c8103031e5cbcbb680df0b1651ba1fbc147053757dc26340b7805a56ca030c02b005a5dac03286810525016605b921705a6489c27f80b7242e0b4c91382cb23e63b0c76395c1016e485c1699227059647cc1629207057e00ac7618ec72b7e016415c82b707561dfc19e83c7016e485c16292072e124474030805d02063b0c7638123263a45a41b4903104025bbc955814280cb15fc24b95cf2d4612ca02cc02d016e485c16591f305a6489cad9921d215e0b149039709223a018434f86ad243e0164910829b0b2a0fdcb344059805a02dc90b82cb23e60b4c91395b3243a0b1490386ad243e125c01582bf05261b3c34f95bf215e5c2488e805d00b23b0c76380650bbe17640c6865123624c3c3bf812312e94c3e05b92172e12447402e8059024225d68b481bf03da5c141f8931480cb02dc90b82d3244e0b2c8f9802b057e0a4c34695bf051e0b149039709223a01940308103004a008400c8ec31d8e162ca2084c712ea1dfc47f8337024221a48b4814503da46c4951c18d2e2525d601582f3056a0eac3bf46b1863e1492291c6ab0db90a6e24b806500c20a6c29a857f0d02216447784b28537165403280610a6a15fc429885d11ea24a42e287ad2d2909f610d96148233009496e40b782320afc0158ec31d8e1ac405b9227059a0b1c8f99207051e0a4cb3382b526461c8c17983370a461c3a05bc6b1016e487c08c9709223a019415f802b005a3b0c76389752442165413e868125460ae490382c123e656cc90e8497262242bc2bf84b311d223d442f84c70536573a951c1192946102213ed709223a0afc015802d1d863b1c14991f30582481c15c869f262242bc13e977692eb063c3e0840c84fb125c0328595098e23dc42a88eb04f91ac605b811900561ac43de84088d630afc91382c7240e0ae499186b0816f0afc015930f2546489c16691f3016e1e5414940b7857e046401592a3244e0b1c90382b5059a47cc4ba828f0526599c39182f309de0cdc05b972ea78b176cb9284d4a54725d49878119057e006401584f50f8254e490382c123e64a8cb84802500420064015802d2afa13624bad30f02320afc0158081031e061c0c59221215e46c44ba87bd2a72199490393c52ebd54e635682b8a78b00b43d68025004200640158ec31d8e0a4cad986cf243a13649e294412b8a45a24bac119057e00640158ec7244e0b3416391f3240e25d414782932cce0ae415a872305e6) (q (ReplayFast.packedGroup 6 0x573c43088550262248e2be95a28da31b443dec52b1f591b460158061244e0f1c9b280bf223a02dc910840d215e1ef415a86d101c240c4bb383690316486c1e692168da3011c36884eb006a0164012882711ea217c26489610a7207ac491975c8f7b1ef4bb353658d3e1a84bac4923841e4892368c03500b2037c07b80f12bb23eb481888410a6b022405640bfa23a14d490f80bf26ca487205fc0b724421654030922709d61034857857f092e02fc8f98683096623ac49186d0a6cb42bc2958fad03c2568a983c7b30b8d14d627880b7004a008400c802b2afa44749838535244a07ac05b9221081a040c01080190b2607e4102820f0422051c8d891692062486c078949106d21ef40425307805a13540238061244e02dc91084eb081a42bc01a8059004200644328869107224a406f8085244a164c991854b236240c40c580e1242e3eb43dc95b30b8914d688e80b72442103419dc1032ed2051205bc535243e13cc1fb91b100c242bc0128021003200b499180b701ea152c04284d701b2060c0c795d30e8a447490b86b306d2486c1e68a6c816f42bc1fb91b1264614d490f802d09e610340309227006a0164010801920620114bab80e3016e02140c793070676174c26a8539263a48742749366a63b14acad48fac8677060c8d8903101c65d5c0229225215e4c8c02c931d045e292c32b922326ca13a419d5365806a4d9a98ec18f242e060c88e8121024600b4912932309e600d402c81031d863b1c2ec858b2e4e1dfc430886510aa20e409784e907724874b3191f2a60f485c0108019279e1ed454540b78abe02dc88e80fb1f5a02240719757005a489499184f302064c1c29c84d50b165c9c98ac68d10c14c1e062884b10c64b0c2c58960816f01e4279802d0b4e02da29ac3f7236210340309227215e00d402c84fd0a6a447408d818322d25cbc06f80f52bb240c44259757260b56142e4c53d244914d685783f723624c8c27e840d00c2489c02c8103004200640158ec31d8e212429a80df01ce4c5407180851f5a050c818818f10ce218490b889b10aa04bc1dc91f30a620a3c18f85472d8a0cf4ae8836d0b9114d61fb91b1109242bc9918534909307e491245c9a40e1a84153453580960164030922709ca1034857803507ee4d9c8d8440da15e05cc0bb91b124420fde27e840c81933b0c76384f30b4e5d8c2ef4061a15e00841fb806102e605dc8d89555244101861fb884900c247cc85780210032172498292210a02032407d8084897f217c43f82430ca2178a064c0212aaa46c42808535006a0164081802b0306063c88e9217077204bc429885910b6211c42f8893111a233c9839701243e486c98e9365078e4c5415a8839067a0da48189757019212fc4b053658206485c02c960aa63b481ca1e9592a60b17241fb8535109242bc02c8103003256cc098885310b2224c47780fb0a56487427396f12bea12d4257921f0d02004c27a92ed26ca1b6c903869f05460a9419e87bd2362038c818854b2d891ef60bf818b287917261fb884900c247cc85785c92b821eb402c81032d4517263d6884900c247cc8578059020604c442d88cf0b9248843e093048d1f14ac90e45c98b92487429583f68b9342bc0308849020604c442e89290f5a0fdc01085c90d1e199427f91b103165c4a347d0af23e6485c1dc8a5c87ef212403091f3215e01640818fad07ee5c1498e922102ee04c442d88cf0d1e1eb43de9305a42e0ee4200468fa15e212429a8fad07ee5c1498e922102ee13fc081813110b20164afd868f2e5e48840bb805f01ce03848d89305206157ee08181770262216429a805901be1a3eb78921d0d1e1b7a98ec103005a14043dd95a1243a5c2488e816b0262214c42f931d0bbe162c20692252e4e46c298ec16b00b2063498e91b1243e1384afd57098a0214d402c8103004200640c1808501be5c24b6b84e12cca487ab84c50102e610348d85705a15e3b0c763970502d6585c88e57059f5a0fdc42490af0206008400c81312e0a037c02f80e701c246c481884ff081a0214910930582fe062c9829709243d4c1688e84ff10ba24a4429885f006a040c0128ec31d8e1654b8795cf260a17140f5943d092e1eb406b80d50a460d94ba3d60124395c260108019005a152cb0c84d4ae0b3eb41fb8849215e040c098885910863b0c76380ad011645a4ae2c1232b890fde85783f7244259a62bf857d243a568e29392228a6b011c29a911c87ef212403091f3215e0164081802d1d863b1c28083f72446160490e95a109721a04ad187ad2c3e1f0488e921702d60ee4097885910b6210c44688cf050a0ff400593150159568e424806123e642bc02c81031d863b1cb0b911d02d659a40c6818f2362485c07395a2acd31404b97855f0bc50fde2808ec31d8e59a488e818307ed59a602c810302d659a43d696a38f82485c1dc812f2d2b216c4678400acd305ac2808035020657348d880e72cd204bc1dc9737242d59a6023850100b2040c429885910be20e4b34931d243e138419d5669ab9a46c42ef858b2e4e4892ae6c669031a178a424d0af1d863b1c42494a32b9a3eb40e381e122d2488c091812109fe59a49108669031a586c2f156698afe0ceaae6c0212aaa570691095b38afe15f4bb7921caaab140495155398afe14cc90e4849a15e2124a51d1b12647) (ReplayFast.packedGroup 6 0x177a2e1c0b70b160184041802d05b20b9c19d92ab243d0cee26a972309b1052ebb480b6817f022435840b780c2040c05b91b111d248840b885c3242e0b9c91384eb029642bc08a9169017e05144348929260e01fc03d865104b5052e2e192170296486c474922102e202dc8d881032cd20cec0f5821d028a48948b4886110aa26a22e1c8e9244205c405b91b100c201fc03d81030b8615140a245c391d248840b8864f215e04548b480bf0b85193e434892910c2215403081032cd204cc1dc91f305c2489c27587b90b89170e912886911c624a4430886d11d248840b880b72362018403f807b0b8640c412d806100f60094328866b2446179c326864f0a721fec06b82232435170e9128103012221bc328866b2446179c3db81a10b86073c2bd868f8d1e3eb24d4d5c32b6225d2474c0b7236219b4437c061109301fc03d825a8d630384056414b80c20b6490382df23e6097417392270106016401683d30296219c44d82a52c0a554c34f921f2d5240c20a5c103028e052c0b58203215e04548b4468d863e1c3a2a2c1eb04a112fe030807b004a3b0c76381cb25ba1ac491143f7877255e418392dc867701840a6c07f00f6094205bc0b722d204548578121024605b4081884926465a94430885f10aa21fc098833b07ee48740a6922487ef01842bf85812442488c33395dc867705b4991885f10fe219447c8849006a011c030807f010601647618ec70a720cec81880e3263a20e490e84e709d24884913961b097d0cee424816d0a96489490f814d243a13841fb414d8a56149c7d6922301ce195c12140b7820607b4b52885f10fe053405b80e71f5a05b419d82448967097415043f7ae7e489219dc52f067502de023816d020607b4b528865029a02dc818806100b24f2432883f7243a00e441c84e1243e152caee43f78a4e0cee9118657244902de05b814d838207144ba40b7820612cc91240618206018408a811322d2447405b91b103da053481880e301220fdc91085fd01f63eb40e0833b243e4aac98a96a4867702dc8d88061022a45a41fb92210bfa03ec7d681c103120cec0a69031022644740818021003200b491284b30b164f142ef44b38122038c0b681ed2b2a21bc31393c887ef0cec05b91b1029a40c40718061022644740b6811522d207b40238059020600b4259921f0a8a488c293921d0072139cb78882710ca211c1fb454581c605b40f68103005a07143308243279221fc2c5884709aa14e4ac244b3816e46c40a6903101c60184089911d02da04548b481ed008e0164081970f09c6219441c96f1006648747d680fb09650cee05b91b1029a40c40718061022644740b6811522d207b40238059020613c427e84f7243e488490e970f2de221920a6c0611d863b1c07a84b3243a17f491085451f5a0cec43088eb0d1a487c24b84e70a5e0534257468d81ea009401684f10a96135cb62851f0e8a578496e433b80c203d42fe92210226447405b91b102da04548b481ed0675151603085fd2442044c88e80b7236205b408a916903da039c0e08545264e090a2fec0210032062427e80848a8b12cc90e803900c2044c88e80b7236205b402380591106221441b96f109be48840c4972e89670184089911d016e46c40b6811522d207b429384b3244648840e286610a563eb4073808b0a6b17f405644b3804200640c4974c881b13cc04243f7ab0a051429c858b09a9053e3df9310829b15ec91140bf840a489205bc061030a044c88e802100320fdc07f97672442021490e817109be13fc2789227243e165424b80bf11d202dc2bd93eb244502fe0308113223a040c01588f510be131c0a383c726c902de01584b30d021a0c14991f280c301640108019215e00d40309227081a02dc91084eb017e14d40a6817f01fe5d9c042921d09e215fcb95921e829b42bc05f811b22d246c40df853500c2489c05b922109d6103401a8059029a3eb4045854509ee053c3468832829f008400c802d0096011490f90310a9603d426a814f0109151629a8061244e02dc91084eb081a42bc02c8103243a15fc4d496d6829b42bc05f811b22d246c40df853500c2489c05b922109d6103402c8103004a008400c80fb0a5648742bf96d70096011490f903109e2152c042814d01ad14d605f80b7244242bc29a857f0afa487491185452362039ca9c8fac8a8b05fcbb345358a6a487c06f80bf00c2489c05b922109d61034857810300420064ac980850a8a060490b87b92eca4f0aac9c0810a6a487c06f80bf00c2489c05b922109d642bc012802b09ee487424b971111ea564c26384c326ca14e40ab80d72062038c12891b0ab2702dc91085350da35d9490f453581be02fc368814f0a691b4601686d12362038c818955589e2248e2a584d48da302fc06f817f0a6b13c4b9740bf80c2489c05b9221081a42bc081911d017e14d490e857f2ed213ac3d993c28a6b02fc88e80b72442103485781032ed214d48d889230262214c42f884912c114d605f8061244e02dc91084eb081a42bc08180210da2487c27785351f5a14ccb899223031615f490b87b9278514d6368921f09de02fc88e804700c2489c05b922109d61034857803500b2555490b818b2e5e037c078883320624e8c29a555589d6040c3dc8923278704c49e185c48da302fc88e80b72442103485781030da2))) (q (ReplayFast.packedGroup 6 0x135429c814b022642bc01a805902063b147608ec31d8e0b6c17082e7240e47cc90b961704ba0ee43c081330b36214c42c921d108e224c40f888d01960a9424c96f906920d141e48685110d02c60a580b7223a044c8578061020602c490f825f0192489c17082e7029e47cc90b9221077203b4099885d12521edc2e240ed8192489c058921f029e488405b911d022659a485740c98192488405b911d022642bcb3480ed243a098406492210162487c12f814b016e447408990af020604c442e89290b82489432995a284c302dc88e8113215e046c8b481cb038e5dc2076c0b7223a03b40ac80c92442044c857857f0162487c12f814b023645a40818261278606fc1fb91b084c303243d9922081db032491080b7223a044c857857f0d7202c490f8061010600b4076833b0192488405b911d022642bc03082d905aa485c8f987b90772302a076c02d00c2020c058921f09aa13643a180c924421ae412f814b016e447408990af02061eb49e186b301da0b648f98c010772485a064c6b90162487c05b911d022642bc030807f010600b47618ec70192169c90b85df09aa13643a196170d664a3c3ca82d5243a47cc34183b91811097e05b911d00c201fc041802d04be489c27592210b4e572212fc0b7223a017c0a58113215e046c8b4806102060b8417391f3242e0ee40a792212cd204cc42c88432ef2139c347414f816e447408e811f1d863b1cb0d9664816302dc88e8061010600b47618ec701621384272921d244e5684b0b40b1816e447408990af023645a405881cb038e25d2058c0b7223a044c85780610162481c16c921705aa47cc1dc814b023645a40418059005a5c34429885911ea2234912814f0986004c24b8285243a1a0425c414f8096018403d80250a7214f481885c901ad02c62f59217029e40c40a580b7223a044c857811b22d201847618ec701620b848f9825f2e1a071ca51971d1f59097e03080b105c247cc12e85eb242e053c818807b004a012c2e480d701aa1d2c19e853900b23b0c763885311ea224c26182a1092e0f2c90e921b06ce5802058d2250bd6485c0a7903100c201ec012804b0b92035c06a874b067a14e414c814b016e447408990af006a046c03f8059020600ac91382e90d422274264800b04c223dc47e88f52746215444d8939104e0a9c1e383cb07a2059490d929506ce097c076812f07760fd4366868101620c1c14a40ed816e447408990af023645a40e384bf1f5902c60a580b7223a044c85780610106040c0168ec51d823b0c763813125fa48742bc8967016203b22f5c14f20620094030807b0096172406a833d01ae14e402c82df05ce47cc913825d1139097e05b911d0096053c81885c9004a018403d80d5023645a40f9864f02b6044c85781bf067a035c29c814b00b2040c7628ec10d16489ca8c86a1113a2bbc2648b370016097c13083cb07a223dc2f5885510da04bc098819f0f224b22345c0b7223a012c0a790310b920094030807b01aa193c0ad811b22d2044c85781bf01ae1d2c29c814b1d863b1c17091f307725c345718853079623d490d84c306ce125cba3464f897602dc88e8113215e018403f816504ae2cac350922705c20b9c8f9921707722b9a2e4c14b016e447408990af006a046c8b4806100fe020c02c81eb02b2087c91291b1037e17243278839110a090c328865b0bb64882327d1b101ce5dca2e4c0b7223a046c8b48113215e46c40df9225023e488c95485c38bce2aba0a7c0b7223a046c8b480910b8607ac2e480e323620884912921b0a7a0d1c0a780cb002658422e4c1eb016e447408d91690096052c08990af006a016441b884b2609170e2e480b7223a012c0a58113215e00d4030807f00f60164081814f0026130c47b88f510aa209c07191b107ee04c4b34961d24410fde05b911d022642bc08d916900c201fc03d81cb04a619ac911414f8096052c05b911d022642bc01a811b22d2018403d8059004a053c26484c30d42125c913921d05c20b9c8f992170b3620e441a8859111e5c341fb81c71f59166e07087bc829f02dc88e811b22d20244025814b022642bc01a8059020623dc47a8821104e125c070868e829702dc88e8113215e046c8b4806100fe01ec0418059004a3b0c763806300b605dc0ba9221242e0b6406482df05ce481c90f961723e6489c350825d0f7e177c2c58159244a052c8188209012214f4062884f0991052e06b80d50a720cf444e40b780c201fc0418ec31d8e02dc2c5814b02d605bc0b890af242e48840a785de87675b740a1414b8b86485c05b858b00c2020c03f814b2442177c3d6813f00f6016408180251d863b1c1d982db05c21eec903943d23e64c44ae2825d215e45a41dc83fd1192217cb018143040240c21d9c02d00c2020c05b858b0766052c910807f2b910ece91385c3016e162c030808300fe052c91085df07660b542cd87c500c201fc09f86b08b3747cc90b8061010601fc2ef802d1d863b1c08a95c5215e1e541dc84b9243a1a0c5f643b3816e487c2cd8597244e170c90b858b00c2020c03f814b2442177c09f8ec51d823b0c7639207287a0ba435a86a104e6193c09081152b8a0fac85787810f2a1e4c5ea8c43189a31541d988510d15193e030813f00fe193c358c76f0ee204f4092464f816e170c2c58061010601fc0a592210f8a) (q (ReplayFast.packedGroup 6 0x44f2b19d173238607047dd5627aa823baab0cc1d503b23d7ab05c1d503b23d42b04c581219157fe428893eabf713e425c541dabf657fc0eb941cac0f1b1ca8a56058d9e1aca1a2c47906894cfe014933eac071e5436787210d31580603e808104a15076aff81cb22955036a0e940d03ae076c7aa55ffa0e6071484355fba36e42e40df916cabeb43148b981c71f75572602984d10061570e16c82b6ab831c143015333a66617caadfc0fb029d493e0c18160a49340ec29e92369dd703f41284ee79dd63b9c4285127a49e449c2cc9248a49b1d1415782712c621aca922d24d218a15fc92255b98ace17caad9c04f009a08d2253c4a70ae9545ea8b8c1c8a47363469986391afd0a26ac981ab034e0e9c228871f0f2e19e43ed940b2a42148c017857526aa0ac414455b186e64de41bd530da61a4cf641f85b0a6530eb4a218438a52f597436e92ac8a471c7c3cb95a1008213ec33c877f2b8a4cf4250870f0aea4a5c1f3965f0a464ca294bc7970e3e13ecb7b828f08224ca40aa852307d913eead0808309f64a5a9a5d34b056d4a5e147869885130e9ca0586792a424a5c2b6803f2cbe00c41f383ed0512060420855af8e6e13049b286a6a52f1a6434e84fb252e51fcbaa55a981e60e6aad1d64b268610e2ad0c69d2cba0a3aaccc94b0d4d56561d3953f0ad606cc2b88989055a00c2ac9c3a708f610e2ac0c7990f4634daabcc2fd08fe10e2abbc2e709ea1b7aabac8a9118d55be0898160aad7143c2ff5569a55217fc2b995538a3600c2aa2c2b104e154e62b885190bf554ce2879300a5af157c96b54ef85ee0ccaa74d4432c19229e14f88a72879536e17887390fa65af2a69c2eb284d4dfe14f937f0d7a501aa64c2f72c65528e12b95d328f713d426a42158e7a192c06082150ff9512e2b5944ea88f1ca4b2d9599066d510e013802b036d4dc639382f726e150f635d9406a7d70e8421f94c8a7930e8421e96269a971b1c6a5530385b64c0a9e2c7db29dd4f0e3ed9532885f1f6c21752df8cf64b7a9cec4e12e554e6e1819650a62705cc989539589e21582402c61510094d96320947aa6a31f3ca7453278fb6510a991c053288d4c8603c813682f713ac0bd531d821a4f22032c4e300c94c6e0489720a62b01ccb0c528589e256ba46dc64311b5495692a9284a62302049a8487b82e221ea368c1750da116460278590812f14bc04b530989d25c6a291c2db0a454c1e0b8970e84c719cc131530581e65bca97ec0e12b514b361639606a593183c52b52ab85ce56e2945c8132ad5489e21e95748cef112cab7449d8cee1272474c0f911d11ab627a86ac8b8b13d42e2522185c256fa90fc18d2e6903b628880eca43b05f4b9d42c1858255e290dc6fd2515485e0e096d0a40f13d4aff49778e6e25da81fc4512ad1031e07080c693571864aa2497185ba55da4b0c7a112e125660b5896086b30b5c1ac493d8fa62562457c2e312790e260728389135622ba818c0932e2913be0c28136893f13bc24f4ec781de5b12762c4892cd534f627c969698ab09949904c4389de4c6a604c03f26112f563a580d306f52cde0fa81f9207d2cae23e963295df074c85f4ae78c82534a571c5630bd92ab631f85f095434e1c20e49a9a5721ff24bac5010bc5248e171939491d30b74192839a91c713fc17286de9187259c46183d6913b13a434192dd060e12d4b048282910f13f42ef487b8b2a04340a34283858e1a0c12e828290df1e5434c485d81e60364b7a944a909f0bfc1b6944a8d5b1ab426b48278b9a16ba3dec10702ee072cac0417b85a605ec41b475b81f2053a3a1c0f329211be6383870d0aa51b461dc81348d6303fc12d468f91020902345d49d0da9172633685c88d0b06242fe81388ca71bec38383328c9f04041cd45eb816e2ae45508613157d172607f941a81470b9496640a18146028438745c58d52152426b459b92fa06c4018459182fe4e722c6c3a507b24e6c20b45798f26527a2a2d497073e536a298c5af280a16a225fc67d0cf61de42d4849989e2135a1fbc3f716622c7c31c8b3e87ef0fdc68d86411ac90fde323863d1a490de60c2825086e30de43838370869f1ccc1a743d18eba1d6c37c43c98d9e574a04bc7d90a6202549bb8096877715cc2fd4345874e51da10ac34504290d260789468868b21ec4c8433b8ee20fa2130c43f0831097e07b814f812a4b7205bc0b70c0e182c3048aac82972ae469e86191b0904ce3be964c81db02d417c80a481971dbc3e140c9843a17fa05bc0b71586183455140b78c22183c6a340b183020f840af40619072249c2e3405980c201fc058858b0106016491085db0cda02dc88e811b22d2044c85791b1037e489402c9221023e199c91192a90bce2a0202cc0b7223a044c85780c92cd20162064c4e304be487a02cc0b10da202c42c5814b016e447408990af006a046c8b4806100fe01ec0418059020600b426a85390192032c818804501225b5c41b81bf109646c42a280c4819700b403080830162162c49140c9805a018404180b10b161354912858d0b22152c81880c901960b5419d40cb816202dc88e92250b221634064922700c2052c08990af00b2040c8f980cb05b2485c3dc83b92d2a04ca065c061010600b4058858b0675032601680b7223a489408d91690412024402a8061010602c42c584d90d3e) (ReplayFast.packedGroup 6 0x603c671476988860bb438b97048b0f3374407980b0ed24dcc66e85870d8e1c4c6718c6317d632f4c04966b2f7a326c5b39515127e245c4bb880119b51da63e9937319ba161c36387130ce6332cc0587831506338c5f58cbd025a10fc1d085650f3a250c3b48b6727020a74be897cf173e2c0c2338962a6e73374407937319c6602440153738fa633742c387130ce6332cc058a8319c625bc5cf82f10e662fac21f83a11006117c20b88d712a2140c872c61f26e52286389837f2a2a2284a134587b04a3364872980b19962fac1d08a83087e04b43e9879713c2277c14e87270faa1e0c3d695ab304e32f42ec85650b721e74712876910a222fc48583c32a3e161ac13c797053a1f542b5877f07560ea430f9552b04b609c872cccb19ba602c3d68a8319b2318c33c8797302e32f42ec85b917d604b4c128c630cf21e5cc0b8cbd0faa6024b3595ab19365f3c87286471605609e209980b19b2114c9685825901e338ac11d3171935250e13f951512860f0ac10d4410b59607e287861f0c015a0639d819308d6192cb4087fca5ef0e84176827f083a4bdc1e1581d8a1e187ca2f981b8ede17eac0cc79d144d605e2b59520b02b02840da4a278f0615942dc8851144d4ae695c85eeb02725a4c08c92f0bd94ec62c293b10bd9603e4078cdcaedf5dbc498980d920e2b9ac05d80b19c151c60fe9040888b11144ae9470b01311f4631528d8336183494688d9270220b44c29808b017205466e57878a0a5e1ac04c7e30dce56e2963c567025a1e0c1d08199087e5fdc2f986f70de64b1c20e58078e0e0cdac02c77d2eba146430144b7896e12a2aa9d5392aa617eac01c3452c261172c00c7350d4d5ffe2198e2721a12c9e31d8b26affb0d1421882b6aff70e84bfcc2f108395fde1d08783125e24d4416890f11764e042c283c1083a1ec437a88e6afeb143c9b957f38e262542bf8d2bb2a094c1616b930489f713ecbdb8084a9b719d4a6d57ef8ad64ac2bf6d5e325f15d761d4975cafd7200c3ff84252f3b1c1494952f990064be43ff495da6fa2572205d29b2f3a102abf4d43926e555be0be956ea69319d439c829f26915f9e3248d5ca8a7187ca2957e5853e1a9abf1c63f27b55f869a394e0a54b143c0d7861f0bfd28965128649254928965128b26afbf4ae49de4d1d8326454258bcb172fbe192c3218d1cafbf361c3208d2aafbb08d4118809b01b12c5e5a28b330c7e2c5abedc08901c202babecc4f50b5d5f5e763822eafab0b5c1c842ff8b5616bc3ba87790ade15b402982feafa706cc0d89338abab01f4aea57d18fae1d2497a57cf8912200a965c199259555b60c9956caf4b5e9421c5651890606bcb2857cd88561c3a17fc2ff0e1d5f2e9c394fcaf93122440357c788a25322be2c7472a555f0ea368144ae8f0284ba357c183be3dcabdfd41b031a01f42f157bd874e11f422894bca5bf4b7c04e8552825704ac29a57bb85ee2caab17c79f2c5d5ed630397b4aa0f1c9c14e9506aed35da40a257b98f2e1c7c34e57b7808200fc34e57b58c4e4f6abd9c6b92a31520eb5a9482af63544c4974ee7873e3b9abd7c06900614d962b29364af5b056c2b78124af570e9c23d95930356502c0d39338ae135c2429b57a98e121dfabc2c3a50f125e12030c4eb00c15e9e0d7964eaf4b0bdc22e5705ae0a1072bd1c1990be55e863c487cd2f3f1594b90579d8dea1d9420b57858aca5e12bcdc19b03262b02bccc5cd2b1d5e5e09f829907d95e5631c9400886b117421a57938d0612c2adcc60d2b715e463ca95a0af1f183430c8ac0af1b071c7ca578b8c724f6abc4c20120a95e1e39f8950af0b1eac468578383325c52bc0c05100a61adabbfc70d06695df6150889991322192ac3c79f2b0d54a6a94971aaef7020c15b57778c824f6ab8ac5672e2954a61d381912a511a9639686c10f361a92bb9c7230d354eae06293ab048514d604580e7038214d2bb8c7210d355dbe0cd9668ae4319d4b90576b8a2a17fa8d0c02d005e468217fc2ff05f600c2bb4c82510c95d9e48988e6aecb19d439b8950aec74e1c20d57618ad61dfabafc02f096e5682baec3ab00615d6e37b841caeb302540de575785660faaabbd5d32aee095ab49c92b25765a4abaac87703cd5d3610e8250ae8f57140de573f810201fc36f573b837e45cab9ac8d50be61bcc4b4572ba2e6389c862572383322cfab90c7a712d125eeb27944f035a06a44bd571d8e821aca9b2c5b90b0949163e9892f126a25a49c086f5083d490e260936512ed430692190c124895c6e2b3860f2e2b14142f95711a3de40ac1079112ae1f00fc01d8330957f064c0cd8abeae1b00a401681b4ae13157425c57058eca2542a89c79f2a255c06b5b92f0adef01fc03c8390adeb43447e281d3239d5bce8dc914b040a4402886c2e307214096886820f20495b5e80f9105041e4742b68c1df03c2473a921d2450afa160492156c5a04e443c10791eaad7b3fe489981fd1ff53fe60fc81f520892cde59b8ff8a18343042bd90c29ff34714881820f20392cde59b912903fa3fe2b51d05d2126083c7f156979f2e3cec1078f62ad2b07248a656698ace1904b31c5050be9592e0fe8ff69b63592c9a184369b5336c46d1cda30d7a36a2b2ec6c71b59594621c8707100d593685c916d038e3eca461c6750f520a7c461513d8982))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6c680861f087632e45fb8783151e2f041cf954b117204b41e387ad08120644713972b1c2a386430a962f19c61594a258cc8a5cb4b94a03584d853e33d2773c79f0f5a0f1c2048bc11dce2fda1dfc71d089609fc1df897eb09733d4a8c8cc8a97f0bf4a5f53bd8ad218e49de58498102096ac23c3c12e6a32e2c1cc1992ce3182c3139670af2713a4bc956d183a65b42bafc7212ebd4c6e072931aa62b01ac98a54a18f465282c00c7a13001541e3ea9506af571c2cbd5554587525512a8ac71b2a294dc62289370a557140495549c784d2271a2a2c78b0a895c6e40a8cfa96b310fc2218b58a81f503c8f5909303c23e5aa94c43f17e94dfe1d2952921354dce30e90e528725f42948c43f17ed439637d87fe9aef206c6684bc187ea2fda4b4c81b19f5091e2b3860d048e1f8c37186e712d224bc94843c18782611c6bb43c19aee60e49b98bc10782206c67c981d19a12f066bb95e3296a4dcc87283f50f3e0e945e0981d0c42524c401845f199e2e749bf8ccca6e743943cf87d3258e4dcc1e0881b15114dce3e990e50f3e4b1c2f28d770f06578cb8d92a70c42524c52b843b21364dcc46a4d779aee6124b9a8d012e6a607466b58498fa643943cf92c72e6a2a3a872d849308e61248729839902e0a2440a9838a1cb6124c2390e530965a841e0584b97ea527c3b7944f17d143963cf83a53092296c87284612bc62e0ac24d73517ed4b5611d81930c6a24f496a92d2b08f104c1e392f8b073578cc1c8cd115122e94a258619088e1184bc28cc2b073578c40a879f074a2a24c1c8ba4b06324bc49a896927021bd420e4d77902a5cd467d4bc1ae3652d43c187d319aa512ca2785631782200c22f8a8d175235dc679571ba96a17943c1879f19f233cc36083a50fa633545d48cf30ace23026bbc6752e352f063cf83a50fa635dc5e098311af52ad66b1860f1569611630386151501610e66a860f15196106312819929f960fe2b385651ac960f638f97b6a98b01f4a62583b81a64afac1cc46121c960de5f8983597060dfc5ab583387ea2e0ac18c6c11181426e1d2909ab05f33b43638cfaab4b0414ad2582d8b5e13c4a0f57b199ba18a4668550f993218a464d537391761e7c1d287d32a1e4dccbd886731509544694d93472a214bd63ec867b0e8a4bd2c15c049008e0f62130c19904c15446a8885f4b0531c1429b50e583324392c07c7d5301d43963e987830ace4392b9ac80f10125cd467c57dfab0e18fcbef5735ae6a203c40892a719b9609e1e08d44b04b19246b15823a702264c46c882d0ad218ec3fe86ef0be9602e66a819915195ef63608976ae6b203c659973510125e764078cf8ae6b5cd44078cd10f3e1f4c5f892c715115cd621d979d0e4e5cd430e87eb0ede203c2328bf115124dcc45c92bb29a2064495457b18f061e7c1d287d3117625a49b9856715010e1e1618386af3b104c229550f97d22fb42b3950eaf07191465d573590220f02ae5c60f2f05561e39d863f0ff9519e95485ff0ede519aa50c73b0c8a1ff29b9c783074a5ef24f0c73d13c14d0e7dc91bd038245c2762cbb5031e19ba5dac8870cdd278639d8bb4918319d4ae59406917b0304325904885130a241e08c3289171864a5043c193c2117c3c1848b26e612045cf8ec508762a0c5f583f5073e04b41e088bd1172252c46093432b0d3b169b998232e6a332cc0592d119b219cc7625735a8a6602aac3d4b519b53b162b387d113c2122c9b9848316061e0c541860f17d65ec4bbb4bc7af3a1ffa245cbc708764dcc63183a513c2117cac3848b173e52d41788cdb082e235c4a5858719b92f1e5e38c63074a1f4c3cf89e108be1e0c9688cd90ce62a0cb9a8ccb0ace183c7625735a8a62f1aac3d37305124be25e3d37318c6278422f82890f0633845418619088e561cbc28567197a332cbf68bc6a1cb183c922973521c92f1e1d29635296a06445e3893d11ae23544a588c52686365440a8d96b0370bc4b82580f8e96541ac04c67b2ec15fde95d8962afa3606c3f557bd87ea5e2e096843f07815c6e17883a50f3e1e0c2b2896911aa24f420b81d10392289ab82c41726fb4df43f143bf91760efa9b2c78326c92f1e5e38bc8ac0f04b487444cf899e12a2accc041007614daa94c29f11aa23141eb52c78c1e4b1aa70c02b03692f1e40a8bc6848f25fc4bc896912565382122c24500b6091aa8fd61702cd2476acc891ca773143c30153438f3e0a7ca0387b507ad4ca6360893d274a501a95cc619088e5e12762c19912d2491446a8ec4a1cb0664762d3b9083d278640193728d4b143c8724587853e1a92189c1af26864d5a185c30b06262542144c5871506183c762856718c60a2422f847908f660245cf8b0319c61cf432181950f324ae43fe42899d8a318c2c38a830c1e159c3c18289197a16e45f5812d0b0a242c495978b19364dcca8f9643032a2c0a144d80f1506602c4ef89e11d8a318c5f5812d2f8e2d9c2c3860f0ace17943c187ad19c63374b358717193654a4498892f27ba243c2c484ab0e4a0a24b038cd885135f1c1d38797264e56849e18289265120f638d883ca5bf02840de4ec58b0e159c3e8980b0faa27845418beb033204b4307843f258e5fdc3cc879b0f3a5c6c2f98ce319b632f464d85032a3e19ec3a084d31d8a1c9496f870eaa3f5c6cb358c9aa6e7) (ReplayFast.packedGroup 6 0x2754af18345087644340ae84fb2a5e007403b88270aaa135a27dc07107de57b44fb89c32f8e1e4c27d89e3136e09fc3c78fa113fa1fec4eb860f29fa04b4c52892ea21b11ec1d3935713b513ee039807100361c7c27d4a0f8512283a4f2c61513c9275623d942526c60b64039841108f64434be382f7003650949b182d9056e200411b8191074e4d5c3ed89db13ae26844fe89c313ee610cbff876f13aa278c39197b693ab1c64a4b872912f24bfc4958aad13a95ffe23d815d284a4d8c16c89532a421efc2d5510d88f64d8c1d3935713b6275c4d0860f221a275c4d0847b138604b44db8449074e4d5c4ed860f08ba62e4bff510d807a01044eb89a1138604b44db8449137601c4886801b007e27b41bf90b9215e425c3f4827f2f22278ac5cc47b02ba01c41d393570c46155433597dc846f01c400d942508f64d8c16c83a702ba55e415b82312bda08c40388017046e0364269866d0b5d62debae877eb04f1dbcb2858098ad65942a88c5152a215e063a3850b0aa55ce63a09780a8d71e4ca3555698e8a0acc3599506a57b54e495e9568a98330ec2308ba8a727319c635881518d135ee01f973896872d0cc0e8cf8968735ec9c994c128962d0ab28c04f00a616c25a1cb4319f618dc66e54c1a72635eca604b19aca219243228b18aca32cb43258d14a98333ec661864916114e4e6bd8cfb18ce2034bd38cdc9af7200c6bd848318cd35ee6bd8c66a07b16c42e584d69af74c5c4018ca1207a2c2431a86471af64e4c5e34d7b9af64dcc6b45393836606c4216847d186e53049c98cf926e61e4cc138cf6a727014c2b587d90efe602433e933900ee135a81ecb091006328423e8c37090218d43238cc319ba2e940608a89178e10940d89475272633dc5f88409089a0fd481e5393a96a15ac9c980b12622057a996c1af2ca21df4996421588e608524ecc9d713b202129d5c1d301124eaaa72c11329c91036029840cab33204c67f470d8e1a1c04acc5575a6ea55d41a954c18ad658dc2d882272e05110e22194c0a79b5adcaf6525da79a4cda1a8d25d21a215fc932434b86a21bc41a5434d8e720d32ab0c72708a20bdcab087f2b16b0f9c11383eab1674d54ad845438a0a4ef4a2b8542b047074c7e055118e8e154a20fc63b0ad2608ca88841f131662c637887fcacc715a4b3158af89e21362b82c3a10f165c12c56c7a30c921ff299bc7a7266d5ea63ec97a90c0562ae3d087fca6ff1ea49bf54b38ace52ca28bc51701a2154aa61c19929855fce32085f0ab0f19ccbf943d187a2561ac3ec2f130f91b6e33d86790db551ee4c093dd2a2920f633987d305da20f29f4c0ff2bd91ace35b86b3094651ea1a6c46121360a7c9f4834cb1530b8414858a7875a0c0421c58a591760f12c51c92b130e17c42f786ef0ebe1ff299bc737266d2ab62828aac87871e4409683c2aabb04ec713955cb143025401857618fb25d82c00d8011292150ac4fc46b0c961ff29c1c737098219d49c156078c1e581ac4ec231013608d29dbd3bb276d045e08b8c3cb133626461a589b8c32516ac4cc3c118c9496e867858124b5625e23e8802b12b52d458354ff8c2a53fac49c6c70d7a33bac48cc370782319ac47c23b1501623663583c11875622e98b8ca092e71f4c4b955c1895a1b2c343532dab82201a969c6170bd5085e10b85f492e719040cd85052f0e235c498887d92e61d9c2fa4879833614149698879268e4a6c2fa87672659085e49a887d042d4ba633992e8b113111c547448b88ce122a9e9c76f0b9e4f4a2cec79d0b39621e079835b2fa90d2610d8348b10b18d4692588382fe16aac40c46908de308a949c50f257a4a4ac3fc5bf05114ba638d92e89aa7203c6a9587d88ce106ac3dc641280161e6235841a963718fc58d5797af2e1682bc3c2f12f0d5006a00860d2649491692285f4b0ef18ac8ad58758ede16c299ec76f267a16a248ec91d0b4161ce4058cf6a4871e9c9215871a62e328ac37c81919bd26ae94d88292a12106a4aec9ab03262572c36c4f505c21b7ac35c61b255126a631d89a912bd353e66986c71999352e6a58d4eb0d332cc65786c71969619e65b8a7d0c2232aac21d8430c32183454058658ede17ec38288069b4f1b0435d8da6b0c751648035861810201fcc2fc6d90f9553fe31594fea8cb026ca32585d89e61362c2dc09b036961660ca915aaea313fcba858578c224ef24f2d7b5025a159c4f24967873e1e444b3585584d60faac29c5cd262e60b2c28c027005606f2af7c9070a85559e43188972bdd4f1604480c29dc70c8cb2f4e19ac2e057a70ac7930fd52f063df85a50efd1d6e193875a944f3e340f09088822f5c6c6808e1928a6045c5478cb919ae183c70c984718da1eb41e3840917822fdc91e812d08925cac8628b710322559a08bca8f1972335c30787d10f3e1eb41e38117199216e42048bc117ee0e7c0968a271c2a5594771411799722a3c08b8ee7825a2fda08bccd71972159c547860f0fa238643c1971b1a02611c63687ad078e10245e08bf7022e58bc4858ee6822f28044fe86731c2a33b409d8e27022e1e5c9e24ee78b0a16fc3108ce29c3332e43c18a8f2e363404c238c6d0fb61e7c3d683c7087610245e08bf7073e04b4aa588b91c32335c3e8860f0ace214477386711c2a613e3f395aa9c335c6c680861f28ce)) (q (ReplayFast.packedGroup 6 0x33b433f93bf067a0af472b8eb1092a07ac6da81171d5a0a74c708d0117ee26044bf89850f0e0e7c13183f3129623141ec94df0d4e04342cb849b2ed120a633d93bf0cfe0cf415e8eb1092a637c21293bf31a219ec67a867f067a0af475581170eda1f1435c9407128e20a4c6c98e18cf233b43848779053a34045478bf70e32525c30286110c02335ac6fc70b0ef619fc33e84370356069c50089fd00612dfe3db8b7eb1bb38fc1e78eaeb1b70204041840eb1b35f1c67d4e859d0a39d43508e9089d713a42758f10acc319ec33f9660b18f631c67158d789ae3c3ac6acf0f0d063a7ac52d8d32af161ce3b694150811045eb558116a5a719ec67a8cfb0cf24b4abffccfb314a338a327c2e30c9d045ebff82e32d764efc3b68117282a33fabffd6bb0cf21bf433d876d19da33d467d86bb1d523b5cc398ce31032340414e87eb16e214bcbff5873a77e045c67f94330cf633d467d867919da1aec38487790dfa1db433387eb30e63cc2bc7d78f1a015a9eb538e90b1a7069c0d59338b1a3045c67f58cfb09a2eaac44cc6d31123402c26d84d18793b3e33d8cf49cef39dc3328eceb19b31b42308c3cb1974efc61e53ffa7fe38160e981c11c09632617286daad2357b412d817f04aa01fcb4858c784762c3ac62d3a32bf939ce6e18e77061e39cabd7c67f0cfa01c4bd758c385b60ada9ffd3ff1c0d630628086dab17f3afc74b830f1b953a5616582cf1d29387e74d8edd0772387abf9c5052fe562f633d867d0b4e1362c5dce930d063acac5cc17f04a14f9622593e4b0431dec33d867f07d20d64ace56a7ad4e39cabffc30f1bb95c6e39687311a5d4efe9df8cfb30420a74b8d8403140227f4bff98b92866486c9e758b9ad764efac10cbf72d565ff433c8ced0cf62dc413f96b91d515ffe9df8cfb0cf233b467197fd2d762064b558d0117ee3aa414e940b84fe2dc29dfc3c70ef619e433d876d2ffe1b54b3e9821308a1f1ca05850107ce0fac36c82e1277e62e467185db151e4b140ae8b0f17ee08ecb4258b984420962c52c8191a014efe33d86790daa1db43e386fd277e199c70a53bf8cf619e436a876d0f8e629433c867b0daa1db43e385010db20b8433e97752d960afc3d687090ef219b433385fb19da27fc6808cb919ae18347748e891e2603ac0bc93beb14b1c243bc86671da261ce2fd8d012f1e32e2c33c2db12a5611633c867b272f01f49cb58218cf619e4bff86d50eda545abffccfb0eda4f0c3e29599293e338abfec6790cf633b435d8cf4af8f2eac1bf8b70a7874f0c998559990365662bd2c6790cfe0c8c16e8290af3b1c0c38584852d22087c1bb571b99fe205468056e784a20f9c11083eaaa5f3a943418f12aa2f1f1c28093e2a91b14e406d542582365b9aa05c6790cf61db436a82db291a1b629e1c76d0f894e5e03d86d8a6d353149b1c4fd0ac10a261448cde9b5b545c6aa48a185d622826d1c4ff0db5307e56c8c1f025a356240bc81719ee20646d38dac902f205c40d8da29dcf2a3c7738cb8a6af1734a9a534798422b6c0968d5aa663340467d881519fd4b4e35d8ceca21b039c0b98d5783a609026a9c4ff0db9352640498729a83354c6ab401d88f60334a12936305b20574208801d1a810a261448d489f4320441584d41831e062c6a082350a9616ba356c6ad19fa61cc67f46ad8d5a2024b8d46adaf3a3402158c2891959007600e83a708f6502c9b1942502ba063c35681ab034e0ac26a0c081031e507a4ebc4fd272d275627880848d5b11ec9b18187031e0074a1282d9074e502c0ae84391f425eb418182b08bd74b4c05b85eb0c2a350227dc28919bd0ac615895c93041033623d801d074e05449b1942505b213ec1d3847b26ae0334be388d302a204f4356862313aa275c5418ccb17d604b486b87fb2c0d3a864068a8c93af11ec35680cd2f8e4a2a4eaccb7101a32b2469d84330cd033600e847b26c60e9c0a8942505b24d5c27d80cd10e70ab453e85dd9d4232b2156d8451506183c66540cd8bba275c23d9363074e4d5ca05942505320b6400e97ab0d5a0574b2f815109f61f6c09e87932a424c9cac9856d035615bc01882ad056251ac3f48191087627540664521973a0dfc5b240cda21a234c34e86b90a424da4387874d019a08d411c887319de25844a3934719a232ccbd894fc90e7204c66d8a83195a2fac4398960a21b44344098cdb173e33645f58b6705d61aec450510d97e232cc5448b6b19ce5ec409690b184fe428a4ebc45d0bb9237666e880b19c1177600e83a708f6502c9b1815d0bba4cc49e189d70ede1efc2d646ad93aa32e423d86ad13aa2374be38d0091bb1ab44ea847b26c605741d38151003a5eaca05942503d6162c1e384132cbe4434a978d010f2604f454793272a4204b4ac9856d0ade06ac01882ad05622eac67d839306fe417c858909708ee09fc46e8ced10c6234c0a492ab02e242daa97c9d516e121ce096894710e6079a886c9d517ed3e86abc98a7056d10cebd2843293af069c0d5801d284a11ec9b182d908560c04ae497fc93ab11ec40146ad88f64d8c401942505b200741d3815109f6338c40c8cfa89f7057441385cd25621dbc2b687c325da156c356401d93aa578c00e89fd046f202c4f6401da84a11ec9b182d9003a01cc208401d934211ec9b183a72816509416c82370322) (q (ReplayFast.packedGroup 6 0x19ec773883309be4b4cb948f169dcf06040b9969b1d0527567598e3f1e0639c401a8703308a3c5c96989d502e63a0c11087ff092938fe22f8e3e9ce31c0c73883e11c3f387c7814ecf858e3b0eb5d8f169ce30f1c4308e4102d604140a38ded9e2a314e2c5867b0cfa164c2cc8f1130ba3c3a5ecc1eb17b237dc079835f2e3239940f68c4fa5e23a0a5ecc1eb03ea3a0c0c58eea93ab01241638832919b01240238eb307c6390241ac3fd01fa20d41e383cf1c8205fc4ea8250906b20d446649d58442087c7818ded1bed233607e83ef05321dec3b696cd112623343e296e71871233674e83ef0eda06340c2817f0f923884ace83b917b1224e33c867b09fe4f8a1fec2c5009219e433f8ee7007a313c62988351d863b3c74180fd030a39c44ea83fd1c822324466885f11260a84001825d10723a7416e89711ba203846fb804d1be6275c0428e651e2213c443d8f0e9d9f314c7618835189e0b1402486790cfe0ffc46488cd11260a84001825d10723a7407389711ba12756773817d009e314c7618835007a0b1407e8e7107fa028c4648f1711260a84153825d0d423a7478782dd13a93b0e0b4817902de3a0c72080fd0e063c543ff80910ff63b3a629cc4f1dce00f416280490e121c2c33c867f078e0f3c1e58e411e06013c08994e526723b0c0f5822b044e02947418df71cca25c40bc92d92dde5b2ca6c4c4f9dce0fbc14c86790cf61db441a8ef11c8256741e793bf1e2e1f1462786bf18a54efe26f93998cf219ec9f14ef1807a013c0be92d301463c5a773c6790cf65b3477383cf1c823bc426f92d327c63c5a778d6cd1dce0f3c72083cb1e063bc474192d91c423a741dc81752d8e0b140248839119a4b6e41a8400a5b3038c0738df71ba208ac1af809301be0352969c4df09d61394c5e8f0e9de35b3477383cb1e060f3c72080fd2d5d3b9e7108175058a3a7412e83b90542224c46483f89ce35b3474e83b91c42097407e8251258a04e40f58e4102060f3c0b78e711132050a41ac8350f5a632428087b71e213b3eb4d8f029d870f1c1e783cb1c823c0c0bf822102bd20d63da8f168d8b3b3c1f78299027e56741e782c500920fe41ff8ec31d3a5b2c12e83b505423bcc44d86c501c6039c0758df71ba23b24365c09301711b163d686790cf620d476d8f170d8a1b2c6264edb8cf219ec36a4ecf879e232442f88931ce2003c0a181f91e293b0e1e782c5009219e433f83ff2d9a0a54b458ec9060e3c5c07583851166225c73882a700061b1441b4eab811219ec33e97490a7214f424c8f0e9ceb4c8c7874e71858a0f3c1504e5b9e0638fe3818e1f9e2a201c70dc7fb012137b633d867f067a0d1c15e8eb29287038c0758dec87e30b6c6d142638d7a1aec67b41179c76044c7074091822e4efc131809108be250c5d581170e061c2c1f84943b196024422f870b0ef611842368b0f18da28044fe98d308710fc670d8372822f19fc14e867901220a543b698cb022e4efcc6883f10f8a1ae474b8ea9079610bc7494091a77e30f404889431c37045c99886790cf61db4a8b87c49b6f19ec33f82d705710f661ec80510e061c2c23f939907b102460488bf6928f251c75543d98ef662921c5c0f106f1098e2178117278502464a1809104c60e2c6db83d903221de43bd876d161e2a3c0ca97a919ad36de1c5819112860244385877b0872115a1c5c70b0e06098ca1689430122045c9df867b07160f641b983771cc64b6c6f98e1e87b311fc22b438b8e161c0c131942d1286024408b93bf0cf219ec33f8db7258a0f641ba82b9085e01ec03f82bf026e396c6f18e591ce20fcc022845d04a25ff467a8ced060e394435f89fb07150f666f98e6306d20f626f9c03d0cfe19f404d8115006136de131894301224efc381870b0cf636dc96d968b06e6115c21292d31ce136de4a18091022e387ca6a8db5884a115a6d2c7150e323692527d79b2e46293a6c6c5cd02c9251e1e78e3a84c7098c5d54943853a19e4048843b022e4efc5fb839f19da63445b8878f0e364fbc35c8ee7128510be33d867f05b60ae2048c76d0dfa098c76789471de21fb404843f197ee502c6764091822e3b6c6da8db70f521c0c384870b0ef619c433c86fd012210dc5fb93fd085e34046768cd7151e1c6430885450ace32e21c4c87f048102465fb81171db64efc33d867f07e20fcc6c68eaf05720af41b492d925b601fc16d8df31d865b847808e1b1c7e024409b8e5e8123024410097fd0711386e0898e749b1b045c76d83f507e64efc33c867f079e38fc6c68e7500fe05f41498e1a9b1b045c76d86790cf619fc33e876d0226046c70d8e5f2d160a4c78080830d423bd426b84d9317a056494a87c916a236340cd8c909ceb057c0f58227044208ac72f8e7d1be6038cb77884710fe090409c96c89b6b013c02898dc930b2614226843f1925261656d844114f1251e4a3829d17ee2dc42248a8e928f2fdc6808829889a2a3a24dce391c9a1a8472143d99cae38d41e78e5a84c74efc33d867f067a0af4131848f319e3ac2131d3bf067a1c2c3bd849b087212541ec84370cf619fc15e984d1cae2a3c4148e75044637ac0488263072520a60e08dc70d4f0c9c1c9449b8cf619fc9df833d057a28044fe984d31a6125475843d9867a4efc33d98cf1051098e33d8cf50f521ce44fd89ff0cf2) (ReplayFast.packedGroup 6 0x210c76480971ba20c3c01140979d92022c74e80ff000e399408380131dbe05d4007812f10b6233c42c8853021600d438186790cf60424528899b14ca298c81892dd015609dc2978df7010e025c40f8f1301ca297c2838a5d107217a42be84bd093a13b2084c08b1d3a001c732810700263b7c0ba800f025e216c4678859111a042c33d8307050e0b047598a6501563c5c1f8930f085d02ae0098edf02ea1af4200408b800e399408380131dbe05d4007812f10b6233c085968b1e2e1ed42004023811603a4055400f800e39940098edf021605d409380350ef21dec3b986790cf619fc33e876d07720edc74e8ef3007e5b34149968b00460a5498c832b1d92020c78b83071d66374407480492d9e210441b95d925a63c3cb54943e800f004c76f800707723a74b4587bc800f004c084800f000e3a0c76f867b0cfe0a041c8c8351d660d6472d42819d3a374438586fd1d920cd41878a508213001c741800f1ba204240098edf021605d401a86790cf619fcb45829526323c5c1838eb32b7601244198a650d7e298a09ac0ff317104260098edf01d203847648df7106a086c759835b2cad003e0038e8301fe14bc789814f14ba0a742be8a691e22184c3368a60800f004c76f8175024e001c07580e701c63b246e88df72d9a00ec3ad804d284a5b8478a8e4118a607e4ad2400780263b7c08581750cf219fc003824107223c0c08483b9076e3a74779803f0526008c14a9319065601ec1838eb31ba2003c055808701124ce46fb811b2e32390419e86c4801f210442288b7001d042e33c867b057e0b4c78b84ff0db104260098edf02ea001c12083911e0607ac125867b0cfe042442088b3021604d41ac8eb307fa0cf43a18df703fa3c5209ac0131d3a3b7c0ba8ec9026a0a04adf8dd0850300d418780ab2b7626d400595bd106504d638586fd053a0cd42978f1314ba184c534410b8cf219fcb668ec9052a4c64183921b1d660e1419e8341292237da084c0131dbe05d4465885707f210040978135078e16fc0828f112e063902003c0131dbe36e43388883110a22d40038e9d001f004c76f96cd1d920b3c0ba80350cf219ec33f867d2d160a5498c82931e2e0c1c75980832bb20e14787834109ae152c6fb40079106232c440888910aa05d401a82cb07721b44097840107f2001c007810b02121e7c3c1883705020a14428871b127e57023dec76d1e2e1f14567439183fe3c52009c7090ef21bf43b680131e261fac2fd88d2817b0cd4229401380263b241c88e830f7a1c2c37e852f1ba202f4b55833514a50e461c880ff03161c0c466401387221c0c08080130f7a3a0c0c588cdae9a387a3dec1d303ae3744275c52f1e25004eb5d8f17072219e433f80131ba225c43ad8e9d1de60ef4533401382020e4400980e701c23a0c9f68df6802704041c8801327461c0c27580ab011237dc78a87ff01221fec78184d986be5c621c8d6bb1e2e004c9d18e6509b237440e387bd07223b223dec0e9017a5b3a1c8c3911d065aac35c80ff0316399426c8dd1038e004c9d1870b0dfa0b8c9b584070f7a03846fb88cd053a0e64a9f93e6919b062cc4396db286619b49c247bdad9e13ae183864e8723399426c8dd100264e8c0b99217189e0c1c05e8ef31d920b8c08096bb0721136673288cd0f7a5aac74e84d913aa0b3476144d98cf619f426f805f09d6368c78b92d309ca390426c8f0f10ca135c42685390a965c7c6fb44eb81f600ec78884eb1b1a138c78b81811e1e0b9c97648cd80922334b308eb28f7b03ec00988552bda19b43358f110f7a3c4a627c107002621540e4812f077a5aac74e4bd98396096c3358f1293ab03ec73281070026215474196bf02e604bcb558e9d077a3bcc4ea8ec905c65aec1938391872261cca9f845293ab00d4741817301d63994b5f8f1503e64d9a0bbc0f703165d3205ec6790cfe0c1c18795971d39004e43080132cc20f8c1ef83c71c822754781401380263acc0bb8e4102d63b3c01a804910c2136441980df020a2f6419e80df10c223dc27e84f109fe3c447878f17260e165435081eb017a1324a468df680273acc0bb8e4102d63b3c01a804910c2136441980df10c205dc26c8e411d66225447b8bd909fa13c427f8f111e1e3c5c2ca92cd0d42004c2634bd99d6605dc720816b1d9e00d4024886109b220cc082877b0ee619ec3b68ded1e225a749918f0f2b9e4c1c1e981eb1e062f6476480eb189d37b675981771c8205ac76780350092218426c88331bda063c082816b12b2051c0f583d31e062f6476480eb2c3a3a0a26cce410cf619f426f8d8d1b463c5c2728f0f09ae13642a5858b1e2a37dc10789589b470b9c3e08da29b1b137c3bd87730cf61db478884e32d3a39d24ead6df04223c520bbc1771d920b8c0c08e71080d05de381870b06fa05dc1ba80f51ce2060471f8f030e161c0c1be817706ea08ac0b2815f004a363475982c3009200d44ea8e8302e63bc441949d5830239c471f8f030e161c0c1be817706ea08ac0af802501ae27540b24d8d81be03ac06b8e8313ab152c12c866d271505de71f8f0302ee037c07480eb01ca37447418df70126088406a41779d660b0c71f8f03030239c4024803513aa3b9c778883302e605dc7418f110442363412c4ef18cf219ec26f92d329023c5a773ce3f1e063acc02480350cf2)))) (q (q (ReplayFast.packedGroup 6 0x67c303800d095d0a8e33f867912e200ec02e80df07a60f3c74d8edd04ba0b8cb5d81870546021478684f10d423c1235fc8e111361b1435f8e9b09663ac2362ceaf09663a6235fc41508e9193604c800f00b6017406f8ea51d7239a412e81ed04ee036419e835f1e120f4c276d77d028509de09f805b00be001c29c854b04ee3c740a28497022f219447c84c2813303ac27686bf01d613b44a1804d0d8a0264326803b01264ce408181171da51b160eb81c51c1e59fc72c464d83f23b4a08bc657048a21fc42f96a50b16166413d8eca8133013401d80932672045c71d80231cb23b4c0df81f30c9a1b1404c885511020912362c04d0076024c99c8117000e160435fc52f1da1193632e8ed2849703ac12544d981e613622f4c1c12ea513ae27583a32d3d0b66381870b0cf619fc16c82b705724bec1ef81012949170e5688aa70c1a2aea2e0ce69037e38aa2c4c589038a070c77c4113809e044a2c4ce6903ba397a276c0eb01ce3722275c04b00923ad225fcab50c32183455744bd80d6096a24ec7550f6a33da200cd9119bd0ff6232809087f314e43198b1687e303fc12843cb8cf219ec3b6866d0daa52043e343a387c659821cbc5650b110a1e07b837884ef3cb478e85991c8d001eb58800682134ed44df40978746025c2c785931c85025e78d85991c89022e0bf952c8047013c08d80228027381c74481e11b85001e04b80131cca001cb988e208027004c13b8df7012e3c4c04586510cf619f478a82871d06071427e81090a7214f4c6b410981c60824ac2884702110a1e04b866d011509de00987790e1201340038e211be6180473280971e26022c38186fd0eda19b474187ff0fd63c5404885e703e61fec78182771c8208ac90e8b3d0b9a202459d42778116025c3368e83009a001c7108df31cca3c540f980131e260714328810d18a65c9c42f810990fe091204bc0130eda1de4789808b000e388438486fd012e04547328601021207147418e7b11a5042678880130ef2001c71092c51c8204243848097022a18047328f131e2a16ac2e141098b1616541434097800e04ec71040138116025c0038e2104ee3994b9883771bee04242978f151ba2004c755884b124a4b141e54277800e38849628f15072e07cc0848e4104ee21a449483cb9e2a39046298f110116194433c867b1b1a171c3d687b70f663b7cb568f16872f199c0454109800e04247104391809a53aa160d5dd0db1044e089933885030614358413799b2336c35d8cdc82174a2c46e40ab8dfa59da045c7090ef23c540458f130bf602ac73285e7021637440e786551571042e78a808b1e2602ac73285e70e121de42fd80071c4200f433d867f0cfa042c0268093206200c414e81131c82314c09b85b109e25aa209bcd5d155e185c6b1410b815639940038e210e061c243bc8df7026e14e42a980fb04f6162c9628e41021616acb72818904a63a0a09bc0071c424b140558e651e2a37dc104808b1e26179c38487790bf619ec33e8e4118a6042c59285ab0b6213f426b410b8156001c710810b045d02ae3848779011617ec78a80071c421c0c08a837701563744b3f8095009e014c86d9651037a39042a9839718a64eec50a40ab8e121bf404580a70a6d022e0458f15000e388405581370cba3a0a09bc1890d6102ae0458f150cb23c42045cf1501563c4416080071c421de43bd876d01161794bd4852f1ba20ddc6fb828100fe04da1bbc04d1be50b062c5858f050f09ec78742819e2a19ec33e8281097e344426e853d1e1d0a0605d8f15000e388401e87030e1214e42a984f104f65a742c88e8303fa3aac49b864c84f719ec33e98ae811702ac7888f15000e38843bc86790cfe4b14311852f1c8236342d5829d1ba2011c62981710116285c5588d6716ea249c0548839057e09ec1488e9c8157001c710818901561ac474140ab800e38842978dd1031213f42ed858b2e62399414080e7263a02aa140c1c10a5e374213bc10d18a60512085c18501ee096a084c16d01574b14720408b8b8261fc2e34013800e388401e81f903fa39046fb804f2849001e00380ab1ba2004c74181d709d5004e0558dd1000e03dc0098e5b011608741268bd91cc9022e009866b1cb6001c38487791e26078c0e58ef31cca10942fd81b88027022c76480131e0602ac6e880f70e061c2c33d867f04b65a4403f817f05723904759837307a64f1a009c0ab1ba203dc0458ec900263b7c0ba867b0cfe09540f5821d0442088c7328e411bee3c540838c53028a219412d9691109a01fc15c931b1d6502ae00381c703a6399474180ab0212087412a41098026001c04581c71cca074c74180ab02123acc7648edf0e061c2c3bd8f0306e60f9c19f83cb17110426381870b0ef619ec33f810926f6087410d821906ee0fa415e41098cf619fc15c89532f3a0952055c00703c23c4c0e980978cd63a0a045c00700263b7c33d867f011637440e983911d05022e0098edf0e0619ec33f808b106a3acc1ac8e1e8117001c74196bf03aa1d6c77940238cfe19f401d98a0801f0b5c1ad8952800f001c732810700263b7c0ba800f025e215444080231d06022c76480eb048207cc78a408b8026001c73281071dbe05d4007812f10b6233c08592da8047004c76f867b0cfe0e440458e9d000e399408380131dbe05d4007812f10b2) (q (ReplayFast.packedGroup 6 0x1966e08dbd037e003c6e388931bba1c2c3bd8dcd086e019401281131b9e08ac0588dd92d9a5b840f98a3c822719ec20a81f118ca28fc35080d1050a374a032c00f1b8e224c6ee804d0cf617f46e7841503e226746328a3f26721a840ac827b1ba5017633f80990cf225c407180070cf61db444981131c0237a4341819f1bf2091402e8dfb04ee01446db8359078e37d403280230746378c3e48df1022e07c43dc8d2d169213040ae8d7280cb37d46fd8df90472001c3bc86791bc216b42ca806503ee377c594967f045909de071811300ba37ec0cf8df9000e02644498e010cfe19e44b88de90d0619ec3b68deb0d4209dc3e18d9e84ef224c3d98e00822f37ec70086790cf61db43e48df10f72367a02ec0e30226067c6fc80070132224c700867f0cf225c46f486830076037c33d84fd00ba378408b8deb0d4228c449198211be20f3c626405d89fa001c0718113033e37e424b80991126380433f867912e237a4341803b01be013c0c18923010a37c416b8deb0d420174478979280bb097402f805d1136223c49c82a52df20fd436642458226067c38187090aa5045e0288db71246608202dc05b00be045a0cfc0070132224c07181131c0219fc33c89711bd21a0c06f805304f613c41428dfd048a19740cf424581c6026408980071126380433f867912e237a434184f1317a37ec7008007048a15fc9628dde848b19e433d8d4d2866352a0cfc03b0ef219e46f085ab124660846f88db71bd60f3c2aa8c488227044c098c54b0509044e04c81130eb614bc003804d2cfe1de4011803b01264ce4081800f112619fc33c897100b619ec2d8819f0a72091413b81311c0638bc7048e0b1c461a0c35085991add09de7238f2d03f209da098c05b00be001c2c081d70262214c42c88f511de12d400384ab31aa4c24c5d42459c9a3aa47998e311e0259bc79081f90b320ef4ad2419f8ef2008c2d886fd01321d6c3b687f3000e0134b3f87090bf61dec33f867912e2064401d80932672003c06f937901b2069c11495e307da02440cf8245054638c479884b31dc90a8e00386a11c463a7c78e8581113909160038e0b1d263abc75c83bd1dc9067e33f80990cf225c401d8007095619ec632819f048a234ca9742458cf659bc2e18f30833f19e433d8c4d1ade3624232819d8f4a0e9420f4113809a00ec04993390132003c449867f0cf225c402a80df0ef6067c122937901b20cf41af896b05460a140ce81132bc63a9c70d8e9a833b040c00387090ef219ec71a8e371c72390c24d852f04ba125c9668c650c02067444a42858cf619f424c4113800e0a8c341809301be091406c809926f2013401d9339001e1de43bd86790cf61db408981592f52578c13d80910c9a0a147178e0b0cae388a142c09326f2037c06c95e301221dec3b687792f52001c34181eb009a00ec99c8103001e19e433d8285077a1b2c77f8eaf1dea195e68986a11b11193605c96c8850b016c02e8679025e214c42c886b111a5be41428e571d76002c68981a08547026404980df048a03641af937911263c34af18e1b1e6509160cf804d0076024c99c81030132224c33f867912e2037c38185390a9609141518e4d0bfa201c70d8f0c896738c433f867912e23aa41de968f115e3c02151c67f013219e44b888930126013401d93390206067c29c854b048a037c25981f3054512ce00780070e061c2c3bd867b1cae395471a8e67261209742fe86a111fa201c21c8e6318ca226c048846925990a8e33f80990cf225c44498093009a00ec99c8103033e14e42a582450ef61db43bc97a9001e017406f800709561c0c385867b096617f440384390546024406a833d0c9a62ec34198d526123a6c35088fd18ca226c23282a68c9b19e459a86290aaa2d022fec22b06be0352259c0070cf219ec71b849b0a5e1a0cb3c8d888547034c33f80990cf225c44498093009a00ec99c8103033e14e42a582450ef61db43bc97a904721c0c3858807046210e4048815705461fec78242a3809a00ec049933902060264007867f0cf225c402a82a30ff63ac2151c007092e19ec350930918ca23dc0ce8e9b08d211945c5419d800e00e433c867b04ba1a0c410819d1b1109163bd876d0ef25ea404c800f00aa037c00380390e1619e433d8ebb1d4e39b47248f1f1e66097412284970d061a849848b471b1223dc115882108720674645424583d607c406a835f1e15067e0cf81ed03f239b20cfc0990126013401d93390cfe19e44b881030a5e1934007805b00be037c003819f01b214e42a582451d763ad424b8599022f045c0a242458ef21dec09f81250206026402d80df048a5a940a18097079e17f41718eed0b323b82122c09900be219442f88f910fe0a8c0e284b31e3e195c12244b3827e001c24b84c32612166404b8f3309fa4e62151c0071cda5cf473341a3892e130a0cfc67f013219e44b88093009a00ec99c81030ef21dec09f81250a5e1934007805d067a0d7c0d18867033e226c72b8e55054612ca0d1c1030132003c026805b01be5a940a1858b04f6068c1e983cf1e0a3b7498382e3030e275c78341a382063ac475a83cd260e3ab475b82e30bf9067e0e2809906be0cf404980b9009a00ec99c8103001e19fc33c897100be0174003886710c2217c44d886d11d621fc35f82a31d623abc20a82450346) (ReplayFast.packedGroup 6 0x1c41cc80170082036401d803f13da09641bf8237136d096681d922d068e482a11bc8070e524f8204fc78b0882606a039c37f29a5010611b931713f900f640c94f48033270c00c8259013e1f24039803b007e010403b85e3072a00f41de91fb23f23e742bf81df134d0e560398075082100f63e4807300ee178c12c8071007a01d486189f330fe276212cc09f0f9201cc01e803f008201dc1da83b7213a00642f18857213e1edc32c85fd1425006600c81a18f26515204fc019013e06841f783950f261fb49f7872704b10e560d080190f920e541dc86d0872b068400c87c900e600f403b85e3219e1edc4f941a18032027c20f8071007e01d40d087930fda1c9c1ca89bb13c627b44db827f06fe47ca0d0c019013e01cc01e803f008201d44f18411247647dc341827f034226dc471970e90af283c51540bd83a606fc7bb4019803202f44f648538fd61c9c2294843a1ca1faa1a6c2f1069902f63e489f31036277a00cc43b103e027c03a8793003254c405e87412a56505412cc6b901ab107c4dd89e3138626dc45089ec817b00643c9881f013e01d403b80bd08fa1b64a0a40bd9006207a00cc81f083e01c401d803f00ea210c00c84890179006642187930876214c229829d0e4e1fac30289ad2c7a005c00c81b50f26270c4e7807300e21f2412c8017083e03543ea89db13be268411d83a108be00f401f80750336451c20c906f20160ee446c914d105a256c1ed90ef0ac6083c2f7485380ea107c038881f007600fc05ec80707321bec38380bc909f1e3ca8148438f2601d4a0a809f00ee1b64a5a881e906b1b1c45041a1834249041de90c89043107c038803f00ea0c1c1bf827f072a47d240fc23713f9205e14f93368f9308dc4fe87ff0e0a1bec01d80410c4214da3dec12d0c42183c87543658e360d9211bc23713d91dce23482f125951d0e30797e2846f08dc4fb8813101e27cc2bc89de8da300fc01d8f9f007a426403980711342096c0e9919e8d9b1e4c3f641a1876a0682365c03f00825dc2362c41f00e200ec01f80750e520bdc1cc83348d7f04b49b246af883e26ea34dc39f09f5195e2b397de8c9b160492345eba4a65824923441f8c9a17ac20f857913be204c4f6464d883e08dc4fb45eb8bd627ca300c57f24e917f601e803f23fe15fc85145eb93da203c20f45ad808e51ba294c2fd2a7e0e9c9ae82b317aa262227dc673275913d68478f93038e455a266c96f2fd912d61048201222112ce81482051fe9126e8a8954d220d107ea3189fc882b18c4b1d43fdace617ba1e5d0912f1a45621c2c44903324bda1b6cf532116070483b43658ce620c444f942686b7135c2d84283807e010439097b70d361e5436e409f8f2e60f202bc057136619144d840578c92192c501404981d20c3c1418891111623cc4209793001a02ba021c49700ce23fcada84c2800b0124022913b2236401c021800506ca3dbc04f87211812015488a914500ae448418789b90d0614a489c405781e65f5202ac2db09ea56da002c045200e00147b780ef00a900160028307008a401c024911b06b64484187965f222901560028307008a401c04992dc800b00141b28f6e800b0114803804922360d6c890833d000a015402b838511624e8c057436580861c0437d8e4b1c92574204fc7290087011480380f5008a401c024911b2276392c021854b01b200a4013809d013e4c2cbbd84d6808701148038049223644ec7258e4906ca0d6c1b4836d109e0d8c89091370e1e035cb8591450eaa44ec25185030086266450383cb07fa4a24a5182af100227340188a3908ca274c200c1a7075e55e21fec0450092012c26695e3146628e439b980087972664251970b008650d426a82a9055e574c40080852afa57244e68a39031a119411881a713a50e8e2a5839101b21abca26439181ea13c42a596ff09ad0dde1ad8363260a1abc42e42a586820e12151cbab053711ac5c74285a62e52d426d4277a752090212ec7d50fb6115a122c3ab024908b627d8aa283430ee486a419f8f5223020bed3b90c45052e40b8400822f1bf43b687eb0e121de4089c5fb016f17ac05b814a813319b49cf83cb2865019601d867f0cfa0e4202ec05f000e039c071809900ba36ec449800f1bba371c0988dd3092e1a840328dbf0226370408681ed022e131cafb96a4822f04c46e985991bb1044e00381311ba6125c1bb8dbd1bb207e42cc829b12b10196073805d0132224c6ee80e31b76003c6e381311ba61a84089804d284a0192089c0070cf219ec01f8117145d019602e80e70132038c6dd800f1b8e224c6ee81311ba61a8402680070ef21c2c3bd86790cf63704032803d02fa044c6e6843718ca10546e7822b243a16a46ec89d703e60b745a381178d063712089c05d01ce02640718dbb001e371c4498ddd0262374c35080070cf219ecbd28dc50d063392032c0e700ba370404c80e31b76003c6e388931bba04c46e986a1009a037c00387030e161dec33c867b00ca5e946e28683022628bc2fe93391b9e10e40f88c65168e055c40383fd1899044e02e80e70132038c6dd800f1b8e371412e8007112637746de8107037e04c46e986a1092e015402f8039004a021c0898dcf03e2005441288ff10e24c2426381a10c723762089c007112637746e286831b7a19e411580b11bb2372c0f983b915d1))) (q (ReplayFast.packedGroup 6 0x3369458811102633dca3580cd0ec3204c6594427902232d2066c8711322109c4098bf118ce18a452e881319de29945d280cd2a9d109e213881303322a22213c6510bca188c43886290c0a628c485876114c21f6c40987e70fd2297c53192ff084e27c45448bf11376150c6614a638ace18143b08a611026298a532c2fd0fb6159c30288130ca2179431187e925fe298e6508bf1019a5f7a530c81318cd297e4c8862914ba204c6774a5d8e6a62aa3b0c6050ace18a44c888d90ec210ec438c6510bca188c409872510e11d861fe841b0ec262c2528c90b11721e4409688b72c52161251fd7632e291ba6306850500825c543748aa086071c843ed870f26020c0cbaf8030947b150c3c885652ecd28e604a81b494671304323904e94630fbc3e54a2f8c924b3a448c4471121241615d82bd010600bc26b42d98f4e130439b86390a0a15a4482853e802f005c16c49d7802e275a515c01728490f6600b83d89453005cc69440d802e103250bc017316d285600b95a29427005c95e4a0f802e4a4a503c0171b6127f600b95528627005c18949f7802e601217fc01705fd27ce00b97aa93db005cae449e7802e56524bdc01712f5278e00b965293bf005c96b4591802e16422cdc0170b35276e00b97248267005c09949d5802e4e6a051c0170145274e00b966e939f005c51449cd802e4ad24e1c0172af926fe00b94409377005c99349b9802e4a1a4dbc017279d26d600b93529367005c9a249b1802e4d024d6c017267125f600b897c9353005c97d49a7802e4bb2018c0170061021600b808493431f6c3ec81b8933f1cf4492499d89c2010a4cdc16f0f41266619b82f905ee06d23c3c7872699265e15d94cb05b61f2a4b8c7790eea1dbca8f496b8ae215ac26e49698e921d0415b4953adda1fb24a4c16f0285091e3e6824686ef1f44a59400f801e0dda152c0e505490e163c78384813f0e8404f49439a92350249cc4412e0924de3be930c90f3119c43c492d8ca24eda493c78930f524963d189a892471f44bc343bf8f160efa47ec7892801122e3c4848a8a8718542a147f58fb652fa14dc47305350fe63fa83f88d671c1435948f38e76627a478c737248523be230937e91c720444b448b78f2222da42bc0f510ad068e27081a28a5311e429448e189064cb2267c56d099d237607093c4919b0eacbd64005808e00120c3c18703121f2a3b4c7d30ed115163e6854491971e2494642fb85f64932453c72d114d23063079840917b11cc45e48b787425e2a458c7912a9522763e892c691371e14b1747f78f0a544a3d0c03927391d7e30c94a68cef0b3c79444a189425dd2268c20f02d604142cc885b2d8109861308b0f0c6a329a130c6370c662bea067c677089e11345ab40cd802e1e8467787a5186e0e9c3d18cc30f3233dc3ae875f019e1f6c31487cf13e24a2c3fb8793264e03342828ca10e4a4bfa066c7931966181c0668b090bda24c449a895110ee1c443f6843b29e61342067ca890ca217940678c670c52182c1308c370f4a0e7c65986f58dee1bd43e8856729666042130ccdd0bca548cbd88cd119ba042c3c98261125e24d448788772c8a2dac1758ba5068a54fc21d819117e22a2430584d1198632cc2a1c7912ab5134654480cd29e252b46594261874e1f6c37b8261174a0bac5b5829d0a862b8c3bf4261aa7e0644544860b0be1033e17682f116d62e94bd88cdd19a21f3c179951d19f21c9c2a184d1125e24d41309381186e2a24438843b08a2319c5f88199125a0e84584841d019e1bd467787a1296632ca438c8110fda1e4c67b45438c162a22130c9352702204467b8bf12c8a0e7c633846504c22a22268c29d0faa584c65097e31965033e12b84bb05661d144f8848517aa0dec65080bb019e1cec2a18cc309a221c244ac0172fa64dda448c19330f91fce3c987f2911f07bc802488d8b0204140b595de911707ec0fb90069113513c278938c90e3005cbae935490db14e41fc8b170c4e2cfa435c0172ea119de33b8a5a90b7213447c80c5001a130a42cc105260d215e2a580d6904319b4aee46a38f3a1cc426086c10d46207e4a4853e8f93005c3e1942105ce52e228bc0170e96134c35b983b0a2e0abc9a9944102b216c23bbc6450c962c922f4c0e70bd11c3601a80331e951b4600b97d32ec11b2e04d899686f303fc1bc46c5858a0f3c1ff96dd02911abe1a18341242517f681b902d067e411a18ac71705d60dfc18a4455802e1ddc9c49360883f00a401681bc877b1ca417c80b506690e5600b877d2ca2133c0184359806e551a141c99f26cd09660b88144846f1c9c198833704ce0a4a03bc01700ed035600b810100ef028c49187c480eb1d14b02965f2c0501c61f4835907d501063c4860d264a56e201fcae728ae59a201dc6fb0e0e0ce200dd01b068e46a200ccf6103ea3ce200bc01913ee00ec4db841f1376270c225803b002e1ae4365841f00e201d41cc881f0032006c01f89ed06fe278c35d827f13ce47cc3a0971d100e115423e82b4802f27b435780171386006403a807713ee00ec4db844b01aa0a0c367881513e500ee20f807100ea0e6400c86c508ae5c3a00bc01708be107c03880750732270c00c803b007e27b44fb87150d96278c41089b70d8a1ca419a89cf0e1a0e84302809e802f107c4dd801b00ea107c40f8801056e) (q (ReplayFast.packedGroup 6 0x7d40fc90389cbf05e40b690609cb72bc42328b0e9cb342ec7f3853d2169395e80d9101041e46e272ac0e701c63cf2722c9f9101628025d1ce45102a61ba478cae1173a2e6c5d188f1172d39365b6837f174d392e9988d49101e33f2724cb0310322c32085c10b2ffd3916670881b19f9390e7f0906f03ea416a720c30f016538fe075906d214a4374870816d05921e8271dc96f299d38e602290009c6f03940748f3a9c6b04140a34e23abc60362710c1fd03ea451270fc1fd03ea41aa70dc1f51edd382e7f880891ebd38264f486c113e9380e5b3837f173d3806113935a9bfb29945d54dfb8e4637e63ca92ac9bef18bc3128ac09beb18acc424df38c4e18cc66b42d19be637d416882c3241937d66f99205058e48626f9c2c505a60b3c9054df1a35e0b148e1405b892e016a6f6c74d0e1d24de1d789369377159c4dd496586da07644b24deb805e56826f4c75521fd378e80f914f040244126f0d57314b5377e0e481cd1e950db69f8836c9bbb43d48a881f520212a8e551820703e2080c7fa4aa3893607bc0f68ffc80170d040054a978b4a5d0a25ac4b3096a07b40f9900689a314f426846c58d8a3d4253bca731482066c5404a5994ee2a8c52c8ab9152e374e1788a3e8967374c25a84b29ba7402c877820f22b537465728beb0476296a362c1791e8e1b147a64dcda11242146e5c16f0d8937260b6816b210d36fe961941a904f17244134d9189c636424e3c2c3059e4462413c8270f261f0c3e3818b05ce03fc4d348279b921e4c6e68dbf0f261f1c3e182e703161f5420396ab1b96271c14993190efe00bc015882712b6200a413c3ed091209549b988270ae9372e3c987c70f8637443f486930cd6372a6e8c7eb29261c9cb184dc981ee1e4c3e3818b0f8637249784dcd9b9a1e4c3e380fd25e2578caf5439b8e4e0e6a6e6cdd30f261f1c0c587c31b9a1ffc37d87070fda0cd46e896829ba71e4c3ff86fb1cf5364629e8d909ba3550c2294dcf84e226fa6e6d5e504a9372e956825503163726be796829b8f212cba54d138c0e344a6e2c629155d36fe87287ec918f0a7c32384c1118d36ee5418819151936e62b49479277936de1ec87f49b631e44a9d4a6193624c0252ec451254d26460c580ff10d517be2b4863d0bdd1fe617986790e461c3a22ac77b08a9129e321860d0f12129c3fc882d130626443f1878714ba1b84c568a6110161f746a4810b1986339c2e694b68ff3190c405860d27b632843ee85550215129e6a487f9101620342388795094e30dc66e89f119864f7c2e686d30f8e10144ef47f98f12190c3fc8247073a202c235847108be18346d88979125653f40c881951b7236dca9e8c229b7311cc52b4db7aa7e29ca6d8c78719cd129e2c587890c861fe4123839d101611cc235847108be07ac2f286790f2a30dc5d28c672a421c84a9f837b0fb62624ae284a714c20a643fa95af1941368e3a29506918f030439f93752aea231c37b95ee9b3f05c42ca85c693af01344eb4d9181c213426c6c49711ca23b4aed84c49b132bfc587863b16010c6e18d832906c512d60f784b484d319e434e9791005609a4ac64d73a01a452c0fa90f08deb1e8c1d0863b0dea35ca6c3c5650f56539a6b9c199083a4e1c4af4d6fa0f245440e98f7c9adb04b413f90a09acf475486b81bf2301358e09f918503da07d480a4d5d949e2be26a6d17521020ee48b04d4b838a06fc8744ab1956218ec55c4b4586fe0d32593c1c703824232592cb25164e2d146b6863d1b0d35066a08fd91eba072c7c24d419a82465c0f090809a83071c0e790e89a5b183c5d94d138c56066cbe5950485b7014416d80849a2308eca7f81952eaa24d2626d4cd0785067e1cf819e97670e842b381992d26294233bc1790ced0fe632883f88e5b57143bf94b10379134e39987310e5a2eca265c4d30996522a60cc1df03b2424a2acc55b0ab20212599c78d0f223062593cb272fce2cca593c643164d2cfe31d863f15252ad655a8f912392077c8464ab5989a075455a4b319f8e434c0e991d084b3164c12c4b25964a18dc318862b1ac92c965928b3f0c4a2cc2592c62f0c522c92645d7d90f850ad6b7d82b494631ae45184a25944a18dc319862f162504269dd810887f30fe431486371629314e87e81f5202d24b6041807f0bb50426084892d1b0d0d9e1b394370e1d0e16096838493cb1e444f24c4f8bf206da626d82321953126137870e97b315ac9734bd581ba036c013807b05692e2e16793c096eb0bc4234841a842f050410b4b4789822d06b158930965357742b08ae380f2101a568c6bb2a292b3e39c97e49577434c1dc91fc956b42340ec8f54954f077c7c645298fa24cca1bdc74505fa11e4159953f0a5256c404d837a9543118404f4a69874213ea18fc31f2ba1299e023887b09c651b212cc1710b8e248412c46ef8dde299c9b98b9d14ce1bbc5c192a717321b1c52b8a6908a22e3c44e879b296a2e8a534d2c9262e2e5c5c18b5508a654549ac893f15c224acbbb4a6790362e7a377c80f17551bae37786eb30252996c408b8908ca2e3a531c6430bdd29864058cee94bf19e43ca877e9377033431494ae8ed324c449a93810ed113b6391886e80170b0cab3884b0186002400584ec92cf11a4aa748718f4a033441686290f9e181c2b385ed0dde1bcc3fe89671315) (ReplayFast.packedGroup 6 0x120c06d80dd258600a4012861b227657ea72bd1150cce44822c1d3170ffe47f438286fb100652d42d984ab2356149c70a8db50b0539567318e568b0717fc2c18f0320b538de71b8e54a3ff1a4ca154583845e17fc8a28582a3571f5c0c19621005a047c08e91aaa3fb19b4890d2c326c53e766328c5b18be0b646304e639cc6592c8904f899f1a3cec7b18f9d1f112a866168c5d17322a845f25085890642128fdc581212913468dc91b52036421c2689100a3f32a3452d8a57013e29ca78dcf1b038206fc7a84fff8bae17547ff51f79d065bca8faccb7102a32d28f9c2b912de0ada8d5ca5f2bf54686b708a5aa31b1db4b3e87c4a30b44fc9684b5d8e0e1bec1d88334949b2d545b78b5d013e2d5a524c1ab118f0eb4018446d88da231a523c29d2b8929160f190ff0396453a521c07707261eec1938ef2897f12fc54f4583949a29245228a4714861e24bca85670c1a160a8a2c8d30795182665b860919550c8639483210e1d02f605e93f8a28714043e2468f99c2326c66588fd1959091e3c482468bd317a49d1868ea27715d452f4f498eaa3bca4b6c96d079607140ed8f489c6f03ac71b4f7b83c2078c7bd5139838e072c0e48fc4a2371ca419b51198e520bd419a51158df660a286acc6b1032318a005c0e500150c961929772a0471e4ca92407781f24cd403680769fff01dc03683989fef1e4c3f7435f86be4baa6b9cd7315153c1e7848f07239d3f6e07c80769e8f070c0df90d49d3b3a747c381db23313a760e081c51fb51786037806b0bc135ce40a8a8c9ac7408c74e81ef03da3ffa4b2c8191505223e6b9888f03de07b47fb488fa036080488045fd81e601da1e5c96507950d1e7a38d63111e46121a1c3430bfa0d1c9155103a32e07b48a050ff83ae07740e29076a1ef5714c0a50c3836a048c94f50b98c26181c66a509da17242747a781d9215d42e68d88f8b03be421a788c14f25ba00947884f9397b62f945e883c117e538867108f932011428e8c681f921f1427e0b78f9ca13b074c0ea8faca133089cb8b4ff38a2202924cdd2772286494c4cd927c9e2308bc7f982329e133c247888fc5038245ea847c1d103ca3dca784c1c303ba3c2276ecedd21d6074c7ed4ecf9d9e41ce83981db03ae3d3a78ac1b906d93b9678a8ee49e3f3c4c8479082817b3c7c05e81c11e9d423e0e98f86a10b4d7c83cca57148211745468a7b14fe294c067864706fe4892769ced31fd941ce7d981d321713fe67fc90f2a0c31bf43848536a0b72a1c5408a7b05b229fa81bc42508b10d1e1a39208a027033ca24501186fe294a800d88d196d311662286c1200131166788c4528753f267e48b0a935b1dec3bc89aca01b07248ac5007a22647bc102915ca00362646584ff3830658827e4c8151619311667e844118d11e7e3ce879f0f3631127cfc06f00d6176a7cec3cf00150a0e4d182829c73011c71c4a0592de28127c9c1f920b13d5ea2182928107020c7ab4f7d80fa01e42ef4f618a021b747abc07f0bbd3d1e6b190fa9e7b5754aa085de9e7317dc311496984ca25a2741ce8303f207b48b74ddf86524fd24b2c96d20fe07047ad436d92ca0db46ef97c120dd3c7e05e90729e373de40e990749e2f2bc411d8c629e2b58647e481d321a93c4e0df81c11ebd38161dc8dd09b834ffc6e18dbd9c0a36f40df8dc09e23076c0e28f7a9e1f1c8c94b4f0d9516296c1fa8a6c9e170c9c195845705d24d7c15e468d94ae29b4542868d150d3c260ec8f829e0f3e540e691589e0b3db40e990689e0712cc4b68e429e03443c8ea820322b11abe7448e7d03a239421a1c6af0bf90cfe19f834320312ff65fe8eff887e11346354bfd97fa111c5ed4ecfa36e3b3c8434ef5ab8a109496f4ef39de63bd40ea81dd21d53bd693581d721a93bce8e9909503c647b2778c6fb300d3bb67798eed1de23d2c0f290909de73bcc0ec81d503ba3d6a779d6f503ae076c7a94ef183c65b447ca4eed9f1e5b448454ee7890608d2772d1d3212a077c7cc4ee1a33206fc8754e6783ae07148414e5f9cbe399a565d0951f32071c8ae4ac7958e2b2a196c4f309b50c7618e832c9dbf0624a394edd83ae076c7af4ed383a6075c7a04ecf83c23e2a5d0c1e11f31099e13382948ddf1bbc5d04ecb88d64f62764c72f2e35229e5d48ceb18d65304679868d85e2229a197c32f0d191bfe37f977e9d872e5c1bf8b5e9d771e3c34397f7127d33966728cbf193a0b646664eb7a82232926d3d2492471306e91681ff2471304e6d3965d1b412ff65fe8c1b18260b646064eb58e3e5682759c035007200cc7ab4e39809638e2733ce6720ba05bc8444d939b265b646744eb183ee4362757cae106fe2b72739ce7303da07cc8a24e73a1fe07e48cd4e3fad4e39cc5b44ddd9c7e42f224dcddd09353aae75584d69d5b0b3c16191aa935b04944d64eab8cfa4682754c4fd2be1364e3638d929c4703bc0498e232b3d3a7680981f521ed3a6687e8aa383fa3fca24dc49b1546402c10690ee9d270d5c1c94e83a1e207cc8904e7583da07dc0fc91829cbf05cc72f4e719ce248cc27092369ce313a4272922e861b0c345b443b5876a39b65f686bb17dd00de01b868309d25a2216bc05105ae0212733c17502e605ac8814ddd954637740fd81f71fe539964da92be9cab395480d80e11f15390e25a8e429cc7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c0ee8e6a876b3bec0e28e60868f05cc862432d93a63a42182c48f30aa0c12192c3cb12da0c947b981e120dd0c960e781cb1e950c86547881315050bbe19095be851b0a3427642d78e261c5c5b4426b9fda3d040e390148207072c7bd40f9804e09ac97040db81b6440c0f981f921f5036e8ac910f040a47aa06cc0f52921024e3aa91f68107578cbeb4077a1ca1fc202cd56500b214bc06c405980ee0164af18e3a80b3016479e80770306013ca5a85b310064c5c3ff962121321c14015802512fa416c4018083091201dc84c80d900b2518c35381832c4200ac3ff87d7023e047452f9317153600942d994b50e0e10dc027870512fa1bec3f884fd14860bbc7ce81930dd1020e03b88032132036402c94630d4e060cb10802b0ffe1f5c08f811d14be4c5c54d80250b6652d43838437009e1c144be86fb0fe213f406d845f06fa1a34521875111a639b4868812d0b05016603b8183110e01dc0c180d9296a1f5c2d98803262e1ffcb1090990df61c143818e150bfe587c54d8083299e625c02c4083a6b2016606d845700b23d2482d407781b214bc03b95f900ee52d47b0809301b20b5c0818083065a395c29583471c4203e4a5a814f064a364a1a3c3471c8612d42598d6303ae428c4468e9881274c5c03b83bb01b101de06c82d70106040c98b84fd2cda12b4049875b0bae1ffc37d8e151c46518c07c94b50b6623a41cc807705ca0b8c3b787951c422cdca2784d32d7a0ed482d88d303aa4282269c8d32d8912b606c82d709fa4c5cb3685d728c6020ca5a85b300ee1dbca2782ee8127175ca3180f907260e6419382e301250b5e98b80d905ae040c2568083296a567c7b08e62895b0364297931701b20b5c1ddc0fb010616cc9b1851f095a0eec0a78a5d1f9112b6a5a964f05dd0b5e06c852f05ad103e77091ec877702540dc83bb03690b5e3ff86fb1c2a1c1498b80d91c46518c4018103010652d416b85d70baa03ec207814f095a17ec2b9876f0ac628e44a2989729de134c35c82e113be27644fc89bd13d227244e287890f9a067a269c7c51cc60b7c4d789de895b02543ff8703262e388ca5a87d70b6606dc09181212c36398c177440f81b2040c98b87ff0df6385438294b51c46020c2d985ff11a60d1c177cafb16022c1c16c8afe85af4c5c75480d88207036407b818d01060942049d4630ffe17547ff870705ae1dc41f5843725f1020eaf1886f01063cf404940db97fa416a041c18f10de5f3c041840e812721bc04989ad174615545a2886f0126036406d94b52bc60cb4763822f012a14bc4d68d73174652d47b097cf01b21f5c07d8ef325ba147c2958d931c1219e4bb9828b23ea0cbc62a8f9312f6610c6224093968a036406d94b510de3d84be795e303d616cc21d80930322025422b82ef303a0cb42698ec7037a17640418f7d046a38e408186510c42527c15d945108be524c3c0852b05a2560c72f8f931b2633947ce83a10e26106446b93dd12821a1c3448757136e03ac79484ad13364c4c6ee49b7a38e0ee484a49ada54e1762177d4b50a160bbcc2e852f2a72107a06dd5e30906036c7734093968a578c06c87d7045e01347638093135a1d1c2858321206121be5a297cf2bc60364a5a85b310064c5c3ff845f09063b1c37d8707045e06444db837d0eb603e447483992baa550416b82e5034221bc03680770ee209c4496897b0d1a14bc76e46e997fa3e743748ce48d1b1a3453949b7968a578c06c93171d8e08bc27e95f101f615e478187ff0bae036404a81910e0e578c401848308be36d497082e1136e27444d289d913f226f43c4871531353c0e06c852b0ffe1bec6fc931709fa57c42bc85d701f614bc5a295e31d8e08bc04a87071006120cbe78f111e06513c3b787c509f2505416f92e09e07036404a81910ffe1c0c98b94b50fae16cc0de802b2b8a5cbc3df8f0b20b63b765fe8f9d19ca1ba47794b4581b24c5c54d4aa1914e342c3078d22953713f433695f0914f2a4454d860d1529160e6168aa1114d036eb358ec681b303640c180db110d03662c180d901b63cf49af896f25f1160e2c180d901b652d47b08b451dba15547819007a8c65162781ce6314810366af180db1e7a160caf180db1e06401c5a28d73293e155431087971efa2ed43ff80d90102445401484b8a00f160c06d94b51ec23b742ec445985ea1162781c58301b652d47b08b451dba3c0c3108d729e07036ca5a8f610b062d1476e8ee7045e35ccc0e87252926107ca1c97089dbb199c767875517433b748f68ba1212939ce8f7902b0a7a478a731ce550eaa388671097109caf0d7ca3092ea9bd30d9c94c4de19ce6401a5a2c0db0bb1214e6f490f08b07036c90f44f990a6115a1fec56707f9036e06d93170ffe395c27c870728c655041c985db0b06596c16e855f07311ba673686bb074232c464f8ccf0dd233ca2c1d3170ffe395c27c80db28c655042ed8579100647f4a5a85b31b6a593c293914520b500660e9801881b71ffc38386fb01b60cdc0d093171cae47f4a3185271dda160c83c8de1296a518cbe78a5314e6295c5438b4514d9160e40193172109036e98b87ff1cae1beca3188030b06036c70a94590906115a06dd463262e200c73180db258615e422b40db90064c5ca318e630ffe1bec06d80d92f9e00a4afd91ff077a114a731c7d70842) (ReplayFast.packedGroup 6 0x55942c58093001217a4297852d0a4e37e4008870d008e016c8dd90871b9246cc4ac84e910ca23e404780df1c6e4d8c29c854b1bdd023e8dd83591072467416393192351016e6ee8755212a47744ac8865109a23e481589bd0a72152c0d191e28013024c2c18009002307ac73189a10a5a26f42a6809b0a8e215c21585b10ede43da004c5830a5a149c6fc852f2aca18142d9858b011e02cc00480df01ce38dc9b18f4f1f5e14e42a5810500b63ec2004c12f00123edc0e990bc801305b40238eb304ee3d3c85984e90e9e20e44328149028a00240088111021e0f523a7c2c7059a429c98c909687ab13a47068e11008e20dca4a8833108223ac057979309620c1c84b878d18121614853890b07aa21421b2c4e91102220c47588370d9212c213bc16d008e25640e988651f5e13a41ac88391f360b1c98c8fa4825f05b4120887f1ac2217c4ac8f4e816705b4293852f2aca3acc2c580eb0eaa02cc0978f5f21ba09dc124865d21d909de023887f11022214423885f2746051400480af07060dfc41c88dd09c23fc46b190e0825f05b42c5895903a6217c43f82490cba3f72059c16d048221fc6b0885f1aa5023eab2843b1b3e373c073827720be448c0e9874f048222049d1885511d638f429380ad0166447c004800d011a023c274812f06ca12c213bc0e72aca1d5483681d3221a22049d18e4f0a5a149c05980bf126e37e41839009222e26f413385468127160cab2858b04ee17a442980931bc1214e29788531f16452c843895910c221949d188f92ef2037c71b93630a4e14e42a591b31bdf068c8da485390a61d548ae48539bba03a44294ddd8eaa3e62429c7551f3242544ac886127465de22f4d1130eaa440213bc2771d061d546f042778b0614bc2c5827701be039c0758e3726c6373c7bb85390a96149c0868fb100b63eba13bc5832aca14bc429858b04ee17a40b682411ac321fc440885f27465cb40a24853817a214c6ee87551e25214e0e981c10eaa420a2f4c8531b3e17a213bcdcf02da358413b8f769ac335846eec7551f0d373e7b287551ee137164098b0e9b3f05cc82f875520d9358e2a589bc9ac305b413bc10d04ee05126a9c9591ebd352e2d285a709520a8a2d1c5a31d552c5e08d955085630ac466f45838b062ae69b4931713a12a5e4de95f11fe5057e3eb818302bd21b64368ac50c862ae2436c62b0c6e2b020afd617152e057a1fcc86d162e0fe458f4bfd82e62ff2524d6bd2dad1ba63d686e892db08e44b649bb834e292249bc0e91c81181e30389ba896b064425a439b874e24da172c2e5073534862718d9e8eef18fc3bb42a585860a9243cc64110f105ae0b58e3494571f04b9b44b78a1a12da4b4c2df051d0a36369828c85ab0b544b44513809a28aa267c513099d035627e80d4988b0b9c6a949e788f2279a5fec0e727552da60fc81fd20092d164cd81b8967f39e46f781fd1da90f763df85d317820f7470c4583aaca160a561c1f303fa4052558cecb18792a8698b8320948f2c5c1fc8df4938b548470c4583a8d61744550946b148e115c22e82f70f2a160c2e996230ba21d442b095dd0e520cd4ae385370a1e3d5c4e24a47a8d617445238aa18ea257c2523c5830ba6588ca3584f9138a109452142a38ba6291a14dc2a30536119c6364a959dd23a247158e051d49291e0278e190b4a285a4ecc2352b66046c0184751a62e042a2c1c7510b062e8a3a8c5d10ea2276498b95f093d3338c64d863f1995276608585838b064c5c3ff86fb13d1160ea3589d084db013c115826d0aa61c0c3bf426d884209b42c14751aaca1d424e9c7950da61f124e2c3251b751d464e98a470ea2276498b89c4948b437c54a918a938b13f44e249d9948e4c5c27e83250462054c55085e28ea3274c523931713b2088c1158325148a1d424ecc9d3148e4c5c27e89d9138b06344e285e293b34c5c192822f13b22a86a358750948f291c9b4832528d636ea54dd8d91026380a54ac1c71fa5291e27e80ff0ac10c16026854b0a8e16c4211877d137e0bd41824a458e4a152cc3a87ea9487200c08549e99c2a4da24e9c9d3262e4da44e987ff0df6200c70a8db493b3054c27e85e293a727144e8d5990513337c7d0828893931f6c0d5842b085228a46e7961a938b51ac08549bd81ea4d8a4dbc7d508a2291c0de49ad920a0ba24cdc7db29f125167b181e120b925063ed842914521dfa474cf3b03c23f8a3adcdf30eb5229e7cb902921264444446c959109b218443293a3109a21bebed837f11b91d6ea878ca68eaf5daca1885fe8ea31d4440c881315b51d46562880b15851ba640798d08d1b229c55086190c223412148c32b25c601ec14846878d0e2cfc54a8645155d1a1e55b8ac10c722a72291d59f2daa40c4285980e8797148c1e5863f0c76345a1e5cd210c8a35821ddc4ad071e0f2cb0a438f87760e3c0e281db1f090e3e8ad81cf1f2d0e361c7838d010909b63a586f91cca09b41ba4583846608bc1f2848e8ac7158c5628df7156d158e5588df71b89038e07580e3207113b627685630b0642440e1907e8b0743fc0e8906e8ac713b452281d5201913b6276908b21fe4342276ca45239e06fc8bd44d389a613b48ad81cb212513b66a581d72101134e8cb90e9037e47aa256d6b31d190f2e7478f2f038a39ba1ddcfd9232e07048f543b5876a)) (q (ReplayFast.packedGroup 6 0x372c7f2406780ce26f2063c54f06d61aac3a6408f8a4e147429687bb0f82174c28093170aae019c16d8235011e1f642b581a9035a5d8406385b0811f109431187d51dea023c3a585b1091e1df4c5a40c78a9231241ca40678a02174c2ab82db0a5a1eec026806713ae15343ea86a505c22724ba340a58b0600043e080112c6a188c3ea87e9014902ce034842109521f5434e86d901662a6c24783bd142d02ce3a2950708a50296118822f137a4c5c06880d306090276885810f2211016e43f885f12b2358436240198a3627da008c0010f76174c2808583003214b402d86d913ae031c4d080b301421d1435480110b4a27140d18b44802352d4008861f227e06e49b8809d0149031e2e9805b13ae160c293851d00021eec12185a50b4e12a406342438002174c00c805b13ae08fc28086d9014b52d40a4405b8b0600043dd852d0ba60b84aee931700b62684059809b077a02843a580a50b4a271422940a58292027654d8e5480b7160c29395dd00024c5c03d87bb0a3a14b429792950c461f5404e805b047e052204ec5a71a96027437c80a4813b151c04e8d4a847f12d42598c5303f22a8a00cc0010f76174c2c186d3003216942d384b713ae031c5a2899b0347517c22b40198e42000436987bb0b06149c34e8019134202cc014802701421714008861f230a06e49b8828e803300042c186d30ba6275c280852f02be187cab281a31c8612cc4eb8019134a2a0453e80850aae0c8453d9463096a00fc52b41a382be55942c1861f0e4200043dd85270d3a1b4c2e989d70a0214bc36787c10f5a162c52080bd03465024a22823d05b609942ab91f307f2229a11ece5f1c6e3e244468dcc834729042e985b316062bf458089af010a155c57d89e51ba1057e0048582803306fc00c41499b8a2c0a097c1291d1e394c1048de6825303b473781fd1bc903b60f781f31bfd037e0cd83fc818f16942e9817d0faa271415180ed08a502ce4d095c5036e06d421497608127057c401408f8a925d1a033c527099e14b431187d9141e06bc22c85468003000455c405b8a9a14b428592950c461f5494c96130fea114a021c81b1026307a008c5b10ad6188a000c5c900010026b1a86228003174c2e885830b1600242d380012aca14bc386852d0a3a149c6fc91d9002238dc0218f8b2376421c8dc91b52366406c24b853d098615446c688f7108223ac05f84b102521b2408740439bba1d548f191dd205639cc0d188f711ca4e8c42597db06fe031a008c9bd13ae153429c80111cf246ec8da91b30a8e125c0d188f711d65e4c8ce831d04cd004615f870d1bba03a43aa909523c647740d18551021e23dc0ba81292746471c49b82df234d00062c1852f0012169cab286050b1614b42938df91d6600440f580431ce2023c0008e37167e0f74059806700b648e40fe903a80b7024c02d406782e605e4856405b809620cc03388eb11fe016a059d23103fa40ca049c2cd05a60b4498c91f08003169c73881eb1bf226f407a854d2a32000460d8ed91bd100062e989d7057e26f429c85a7011e17442c58093000208fcb754093847a5baa000c04b1d660004419810f27463ebc85981d30159023e0f58ecd246a07f40ff9035012648a2021c1eb1d6637e42d385d30ba21eb421d858b01d61d543a980430166023c06f84e1092e0524121824b07060b0c164812f1082211447288ed1202131c25784b10f1a1a2449f893b122e25fc4b087e3103a18d490193192429092e0a4849709c2012c07587a1107220dc4198885132a2104475812f09620c3c3c68689127625fc3f1824b0476074c40e864b21d9092e12580bf0c6a4162121c0eb0346043c47b8383274604ba0a4cfdd03fa3d12097c0af2bfa382a06fd27903fa412a047c9bd13ae153429c82bf021e023a059c17302f238cc1ee90c8811f03d40f58f1924f237a40ff926c808707ac791927f03fa07fc828809324dd00462c1852f0012169cab2808f01be00447db90bd01ce074c0598da725fa40ea008c5832aca00242d385d10a5e023c06f85271ce214b46fc851d0ba6162c0978e37002205cc7a790b31cb23f9c6c68dc68023012c75980431f5e3ed424b865d0021010e0218e5903a6090443f888111ea4e8c47580bf00b640ca021c0430d861d3c26481d311ea0e22097c5a71ce23acc6fc85d30ba226f44eb85392a320afc0a4804302e605e4709812f215905267da865d2dd5010e02580e71072010c4428d572165037e7d890b5246a039c0b981d30cba090c29a888122d64e8c05f8a4b044a40d2047c5270ba214bc2d385d30b1603ac3aa80df0166023c03181731ebe43747f890ed092e14f4b08974a811f1d540758eb3011e3f747e88f450cba138429e885b27ad023e0258755029209dc270808f1fe214f4876408f83a6443404788810706631213bd2790a7a412a0a4c75501d605240d1810f11ee23941c083832746212c46e95fd1fe1052693c90dd209619745fe40b38a4e147429685d10a5e174c4de89d70a720afc059817302f238cc864812f8a8e1efc5e0809d2c2e09bc1ca40b39d66043c0598fd0821f012c4ce40b3a4f2437432e81d30a6a02cc8c440dfa1c23f5493f817303a6443432e88810a6a4e8c8c780bf20a202ce1128a4a812726f407a854d1bd1023e075936680b7125caed84c680230d9412440098b06) (q (ReplayFast.packedGroup 6 0x3c9a1d8c7932a410e564098cc287131f4c534438386b232a42df8cc4870355cc9138b5686d7204c5f84365887e2f8a1b0ccc3102633221acc5bd0b6a32d21abcce1150611345f543138c3232b2182c3050625033e0678a8d16de11245fa43138626196432e91e486ab0bd401843058caa0c12189d2810cca47aa182c65f0cc6479a0ced3a7033a30ea168cce118c611045f542c7a0520834888425b84b633da161cf05221d0b069628266857f319c0cc8cd0854733dc61b83f517e109de769902684df63446308c312e6a334a136d0d72302071c7e5426784ce424c7cb81c722b5099e133908103823d72133c1d3037e3e1212dd8911965092e4718cf68483063c9b5423da2825e248cb4207840e083487d41f7a17218220d4cf01035207dc0f69180835343ec0f8913481d73ac483540e981d646dc0748f9481d703ac0738fb28263001c27484e11e41027661583f517c500f601e8cf8811f04c404780ab0262187c00081a919ba174c04786b10e06000404e87ff01210276a78809d1d1906a604787030ffe0244098829d000216cc0d483d913e60e4c11e41a9811e04c414e845282bf095454a41318002337404787030ffe4a2c048409d8c6e0272047c08f035102fe2b393b0812741540f79196811f057c04985d30ba2000409887932c9202fc2b598172ec2266c21083af048220fc047849b161102fe000824b0126057c098964908a21e4c13387db017d04c60af81312fd6096a098c001087604c40af935904b5099e23f8392817f174c2e8808f017d06b60cc8a3e82bf057c04985d1262e59b20afc15f0f26517c0d6425ba5165ffa049c0930353000466e40938352024cbf593590002092e21d81308127024c0008cb2812706a422b8793262e1744125856b178e52d412d80932e1a0d6a12dc803262e2f1c3eb8793296a15acbe782271d5616c2125c1a908ae00041258793262e10ec42194631006181422f8c6719a22c246508ba50336374a125c43b2bc6319c5d28cd104965ed4c45424b926a4e0484d97cf186d091e07a9468848711ac6354241b0120c4a0d4c15f0f26517c000843b035204c66598cd1151233745848bf1055a04c20d4c1a902be00042d981ad003a08f66598cd1151233745f88c3713ca21c4650846f115a2e920d6c793000210ec27c86051966319c6688a8917662fc20d4c00119f5057e000815e8347319c2348ba482bf557cbff4131825a3442092d29d12cd02ce01394e0813b18a459c40678742091a000c00109fa59b498b800109fa59b403388930e12042c14e80b30c9e0272087d43106ad034eb718ce2817f08d411995b30b4a05744a0872c815b02fcad388dc811f01342fe4067800213f4b36850b00ce1f54392808f0a9a377c749408f800213f4b36850b00ce02cc08080d309fa023c05685e281a701b402992bf0731031e1aa83610e1d02ce36b980f2a8102b62e980d4814b5b145b4914103ea415204ed3ef0bc5023e3c985e280cf000427e87512cd900060008067011e2ae427e876d0ba6005c3e2408f811e160c30f85830002019c2979565011e172404e80ad053a1c0c3ff87030e1602941b98375084a44fc2429591137902b63bc877b024a370455084fd0e16158454b97ae813b000403385830b92023c14e84fd2aca14bc69e87030e1619e433f876d030602743ff87c5002e25a471f83211b7a144c1ba80a5812219e433d881315365bac76b409d89fa060c2f1408f80021c0c043c7ff0215019e00087030ef21c2c3bd867b0eda59f4b3a98450a024aac16d8067053a021c229842512820f9c40383732e0656740488a9b10263afc4a38c32810f0004c22967d0e06021c12d87790ffe16c4098823f045e0522043c0012cfa61142c18703258a1ffc12d852f1b820c82033c58300021db4b3a877b02be188c368845680031724000401190362c2a000c001002214044ba807f0dba52d44e840118b0614bc008405b94ca63346fe401180b600040088067044e200c3dd85a51336057408587d50d4a1cb2033c011010e08cc02d815d02b2169c2c192c50b4a00043dd85010a5a147429380090faa1dfc033869d013a023c05e8320813b4c5ca5a82c0811f1f543bf815904da57740598560810f0004008805b02b2169c2c185a5009e1eec00487d50fd21dfc28e8527137a151c25480d104de00c2033c2e1076240fca54405b80b614bc2c1405b8b06000400880a500ce38dc293852d2e6207ac3dd87c10ba61eb4280858b046a109402d808f010e57743ea86a52b8a107c77a81bd0b8a009c063809d236a134427091b2813b38dc7598e5f1d5a229c04e823d015a407204ed10b1fea14f404e40ad9b96406202dc0a50022160c0008067046a109422f8e370a4e14b43e097311cbe07ac3dd85d30f5a1404302843b0b16023caee805b010e1f5435295c5083e3bd40de85c5004e031c05681ad021e42ec72c865d193502b6056810f0d8a034c0d182490cba431c6e590aa821f074c4ac885f10fe092432e8fbd1b963eaa056ceb3138e043c0e9906b20ca419c0568fde821f3dbc7b48f6b1e6e02b629e810e810f1094311810b206e06a4bb087ff2f9e2d7202dc19103d6162c1208dbb064222043ea86a52bc652d4be793a32b8a29640de82bb0cba021c02d80ad1edd06b67b281d320bd068e43f8881108e4e8c43740d39fd2) (ReplayFast.packedGroup 6 0x1ffc38297cf00b21c540648605184631742b2854517b50f7627884da86af034c03397cf0e42200c22f94b506ae0f740ce8c31257232aa390c80308be5f3ca5a84470e1a32cc3c486190aca4ae462887a711a20e845eb470d8ffe1c1440184dd80b2186c06443dd99624ae461a40c9819219ba1abcc95257230aa033c0671992019c66380670711067626087370c7214145a0835680cf0f74680806707ba33ec6368cf519721864362897f033a5e82221d26324be164c89643dd888633e4033844318d63b241ee8d190e423adc6528cd512621414b1543dd994a54a467984c10c8a115c1ee926288871c340338443101632846689857125e32cc67797a107422fc2221c80b08850f7626e928909b625ac1ee4443888e33bc6508cb30982191422b8bf124c604b4944896b21a6389c301406780ce332466383899016330a033c0d300ce3404636988919f6329c38a838919ae18e447e8cb8871332e430c86c512f24aec500897b2c9e22240c8838917565fe40cec3a117ed019e0698067033a392c67c419d833a31aa1c4c745055e1ada0cec4432b161e8c652980b11a63354390819d2fbe24bc2348ba907920e246754443994a1d2ca9484428e974e9c2348ba91112095a221d4a113164a6cb27819116ea110c5d492f516dd0e261c48bf48e4332941ab8cd480cf019c386c80b18cd1be662d985718c1019e06984470f461be44058cd117e232cc31d80668df3115c223880b194232cc32286190c3649a22c1c80b19a10d5e31c87a085a315a40cc863910661e82092c43f024909a6096981881a72a0c03ac2b100ea0b4406988e109064d7c98b96451002201c37d8e150c0a0d5c66541a784d25d7c29980bd034e15d44cd43578fa2337464d8cdb173e2d9c1ab85050e2e0bacbb2893081a70ac403a86f90b060b4406987932bc61f0c3e386b918c60fbc401845f18662e7c66d83a529c51be6be780748d1f252c48d87208b0752d403a4357997a4ef464d42d180ea0b4447084832c860d5c6b48d991b06351469385650c725e54498892f1296246c4008d950f4e1304bd09337182a16841ce839f053204fc1f68c4a86af01d416888e1016e590c2c183571ad636146a3870d1a52365c39893db0a0a2d1a1abc2d10e2a01d4470964306ae1be43474721af2e4cda2c1c72100e90b4603a82d12f9e578c401845f19c2160c3a58c628b07351430c85828e971c543a5470d8e1a35aa37cc6f919790ec640e85f480eb01d454141578f56151203acce319ba042c3e788450e5e203c66f9645197a2fac5b387a30892215466593b30ad21c94a358cad0c0a04b40ab8c33073e0ddc3fe846f173e01d449793bd0bda326c2818db680eb2fac65687912e4213ec66d807519b10dde4c6898b2fc20dda0abd3b32c8a2d9c5f5879301a611ec1d389f307620544a10813d0f86055c2008575005e5d7c14a90b119b1055e35c8b6717d62e7c4508cd92ebe1b3c2ba802b02ae216eae183ec90ab042c407963d19bd214e22488a0909b1b1ca8a4847835e59544f1484598c6338c65e88450f4632b46658beb055a066421f83a10f2220da422cce3108a3e8466f4845ac7a042a420d7f714a120e69d29336906f15a440e895e90670e843c2881d8fa660c23d0c1992cc51e3627c8ff68e9f28c4461474b995a2fac5cf8619013d1cb63ca962c8e43120c400459f9e36167a386cd850c7234a237ccccb0c72326a069c0d30bb11b4e36981c303924252369d08303aa4572368d17f1e8e474a2e0c5c11d111b260cc8924824b11a4092896285530aa4b0746c5888e1c543c487e28d87380c66e40d381a6016466e46b19d1a38bc0e98dd88d132aec91f46859ade2c9c7c881bf1ea91996119895b045d034e541868901a6042ca35892d258636fc34293b30cc91aae30f956a8c131de4304459fa1123e340e3914c81a72a0c08586890d5633746df892d0f265154a358605032216cc65e8ce3199632b43d1872f29fa2494497845f1176246c2cf813f046a6274069818f13ad034e09f845f08761ac40de80d302420fa2358c13f08be10ec48c8beb18660e7c1e688b08d571a249d9469d812a26dc0a7464f8c9e2cc2344d81d0215034e65e8ce31996318c06989328ccb14bc133464f98323e5c0ea8f5c875b0c041d682708c131dec4e797a88bfb411491f9133244a48442f4c0e5213d09ee381827b0aa516fe3b787c48b4b45e486581c71f81160e6b48d99190e312cbc28d448853453c102910483db10a40f691d68a9f164c2c7910a8a93059c8a8821121dd14f65ee819b180d14d680f8209229d146ea3195ea807b2e8c01e45139b26339cc498cf68a03020403c856089ef32cc2da8cc2840f081c80a82032009134626885bf0b6a302a268cc010b7a300a134cdeb04d1133e64a85b5192d10a60f6842889931f1c3b883ea8497566412544c7818e124a1f2c857005255520f8c9cb028228320f6c1ed1cea43f40ff90f482cf08141059106823b04741f2816683db07c40f69136898707bc0f68ffa896b0f344a444b39c3e3fba254cf971c363d0a0fad049226e07d48eb435189520d42257cf8f039e453a254d25b0af615f4866445981f6116224bc80f1a7d1166a5d95d08853456c1019110884326145f0844718410ff630b861517710cc614983308147028c3e543dd89ee13c425443d58cca)))) (q (q (ReplayFast.packedGroup 6 0xa34680828d198e0a34390808d0f461c842b4828d0dde003423f82fd0fa2039c65293bd125e117421a8bf528ee0e7427d8cf90ee239144dd975f19d5039e2f28d1908020f643ed8ca50a0a1cec9de8931120e27e407387452bc2298415786b281cf504429f400d851a3404146800d198d02be09686f8801b1c84146800d011b183c65b400d8e420a344f087d1001a023428293bd126251241c98cf908ba228c5d480cf16de0b4418a8ec1061502361468ca4801b1e8c3908569051a278437782f7194a5f7c5fa800d2b262ea42378c3a801b4ef449a8877125e243c49885050f4615a4bef87d10322117c18381eb175233e42378c3b299210ec65b812d0f2236c42c281e903ce16ec2db80e7049222049d188eb015e0034046958709610a36390828d1992329cc2b882d130618445fb94970e2a33ea146c6ef051a11fc17e87210c220e1c21a81910e1a2ab4405882d13062fc438e8b6a870f1bbc3868389060e11fc20083d9067a18443e885e5082607ac2b487a330ae5f7c498882d1016252c4c18d4913e22fc422686e3292e1e1c1ce839f0e22339cabc8c3708ea0f243ca815111be33bc7138cb32a421a5c45a84c1266e04b42ba84a5071a0e1c85a428d8e420a346648bf70c221e2c6539857126224bc416894b121e260c38e949726621c546d28b7d1b5a35541cb84ab1bf61ae436789771b550a3639080d3071218443e885690f461c34c2b97df105a117c4058d4913062fc45d289f10e3a525c371846f16d61c641ce8c3719ce054414689de8dc7260c3c594970dc6239a390c6ef01a61c84bd38cd48ed31e4422488828e431bbc06987212f4e335a390c6ef01a6202cbd38cd08d1f13044c0868f12fd1c364058ca08df316e405f46f5825a02fa2a2cc310a8a32aa377c0d30aaa019a351c453254d17ce4078cb2824b2e640928be4862f2e940cec6ef174d019e03380d3033a0c5caf194b52f9e31942f986a318e231f45c88c250e6e130428286390e191a8e9b98c608be752d463297cf2bc64dcc2bc8c610be6183c62d8c5f0f4e130431c93bd1b7224c42dc894b1726205c61345f398ee31bc63c83cb8c7214143514317833a319c0ce806701a615e418b8c751922320463d87830b72607464285050c72183c05f812d17c10c5e0ce80d300ce15e44078c6885a31c5c1bf82eb062d067603380d305a2578cbe7819d079632cc2f9825b2b9624d49c0819910061ffc22f86fb0d9a10ec0d694d105e22e322f9d37319a10f2e650819daf9e52d4af193730af20f2c0ce85f30332572c49a93810dea0f0449e8ba68deb572c498894b18721e7c44e8c352f7a2f4a2f9cc310a8b0f04669419d995606646168cb10a8a4ca40ce8bb68a8b067469b43cb8af25f3ca5a95e326e60f2c61583c119450f2e5d68d051a1230fc37c8d0685a3019c06985f3303a1c84168957f0a8a346c69d8d7f1aca303cc1f889d0c1e572c096892f121e22ec2c287b1116d0b462f9981d0e420b444388ca9197606642b395cb17ce0f2c3cc8cc4879710fc1d0879110390b461e585f3303a1c841688be517d2066431d860f12be1bd4497891b1f262fcc2ce84bb0982095c5f742d18be66074390843f07420b443c8876919a120de2dc98191c52559479247698f460664307883685a310fc3d18c9519560b4465a472197e232cc3c9843f1a5a33422f9c3cb0e42607443f85451a3634ec6bf8d65181e1cc41e0889d0332572c2828c470f361da46bc956916f11516abf88450a8a2fdc3e9843f19ae0664282860f0be6032467f4845980a35646a18d0d087e211243fccb917ee1e4c9488d2d19ad1c861e5981d0af221fc39085790e5e221424b81992b9614143078769124a11944078b6d18720674ab48cf0910b203c65a48838ce609fc626487f8af221ba438cd0317f2345c41c8d0e90ab10fc69646f586ca32545f18c990dea325a390c80f19890f2ec0e83cb17562e645ce8b830ace183c5cb874312561c843c98a508e43159c3078199087e0e843c8881d0f3221c21e5d81d079621522a2cd1b1a4a34cc5ff879d11390f2ec0e83cb19424a9c21d8544835b183c0d645458e421e8c322854490731e6444e43cbb03a15e41e5887f0af220e2438cbbf170a1e8c1d0883687970f2c42ac8830af2215467f43cb8af20f2c44281990c1e220c43848858af2125e4078cd2879715e4ac084970796220e21d92a68797203c1e592b290ff2f0c5e68bc517761e7444e8b8690e3203c23482f1133e28fc68b486f901e328a430c7930f1921566538cc919ae2fdc422c79d05a120e64078ba69067304c6d4481f9af60cd2404d09b1879019e03387a18aaa034a3b9c56506ad1d2e14f8839213517ce3b1875d0eca20742f9472199762e6c65485050c7e159c3b94545824a4acc5f443578fa60e843c8958884d3329c4048ca281930e84134406781a6019c06483570a8a31fc6398c830e42578c5ca47218a0a18e46468731296a5f3c6328c2909821c3614f881f266d15161ab85448df306649944545a96a331c66a8cf3033a329226ed00119f90d5e3868cf88193034c03380c906ae317caf194b52f9e330c22387151976330464b8b9b185e066428283a529b50d5e3ff88030e0a137466140c981a6019c1ab80c92bc65f3ca5a8c651846316c5c786f9053e4972064cc67296a31943d386751006) (q (ReplayFast.packedGroup 6 0x16429f87c7097613041f78bef0e822004be486b708be120c5e8829917b61eac1d283d682675a845f940a98192018c057862d001a1f5409281330f26578c0d0843b0152120ca98880710021c0cad581970fa21414147892f121e150c5cc8cb316c232c438b8248832f0e4c6688cab018a01642da812d216d02a6af18793032e0a3c4978935121e4e042a18b99015231720cbcc6119a232ac02c85430f8e24541f788bf116d04ce0928063015e0d640998d7713ca206c6594133996a27946694125b03a0032069c36b17ed03260648bf706d6018a064c0af00c6194400680d3019217641c181250c5a18542a1890b130e04cc3d188112942065c634846508d212ec2608c39174e095c6784133825a1f540488c6d19fe1f4c1d0843f303220dc77b984f1c4904962138cb88193018c0578133024a16d44f280c8826758f400640d380c602bc00680d30b7a4a9409989e5102232e2099c81119ad034e03180af01a60a3c497890f0a8604963b08cb881a702bc031800d01a633fc4fa8cb519a6150c0d7890b130e528422f8133303d034e031800d2c7a032666b881319a102fe713813b0ae64aa2057c063002a049464c86250ad2182c3e880d3194616f45f18785015e003464a80c90a8604b462d890b017e24ac37989dd11360644aa18c2a824b018c00a80d3015e00344708c5b01932f8c1d083650fa6328c2de86510faa32542ec8615025a20dc0648e251dee1f9c33895aa81a702bc00a8be300c600340698c990c4a182c3e884cf192a1e442a1812d121602fc49586f313ba23040c88c5b2a8630ac3d5812481a7578c5cb879317c62384401878d18b6325422f860506ca159442040af802a018c65388131941018e146800d015e4a9c069400d80c62fd400a800d00c620645f841a3833260e49c397f880c7018c6638015001a206466140a985e2530a031c015001a0afc054827500c63bfc63597cf2bc652d461d8ba90e9633ca031c62d09062384400806319aa50440d18cf284eb0afc0548015001a185c40c827508ae185c40c82750c5a11343c58cb32f9e200c77e8565186e117c63381570f560e7c372427589062384400862d100e3344677872b04e90afe00a8ca5002a003440c8ca083471cdc0d1428f8c164ef213ac4c1034714145a093bc81530054054800c832f150c48692c0802b4c5c00a4125873e28f200ac7a1002a092a066d57307022f6a062c52119a101ce23d884680c7185c3058cd4802b005403983950f41005606287a100e618bc3d1828f0a161f3c29c81eb01521e4c392881328d61fb46688bf113d627bc5b584f71966181421d84530ad204b42a188050f2236dc4858915122604fc05f8ba5125623ec45f80cd0de6142428394fd265609d422f846f10a206440cb8015104a629c61b839d11fe219448c83ed0286570c031869f098903163d080730c5e1e8c147850b018a1e4cc0788132a6233440d182bf0c0e0492147d81d0189054677f8bdb088e2fd2092c12518b903163d080a98ca2042a039c7a10612335c0a881eb051e1e4ca2a8b71199233ec39287930a162fdc048853908a6104c3fa8bab31b232e417586250c1611244fd89ff0b6a1e440968543017e244448589150a12141c45188a9129624ac45f8073062a0b444ee827519da09cc0548197104a208c34c88df10961ae436780c519ea0d3ca038476861f163c2cc912e86131e84664815106124a94229945286132dc45fb8d010c2e1c74188897e82a30c3c1848c6d17ee0e8421f8cc90faa02443d0815119ae182c0cc89dd126a4e04bfc961317550546184830f18da2fdc1d0843f19921e4c3d086510a2a32e4c0785431756242c48a82f1257622fc4048417083a22dc22f819107de180c3be81510f8e523c2ed43d9a44617a49074311921e150c65c430fac8a0c22157c2af1a010c263d0828f8ca25ffa057c3870d361e8437780d307b22974057949307b210ec14781911c4e15e41e486b30612183c25243098e7614143908aad126224bc49a890f10ee1294187880f06122fcc053951a861f2fc466186bf19ed0c263e7880f17e633a40968d6d2b0e3d6c0f393f3061241ca147d49307b2125c3e7843b0af2527c3b8957907260f24359873b0a0a1c8437c870d0c1e1d0c05389311a823bbc09e813b038a01fc0158311061e0c241478ea312a11c865b6880f16d51c3628287cf0df21d0c49888a30e1a339c9748ba48e1b0b440ce46f9b0d232cc5f28b99114232ba359c86f19411a6e1c3862101a51a5e5f28cb507ea30b2322c13d15524634ad540af994e2fdc6648621292633b43c78cd70c7214142bc8cb919fe183c057461d86fe2e622f9d0c722ea072c92845bb8b7618fc31d8d148b77347c3228d5e892f125c31f863b192d07162dd85f303b607147bb45f3a2da07047d945bba29646dc0e78f8a896358cc25881db038a3de2258c4b1229916de2db85bb03ae071483a45bbae7643122dbd14d2386072c84445758aea43148e181d31f7515d651381d703b63d42258c1cf1f1912962f98cb4892f5e0c64c44759f722bbc8de4435864a1094a0644018792335a1ecc61d035e519a1e4c49719a10e5e4058ba4871b2fa461883f519a50e1e069855500190c2e3d5869a855f11345fb428da6b21bba124c2eb2705003637793590019039e2278b64811b334440a8cd2801b) (ReplayFast.packedGroup 6 0x13b2146c049051a03f400681a70bd21ab4af194b5262e57541cc8821283d0a3600681a70bd2111400681a70bd2106c00681a70bd20b5402486ad2bc6575498b94b5051a507c3338eed2fd25d6420f856f06b5069e3a880490216578caeb40a98c02069c0e881e320e9018e3db85c680b747140ea90c680ab016c55a4049801a0124031824d049e02a42e685e904ea1d2c29887cb0f8e057410c821f0442274c02a877110060dc432bc43308ae0544335805b062102a622280a881f363441c6809d0cae1a5a054c06301f208840544311a19645e40e5925681f3106c07c419785ee52ea07cc06302a21d4c07c82d50cba00340d281330d5a5f3c0cb42d584ea003207cc0630cba003402480630ea63bbc0a8824f03d606940d386ad2bc652d43ff93172f9e388c1c686970c1e0c4416a80f88ea7018c33580488cbb087405445fdaf9e1ab228fccfd17ea0fd461d4063801a0124031845708ba0bdc28f85cd0bd219bc29887cb02a614bc2af8729103d147e03184458836115a151c00d034a147c2694063801a01240319359088a17342f482750cde1f1c15182270ee214bca3b8ab5297a168e327909d0ff66362222c06308374d643564063801a012403185cd0bd209d433785310f9650843e392b10f2a0154151852f044e089455a880306e2016a151c52f06d9018e00682a30d5a5fd440188d300c50a8e30280630153200c356406380c6064422f93930d5a578cbe7825b09ba3e4c40a87150f16516c5d3406382a2003413a829927261ab4af193172f9e200c5e385bd013a0a8c1c6845f05e206648b48e5d08361d4c49188d68093003401e804900c6023c22b83830f8e0864110878480c71e34024807d1092018c006803d04ea07ac0a8810b2bc652d440197cf05764c44110821d04465c4c00480a9034d0c262e4942280931e3c3c687a100920a561138a428093290c01e800d284605443d0819104ea07ac22f82290216578ca5a87ff262e5f3c02497e9061202dcc2882bd0621012608587d70ba21814311856b0b62310c26b85a3120a00bc3ca87bb0bfa1ec414a84450cba14bc02491b08f6314bc7784445995a318c670844516cd1e86006827500121e7e276878f88ae1e369ac810a8f0b1dc42194761862a63443148633071a4a5404e403d974600f466e475b887e06b617881ac88cb11943a5c531134e1f2a3a1c65904cd1cde00483248e1b56ccc4e846e89eb3dfc83d81d322a9131626284f48df314bc18246f3912e22ca35fcf1f159517a62e694228707023ca1140f981f20af2054c0a90d7e0e0c0e38f671e7e17a47d346efa0ce06fc87c46598cba196427a46e583823f5a369cf390b550b3611785af0636217201bc2cd006d046609e813b00f204621a3d0e903be3f620bac17502f20d1a0bad1c302ea4242368c1db03ae3cd20cbc4090206150c0cb90770bce0e3235bd8d10c66027218accdf062a2faa23ac7990f4a30e21d2c4752c160e920e1c1c30d6e3e320e1c1c303b23de235fd06321523fac2f490ae87030e040ea9694874b0e948de468988121a247c946b7839a45322d2c05b0b490cbe3ed832f29dd01268e5804923a50cbeb45832e8d371f6cbe64049a35a467c0248f8e897b12f49fb46999c9a33da17ac5af00a6270a068c0d106c60bd44e646718ede16aa099cfc5026645ea300d23d218a07248b945dda1d2180494045d3a1d64a0c2bf92768b7b2e24c198ba68b33350427b8543abea150c0e781cb1ea1150e7bc81e120e9147e2db84f789ee0e3228ad89d046a26dcad4450982ba054c20344af9e0e3c2484784ae88ff114c23f86c28a0f45440e5908c89ef027431f98d0892f03d424b44cf852e0a5403d802725b901863dc8060894756cc1b8827113b227344f684a31bd913162628f59038241f2262c1d3037e3e0225ec4bd1e9a070483844bd83a606fc7ba44a5877a44644df4395872a441224bc54b27290d9662d8ca3308e30aa151c40905462fc414c8365070111ee31f83c888ef57cc4d4400f8646003c13841bd812a06f4010846e86b30d648e6446fb0a2270c0ac81bc88cb174c2e88084884f1d6c4f443ed82ba08c40ae84852fad0f66a3e895725c10f5eb698e7c874b2a9c8444395a0c6074c7b34383a1e6403c2f49162870341d40e1908886cb07541db969484cb099407c4361883e12621acd0cf03a63f0a1a7c6a90e990c561fa8c328623410c1ec9130861348f48de81d7217d0bbe36986d085a310242db8697071a04b4307907f03320afe63483f518450ab62898ee4813b02746514299a2e242fc0df91bc851f3fac0df900e851b08bc711836c84eb04f409d95652629092615685dc80fb01f4c2441a7a47a45c40e590be8347499c2ca9132832f45f486981c71f8d04ce0e390d0824b147c17740c980f62b8a054d0af1f5a071c8b44067831e176a031c069097900560e390e2801b018c0068067198a00542bc8074802b00340318067198a1e4c6618015192e049465d8be70faa02a441380592bc61f0c5cd86b901922d8c1c9844906fe228473b8cbf0e4a0684a3595ab034e114a064d5312a4a317c21d83a1034502a6031836080cf0054054806726b2018c661880f199102be3cd889c8153018c40d8cc280c7018c057862d001a0324054812517d214141478931125e241c46281330f26578c5c1873f17e2))) (q (ReplayFast.packedGroup 6 0x26c36982f508de3bb4180845d0652003a02ac0d10cde188402a80d10cde00340d3806501fa08a404d822505ea06ecbcc969d0e1a10c4064845c81fb0154068866f001a01240d3827500ca0db46e0825d08ae117400e82f70192054c115968308721dc49ef40c9809a19c42d785ab27be15b4252851d240e0c7202ac0d10cde1884068866f001a01240d3827500ca03f4119815d02b2054c11380c92d06255c23b880327be50cc1b8876b0ede1dc42d48055035614b425182f70856168c55a405588ae0152119c66f0ce216bc0dd97990b5608d4b4e93df0ada1714296851d28525d1a07ec0d10cde0034024827500ca0db4119866508ae117416f84230a5a0cd2068c00d0092069c13a8065037a013411b87930f860b9c28485af0b56322c3be87790ad615b4a2a80d10452026c07e82f5136e11bc064830104ca0c1476794930db20bec3614265a40e1f543f4836326060dccbee40d1801a01240d3806504ea06f411b87930f860b9c28485af0b5615b490387ff0ad651543bc87d5009a02f41338325046219643f4826508a603442134265ac8a11fa11bc7370452089440186d3060a503c9e8940c837b00340d38049037a08dc3ea87930f860b9c28485af0b5608d43bc856b0ada515421282a90e4e1714ba34237834e08dc14a81bc846f06f4006827500ca1b4c11a8db51dd906f6006827500ca012433282e70f861e4c39b41a7832e0034024840902ba19c4be7949f0d59065e02482890811049686c81d323ad019609280650092003404a80fd0192102429797f5037a4d64085814f0f265494352869c81fb057400e97ef01f9019603281258a5e19ba032c049001a0b5403284090a5e51ac3cf406582ba0fb4466822f0b5e16ac032804d20621dd439480d081fb614417a40f988a60db2054c7b30d7d01f6968823680b7099415b4049801a012403e805b003a1a8c03e8555015103be0778bf081530034024807d0152016a077ccf719f633446338839196502a614e8727003a05743ea949f28961dc4c1393d30ce261d441593a10b961214054841f09ae0aac4ef40a982ba19b42af83a3045d016e02d855500f9016e024981d00fa0124006805b01520864336841a81530034024807d00b6093409e824f073202a49ac866b0cda16640cb949f0ee219c4110843881530034024807d00b6093409e8399015203f43ff88030df608842e480ef001902a602d800d009201f41cc80a92bc652d43ff88030df6088407c85cb0cd2069ca49884308a60cac19386d5304e61d44d692a281f3016c00680a9100608843ff86fb01df012403e86711cf502a6006804900fa016c126813d073219acc6883651f2609bc31f96070d2e17ca02dc00d009201f41cc805b2bc652d43ff880326b209d437d845f015203bc113841f01f219bc3f585cb09ae61d207cc00d00b6200c024807d0732578ca5a935904ea117c05480ef044e199cc1640ef8b3e0afc1c640a9801a016c9ac8803296a01f40548227083e614404a975905ea15bc81e40a9801a016c024807d04ea4d641cc80a905a23e4a054c0490c4201f202dc00d009201f41cc828d1c4e02a414c800d00fa02a42e5828d00920e643ea95bf0e4e0a7402d841f2eb20564077848f01f21fc43f59875024a1d1426b40f980fa199c054405bab7e1c9c713845126e21fc422f860531a211d435980f908f6016c91f42998cce15d427b940e851b0034024807d073202a4ab28667054502a6024807d0c4219ba03ec049001a02a403e8289af9e028a03ec00d009202a403e8083a62e028a03ec07d001a020c10c8309010601f410e88030145069e3f887ed2b9a19c2041c049001a02a403e800d0106028ca5a880326b2089c14c958f06c216ba041d36900fa003402483811c4e1fb43f88671044e200c144852f074a1adc327407d809200340d38049001a0bbc03e8793051901f6006808300fa028ca5a880304425efca0f42ef80920684024808300fa212400683810fda1dbcbdf85910b55020e024800d0106069e98b8444810701240068083258a069c192859f06da099c3f4831108c9069e04192c5001a0c540d3808f05de114c9ac84f285df069c024903f001a0c5404782998002096a0d3c083001a0c54962815300924b441779635099e02a41c087ed0ee25314a5d8437019a1a240d3829887031bec3ff80a285df4b44393831112ea0bbc05194b50a250c5604192c5009200341c0831508a64d6405484f38a5e0a8a18ac38101064b14024800d0e4e0c4427987e70b6e0c1418a44f3a79601221c0c083258a0124a2a87930df20c541c0829881070124006808304ea167c1b68267070611963b08bc7034d020e04184458152028a20dc671293d0aa6212845281df08d40778ec7254e527c179832727a661d433884f3081a0aa426b43998b9a542a15fcf93013a1a5c2de875b057d0c463c986cd051b023c3e3424ba58a5594ac741a7871a0c54313809c81531e4c3e3808f28a9028e125828880930034024828d009e054c0d380a3015103f633585988153106c0d3800d051a054c0278049073203f405485cd2bd21192054c00d051a0e6411088030432054422b81a7258a0574b1a866b01520c44c68838d274e1fec30892688733069c006828d02a6013c0248399014717340514399851a4b1422b86ad1006089c1adc36d0a5e) (q (ReplayFast.packedGroup 6 0x21cb5580b70e161bf419980070956418427e87f3002e57c403392a103ee012a00bc2350f82063c04384fd002e3af400e86fd0fe6003c38187090ef219ec33e86510b9a1554c2e85fb0ffe13ac09880fb012205cc0ba4087846a007437e87030eda1fb43338086816f1c2c37e8333000e12ac33c8ef91da23cc4752952f0619012e33c8beb19c233649f28b66803b007405b800709561db48308893115e1f1200ec2350096003c00e404b8eda056412082350e061ffc05b86fd1c2a0564b9893770ca219ec33e808f30ba003c3e08179000e00e47448ee91e3a3b447968e69009613840f9867682e7001c01c817282eb383c7188e2f0eaa16ea0b9c05d02e64f020acc2350ca202dc33d867d011e6174007800700721c0c38487790dfa38542fd87ff02b21f040bc8e891dd23c74768817500ba012c2708b8a82f319ec2e184bf0aaa1a1c9fd868c82b31c243bc85fb000e15543438f2d1e6638bc2c08aa4816f08d405b808f8b9a023a05bc0b7046a2aa40c4876d0cce450c2ed40b78eda056400987030ffe02443b681590f8a08d4333800f0cf219fc05b98a915060a7475040b782b208d4333808f016e1db43e286b90cf619f411a985d0cce003c3d68007007219e44d18a83150a2a1c53f8a5b0e6a5a14406805d02f22a3414e852f14a662fc13f95151d3e24fc2708987050628bc98f417982e605e470b401d803a2a220acc1590469057e4d280d482bb0c8454441598cce023c27e8066803b007419041139e621984795410982123a1c32f8e888213198c1ea40b7846e3a541648e9680472a244058a8c801f08d42e48235001e008c1198023001e08d42979731016d03ee00384ab0cf219ec7448e7d1d0a5a9c3f08da0816f16243574023846a003c0c484fd0046026604785da801f008c38487790dfa003c0ae852f0fe6044c77c8e8903aa38aa009c8930f89003e04c80ab046a008c27e808f0132019c00980fb001e51440068109016e057a084c2350046023c04c8f9f112a115a04cc2350046023c27e87030a5e370435880990ffe024408480750c5e18a465d876d1f3e1822084c091053a1c0c384867b0cfe19f45928a250d963e7c2cd8452813314bc3588dc10cf619f411a8023011e617438187090ef619fc3ff809101320424592855330760134112822902b228a45328e8081331c0c3ff8091046a008c04787090eda026403a86090c5e18cc026827b1405026638187ff012219ec33e82350046023cc2e8709144a154c026809908ad08ceb98823284832aa43e242379d2a3afa011c0230482001c255906081331c2433f867d0366166a011c2350cda090411a80230ef61db43bc97312f524b142e686510e0612b42bc87ff04ba0e1c06d8d888047090411a809904ca56fc14e867b0b9a025438487790bf617542eb85b30ca2001c381870b0cf21db43ff8091070e03ec86d855513be3f6c06b80230f8a0cb44dc82df07b236d411b868319c908de75387fb1d35008e0dc95bf053a008c38187090e161bf433d86b90f8208dc1ba832f227e234c1a188f084cb1704269825d8e121de42fd85cd0ca21c0c37e87ff1c2a02441c387770aaa1a32120c667046908de381842f30ce6084a1742358cf219ec3b687c32d721f1a119d6d307ae370c0e68e5084630034128422b823628e2113d68d19bd04e6010806b027107461da8e8b1ca6074473f406d80de01b436d41c3832a064c63041bd83823ea200acfd7002a4642007d377001d06ee0088b08835b3abc58441ab8fb656aa0d3c1c32685065e5728b0b07ea2bb20aed6c31b8639f40ef8e0682b3216c1f440139baa004a0a9c52d0a3a1a6a081c2770da223a207ec199160103be147901e81a31b948f240c982063d4c0e79076809315fc2a8401d80020162007c0b70b8100360068049001e062c00e80c901a217349ab824f00ca0574b4140c9801a007413a8049001e062c06480d10b9a093c032815d0442086410f947d2d0611dc40193df06e21dc4219815108ae1692068c04927d2003a064c00d0092007413a800f031603dcaf685cd00ca05741108219043e51f4b41847710064f7c1b887710cad01962d786710b56014c64587c8803b0124007800d0812057400e80c900ca034427c4065801a003c024840902ba019406487ef01a3172433840c9801e012433593cc80ab203c5f9400f801a003c02a80c901a217340478ff681a3032400780d100aa0124515818f001a09042048411003a5f3cab282df17423bb476784f908a61d543f286ff2fa203ba068c0550192524c024800f1456063c00680d10b9a172c20496b708220074be789a905be512ca4f8555254e14ac3b8843b26aa117c24280fd194e2eac66b8cb9035a31b207ec0ef07921acc442880f0c1e18fc9008ce88193003c333800f00aa012400680c90092520c00740d1a906032604787bf28a901560068065001e17342e8804900aa4c5cbe78b2880ab003400780650b9a042a007c00f0cde1884006804900aa0b8c28485af00a6003c08084f1010a19bc33880650f8616ac2b695410a5a14742e282fe80cb01242fe8408801f0034024805505c614242d78671037a03cc00787d5032e1f0c2d582e50ef215ac2b686cd240e0194114851480cb08c495782cd2ae1003e0de800d0092015417185090b5e014c03282750b561cdc3ba877d0ad6) (ReplayFast.packedGroup 6 0x52d499f84d7312e44fc13b81310812065c71383a484ef52d4a0f938b0b524b1403f876f0dba4a5c1564131a6b604a4524844d17e5039e00394b50fae039c0dc84570aba14bc0c3836c81cf090c003946328b21ffc3838803296a1f5cc4b89970abe1574297851b030e039cc298265097a099c13b8131160e2bb414f8ae084ef333c16a8c30826319045cb8c9f053e30aa073c4db023a039c0988277098a099c57f85930b1e1bbc2a741878c8a04f43ca807f0db2061a13bd13f1c4e446c327909d072a0d6475785931659039e073823e823b25c4b1c8165023a1f2c52f967a81cf44fc7008e272236193c52480e70c7a09da121d317000d04a60c481290f660cd2003c0070486186c66a435d827a099a19ad47f1c410a26b868288825306243db8b3681db04a40768e8e84831ddc12042cdaade08fa160c6490c96325a141d45906de0d9a121c0070485099608d938f290e4c42121c61b0b06335a092ccc90c8e329a089cab50506193a003c0070045042633a82f125c9001e30281090aaa14bc003800d0bca06e40898d010466099c9628aa928461ab2089c5e51a02346412140078aba157c2aa8109001a14bc2f28113024a340411986ad0a5e26e413a87cb0f8e001c13341259a0208cc13a81248467190c0a9c63f16390496133864f051e109461d84710249044e35685e50c0a08cc1328d190a5e26e43e387cb02260a3c2b382b71262241c65285050e76150405d800702a608fa003c3a70a5e14b4a218e272442193c22e8425000e10ac1f3835d066908ce68085e5046509962f28b5304ca36046ad8d351b660654166803f0a0a1cc44988bcf120e0dec29f84c11b5d054e32182c0800f001c0a941ab800e06aa1eac0072e850f2600384c6876b001c22c43a3800e6052063c007018d0e660038b44870f001cba24383800e3b7a1c0c00714c10d9e003836686ef001c5ec431b800e0c6a18fc007063d0c0e003830284fb001c13e4375800e1fd21b9c007142d0d960038e1886c7001c9a74361800e56aa050c00701410d0e0039612865f001ca99432d800e151a194c0072b890c7600383da862b001cb0b4311800e5852186c0072a410c2600385248603001cae842ff800e4a6217dc00726010bd6003870e855f001c3bf4233846633e2084c2af001a202c084828f05df2fc422684a6855f155400682af051e32e467d8715124e329a173c1952fe50b969889390825304a472942e389822a1a16fca550e3a29aa16ac29f17390b464b7952b2a8611f41d3874128862624ae182d085a7328c40a8ca085a3630c3e542cdafe653f468542bf82b60bd215bc19514c5090e1478243056e1cbc67c42b9800e1f6cc0142b7856e2bdc3648b2e856f06544928d3918fe30341d0843f01bd0aa61bb92ce8157260c05542a39ae62a2214ecfc916950a66a24909c852b3f24584428f961e0a36584880b161905c60b898d0851300a4017851912f90a0e1088394844f089c13242819b1618f46be40678ece019a0e1c1c301fb03f4578427b923e16720afc15f15f909de5b1844f198d09be26287b70b3d09966c0863d1b1d0976597863b167909066878649162908de0ca8cd6846b06546ae42338e5e202c5868c3b19aa331c2388195124908b625996a2845308a455b863d158108a63218649155d043e9af8a5681e74bac00380f3021d089e321982483ef4b1409e813b1c4e01e401285732b36035c11f4189831240940fe81f92005062682991e682f30f0453640a9815213120baccb5025a2fca0b9c42903e607e487941719a922d2c4078b4e812f07b404b85491cea43d2075c0eb2125059e0ff854882bf2c2c2dc8afe8033006430141598c9619245494125824a3f320a5c7710f8d04c6586844d15c9008e0118a8e822f32e4089ccb70213202c65940fb8bd20e0a05bc399062102ae30c86c4812f07cc0b340138ba2004a048c66d2c49021e37686ea80db05c453340678f4e247202ec76f0f91012e2b989e68073191c6c340138ce2322a007c60b1a21001e00980070072045a003c013000e3cc401c80ab001e19e433d814a800f00e40258007308a506a025c039000e0a040254039800e1c0c37e876d0cda39ec3ff81590121001e003806700d9001e0098067022e004c744805d010e019c00785d9298a535c2c5800709fa0212003c0070026025c79884e9007219ec33f81690312063c0c18e2b1dd2391c08282d30b5a0f1c1e782b91d71025e00798c0810f004c033800f0cf619e40438109044d021e043801300ce003c1968e91022608b2033c0130156021c04b80fb0cf619f42aa84990e061ffc048800f000e1de4098858100ce062405b888680cf003c33c867b00ce38c207dc7030ffe03ec048404b801e19ec33c86d50026001c7938f311c5615fc0254159801e19ec33c86d5000e03ec098857b00ce3caa098c00f128503ee007867b0cf21b5400980671e61025e009866e80db003c036805300a2013c3bc86790cf659442f080971442286450d8a1d0d7a5ba474240b7a58a16c2043c00f1db5004e38180130ffe003c05140138e061ffc310801280cf3524419404b801e2b5200ec21f04a1005e2238c6880271ab4007c00f0b9208d2007c0170eda004c00b8235001e1db40c7815e802f007400b8235001e1db43e2968b2aca468200bc235031e04f400e82350f82))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc423f84a082ab0fa41f3815505560212028c2f304ae574c6d1986d2a8a0142251ca4f082606e4251956904ae574cabb827530da3532251c413092611fc8c14399951e003421f857904aa338c1308b0f194e08ec1cc956d25ea2eaa1ccc41307b206e4527915a85370e6414d855506410a6e006855519c615543ea834304aa1c9c19080a3090a052470a8493053608ec636861f037234721ccc555090a15541cc848f064112866b3936f0a0d123e3c9881328be318c5f58cad10aa332a1ccc55513a109be006826e846b08d41cc4485ac8a028a038c7712eae01c223fc29b27aa2c3a23dc00d0ac5110e14484d685ff1c1c38080f505fd0e8e39283a30d55007e00f844286df007c1b741f3803e07ca144c01f0511001e00f800683db007c0f64019803e006223bc01f13210e0600f838088b3007c2ac4303803e0c0a02ec01f00b9115600f84548853007c28b40d5803e03521b9c01f10d5094e00f837283e3007c50a41d3803e284a0c4c01f140d04e600f89fc8097007c0254085803e277a037c01f0b3501ae00f89da80d3007c4ea4057803e26d2029c01f1365014600f89b08063007c018404f803e0212026c3050561007e00f800d1349007e4d7801f00a207ac0358069009a013c129823f0272015c29781d280a301bc2aa806f00a6013c02885af0852062432486311459062650c8637144501be034806f003e1582010cf6f04023d0a00fc06903d601ac027804d003e008423b861b03e1015e4d2813900a6013c02885af009a02940c4822d03ae15f402b41f180a207ac035806904a219ba02bca0d23c21654888405188f6015c2aa805080af01ac03798090bb5014622c89a508f604e4035805300a20134027806f289e186ca25877d0bbe015c23f86b50f821b3c1f584a10cda029411681d72222476c2c081f080af07ac02b447f83d611ec22c861b289601bc03585df0af239144d280531476287c5088b19141228d451b84c10c3249ea22cc47b00a60134b9c95113012016451a87ff0e92116223dc1eb00d601a4010801f009a013c23bc1b704a208fa22cc059143e270422c8a0880af015c50586471445074e4d28021003e07ac0da804d009e12a4116864f03a61094b2c446f83f2408203ac07516051196228843688b30304029804d14650c561f08315290d113e3d48ace888b15ac3ec8a5e8887048446381b48863192c3208d8e885f2ce459d86c71669005e545801719f910aea5a8cee885301340299780884f1e44bcf441ba87217fa1fdc15107f62a32208c73d31590fee0a883fb088229ca06ec53901ba22f21fdc15114b50e0e96283830b550fe65418a8f10222a2a1fbc09b1491021e3c885670f4a0e7c04342a98f26200c1bb8bc7085a0aa2166c3bb059907be0ca8cca83b308fc96281ee83ab456c8be81d503b242047c292c5062208fa1fac6fb0d990fb608d94c6813302642f143db8f8e4a3c298430f861e449a1ecca4707f10f5e0068a5a86ab117c1aa431d863a17341b7431d8b9a0c721d9ca8d0882296a1d2ce5b08e2118c6364399949e32121cbc315107d0e560cd86410a0a21f21c3c5cd00b10dbe003866e86b3505c1c3431d809e504a154c77d0ee21f5c3ff880325f21bec18e80b6810f021c15443558322181a19fc2ed074210f468943378f2e527a169c16f07660fea140c2d305022d32166c1eb059a134a0eec1e503ba5a5a17ccba9072e2f2c4058baa83e70be41aa401b867e006a0f7c1ef21263f8c104906e83df07cc7f781ef210107ce0fe81f31fc10cd62aa8c42861f16542c9924a85cb19043218d3285ab293c53c823519090b066c4816782ce335c3248cba85030b0414042d385822cb4324863b16710b0632186491abd0ab63ee802283db199c00341678c8618f4664409783da059c04b429daa6e0e62092c2c1024909061fb824107ee1ddc31d864316250a5614a8b110c722c8214cc54518c104269a4875502110a5631e86411a05067e1cf874f033d0a160cd8789074211043f1804112f21bdcbf842778d76067a0d1d7cf14fa068c5394273951e09be5448243901e2a2a0d1c17915150666529843b2045061e321985883030e840968d50800f188400341319612039e4078b0a816312ac13997b8815306540cc8af2800f02c4302800701524d64af180e710050476278828481630034054c0b10152001c302880328c6039e22f8a8d15121c548fc40b181520a8c00380a901ce52d452081311006625c3eb9317023a1574058938b030214c2058c4d705ca00b40584131a6be08fc98b945881cf039c30d81b881cf02a415180a91482001c3ff8803084a14bc05480e71de21bec9af80d914ae625ca5a81310a4e186ca2197912cf61f2ca448a4920263952098d38f1caa404454440a98c3602a2094c443061e068a073c1010a3502a6121800701ce04c4094852f200e52d414e823f19fa4b140548c4504dd04a6a5a852f267e06e41239897053a33f40c3808109ae04a4293852d26b6200c89f8276830f4e3c123818919fa1ecc09484ff1c4104c600387ff0e0e1beca31880301ce090ca5a87d70abe1574297851b030e04c489f8267194a33543208b0c82630cdc14c40e78486001c0738131037214bc80382948263039c121800726be5164293855d0a5a14bc0988295852a08fc9628267011a190416941319006) (ReplayFast.packedGroup 6 0x1ab45478007000a2fda020d07f23325cfc09e40058d020c5c67d98d119fe0014363885316e1001e5fb8cb90d02001c02080430156634436a953f068a389c21d8a8f0a261ef40f340ab800e01045fb8cb90af202ac1a2843b03cf2a3c671800d025a003c58740ab800e01042bc80430e4a090c2f28bf71972159c3408b330fa2329c28280ab001a183c1ec8c3d19ea58fc2f640ab8ace1f445418a7115a658fcbda4043800e1c94020824305fa1f543a2845505ea144428680ab31a2010c65340ab8e8a0bf423c82b33166528a021c04105fa001c39287d50e8a0bd45fb8cb90af202ac0218cfa815715e467140438e62140cbda862712624f74483853f097652ac35c9515090a2dc2020c04318d9001e5fb80431972001c6478c930e2602ac53c8985001a04b40208af9001e1414644855518e902ae2f28a79001a0b52003cbf719721a0459982b91a021c640558007004600340ca8b0e800f18342b38285153a00340969497089a1d7c58f800f12fe260c02084ab1a56243c43a85030b0a07a40f382fb0b66029c11c800722290a162828829008102ae680871905722fdc65c80ab03220a141668b72850b0644306871904fe112c38e829b008226044bf86b90a0a4f7445d8d3115a234bcae982f2815732e4680860d0e320ae45fb8681166654fc16f87e312fe22ec142827f01560bce620839f07862a72055cbf719720ae468082850d022ccc38c860d05be1f8c4bf953f0ace19cc3e8892705e602ac67b87f718ad02aea9f80ab16a2003456c42f3961e0a6c35c95790ee20e74a0183be850b1c6416f8b73124e0a1216fc44b16e10b363069715105a260c16642b98fb62fdc65c85670d022ccc33987d106860ae416f8db3170231641cf82f31b5e2b449d795fe85e71f6c1a18b810ace19cc3e882f3125e0c2c35c9515127e59046c08555085236745a994ff15b50c2e1cf87db06862e042b387d12a3236043d5876915b50bce49d830b2a2a5ecc6c042df8fa21a0465c8b330ace2fdc15c82df0c1a1c744bf898127ba0bcc14d86b9187a0c2cc2542f395a2552462b42df8fb60d0c5be855510322dea166d49705bd0a1656f800d14a902ae2b386730fa21b1c055889b127e2054a8a8b8081572d6c62c860d0535010e0218a8f001a2c3a021ccb903360cbc0218a6b14aa2b5c1d0871b087a0bb419f8285083a2b1446b857927ba213456c4043865e066c65c85670d022ccc3078b590156010c1d0812d070a0b340078b7b1172242c2bc88b116fe1612021c32f183a02ac5ac841308a61c9465c92a70d9a305c021800e81570cbc5ac8cb90c1e104c2f281eb0372066c055845b064245f432082f30aaa2ffa179c60f070a2df41798b80865f104c2f281eb0372066c65c8a8f0c1e0cbc21080ab08ae0c848bd8bf7025a05b483b432f97ee04b421f800f19f6338c2bc800a850b179456d978f05090b3649592bb2eb60b32055c413084253fc007882d1b5a02ac9a34321982e366c6ce82f38e260a12172c5670c1e36c2166c5670c1e5e8a14dd47b0e3908d611a8cb284df5bdc7754235846a114413792d1195d09be11a84510e4e1fc4340823508a20bdc53e800d29d214bca23423594fa08d46578797053609bca4f8cac8537524c38f8797001a0b34655882726be15e41c9829b195a2bf40ca823b2296510c29395a0859b32e444282cd0af232b2166c81319710a6e30e8b60846b08d46558cb916c21c4c33987d126b22bf49af8b990e660bac98b8c950a0a2554573426f903632d211ac8130469090e2858374846b32b42bc8884810f190c04341c9868e49a20b6d5651dde001a0b2c6290c862c0a0aac47b1649040e86a8c6681fb059420a40e38cd607b205cc1950c2217ba02ac1b300dd014621a81030426503a01bc005001615e461e88131865002e00298d1000a002c39786e90146527c5f992a708ea30e4634800d0ede10ec1cf8b0b2d02236c359945d0a89002e52e80a2800b0554953981d08a201540aa86210af2014414d8005039200340dc827509a6203c11a8cd2800b6074228805502aa18842bc829b078e1574121826f04820724269838f07760b3496280b5065602e429580052f7203f48ad9197230e405c87e916122de038c0b6800b22ce526c8cd842f0c1e00da137c1550af209bc028424382aa6074228857900a209bc0dc4055b03a0554310857900a20a6c0e4880f00aa1acc669863f1dde581c65a423585ca2c6a0e4c1550af2090c028415580a21214190848f014502be0e491d080a32a3c006981d053601440aa8a8f037208d405783d904aa631c8ad40af853601440aa8a8f0af21884179823503723bbc0578c8517c231ec307812d20fd02be67f8bf71972335c0578cf485e70a6c0288155151e08d40dc86210af24a9ca4986d505e60c26ab2866e85e70c9405a80b9283a1d542078e6722b90aae1dd84d3024e07620aac7270faa114417b83452e821d3419794e92a621e5ca2383090fe1014614d8a8f00a20034c0e815507b2121412a8f17037208d48ad415580a2055212bc1e31491055652e8c6c80a32fdc14d8a8f0732014497a800d087e028c0aa84130926512c31080bf197204b470e8cff175633243ce877280a30a6c0284155882611fa028ca8f0732028ca4f87710c42524c00684130372128c1208275119a014424981552d6e)) (q (ReplayFast.packedGroup 6 0x30c30582b1046a06e43ea81d715fa0c24192831103b101c6006946b1956030c30582b1046a02a40dc87250fe21f5403881db15fa03244b685551eee4b14079823e819300341888327283a4b144474071801a51ac6558235015206e439287eb0fe2452c1938325258a2aa409e813b229a550401580710d2d030e0068235195606e406480c3001a02a4001901515fa07f415540c9801a08d40dc8cab015251ac12a970122e632d43db866d2321030e0dc8cab01524562044c7b7196901d607f809100b900760c5801c80db04fc1874063886a3bb2030c00304d501560e18a7680a7014c02a4047844a519200cc77d003100fe3d3868e806b1f343714029863e0ed200ec18d30c1005606481328007000c00a800d06221f6c3ec81c2802b000c735800d0621000e00680150716005400192c52aca036c8cb91592322196c3378b0280070054554804700c2000c00a92c501b6007496284970b5d007618280748007011c258800d0aaa011c00e835f038a0b3c0748015258a00fc0b7810d01ea516406b833d06d200a401a83cf01120344001806307ca12642c5869f028e2264153400380da21ec001977c8113005407a80d7004a5bf2031d1df03823f4a030d5650029017e2a6836705fe0cb2023c01d002a03c40c2822304a1007600a801d1f9607048ea80f1030a08c201ac1bd235d007600e8015006a2aa42584035803a0054962803f021a00d425783ef079a05bc25a8867119e011c02f83ff058a0b3c0e28ee3037a37c202fc01d00be0052023c01d002a4b1401f810d006a12d443388cf02de0f3402382cb07fe017e3db956501a1011e8d181c11f4500fe7b681c1221d00d696281a88067023c3e3401d801a0072013c5cd00c900761c58015801a350419280f104a2063400a82550ca24bc42a18169003a0114019810d004e0f1c1028593028a21a4494806309c6139c5228fcf07ca0cd41ed8671293e52d40b84033a0d2071c7b64027803a0c94078802704da088cb57825125e209540c685430ca200543db8035038e3db40198fd310f624846904033864a03c4013826d2d5e007401a81c71eda375c89c822325e2150c128818d002a1edc0b4814d0066593416783ff1192217c0b585931a8100d619280f1004e09b4111825102d25abc00e9069021a00d40a1820521d100d600e8f5b039a04cc19280f1004e09b4b5790691c5a088c978854304a2063400a87b704aa19440b4814d10ce21a446789291a422914019964d059e0ffa019d57106360d7a013c01d064a03c4013823108be0c940bf818b031a41a42a1801504061edc0068aed007e2c2a013c01d064a041c0e3802702fe062c0c68f6d0a86005410187b705a604b40068afc804f0c940788230803b0c940788231064a00740068254803b05a4192817f21f641fc7c1801d020a011c0a388691252063400a818b0a86077c0998033006a009a023c325031a00540bf82a921f500d603f82cf059645b401a915e8067194402f8062804f05a4192817f21f641fc7c1801d020a051c432824d0ca2011c0c680150316150c03f81df026600cc2d680612de2138c8cc8fcf148a4a14a1b854b10ae310c24f84f928b2009c0128745060500d619195a8803b049c0538325038e0f1c14d803501e20224136801d002a030c87d8105079a0f4c2a19165031657b44d4865109be636c6a087ad04b1030e09380a7006a0c94022c0f1043e62e200ec32501e20634022801d21f50116044826d008a0f342a14089864a088c15a4045864a03c400692f0806b049c0538325006a172400a4035838e049c0538325006a0ae404490fb008a071c09380a7064a00d415c808921f6062c1e3895722be09ac070829b12b22194b838477233102261108288808b071c1544035801a071c05381270a860c9415c82cd2d5e43ec1e7916504d60224070829b078e0534128818d002a00d442580c3067a0aeca5a8494806b071c1e7916501c2011414d83c7014e049c01a886302f6256442c82b2859b029c09382cc85670acc8cc42b98572029c0938325031608c405382cd81fe0c9215cc0a7024e09b419280ff024e029c19281c70a860f3487d817f04610a6e14d81eb024e029c0e382b5864a03c41e3814d04a24bc40bf854321f60f3c1e6916504da0da415a429b824e029c0e3826b03d60ae414d90fa8573049c053813506490ace522858b25e50aa62c991968537083c8cb428992b601ec9784265801a3c52027c4ff0aae013a10cc21907d9092e92c912b041e41020f7ccbd0c92338a09bcce308e611ac2388b9f18c654fc619403f82960fa2009c2b1007e4c5c009403f807e0a6c1544013807e0a6c5e3856b05660cf43eb87ff100652d43838137051202cc0098265045609541ea8a830f2a092c6da94470d860e4c84e40138b62004c26b4137807e52d4401829b05660cf45e394750ad62c0c23e842d04aa09941bb84450b561eec09b8e20807f0a6c5818a8303de4c5c14d8b03056632b4665803f19350acea318b9e8537003454142858c96191c55b406788da050432384c100cd090e450810e83d3119c2828641033625cc3b187590eba1d9492241e78e8e0d8a055c2e314f5010ea748292800f32e45fb800719f6010c3898a8f1a0200342268b0f124e155465340438216001e003804308760682021c0070af22fdc0f38cb8800f) (q (ReplayFast.packedGroup 6 0x1ab4a5a8cc700723f2467e8ca519e63adc32397bd23ea09ec4a640398d5a5f3c3568147262e33f46798ca5198e5ef44a6891f030230ec35691f509ba00e44708010831706546b9403b8e9253ec01d408d811a33520c4c5d3031249cc2c090e6831315f42bd90dc830b0864b81836e830333f46528cd50796331a0bdc00d1e1901b603691272252163c8924177840a08248024171847e05c20b6d56502da3bbc3374171845e2902050c0a1189e0bd2038c2ed074219cc3e78071107505be77781f682d71ebc45b4169847661da0afc1930301053e02c836e829300345854131801a0042073c2971ad902fe0068af515d22d2441c8b228163335c671801117ee10ec65c800f825a003a003c00719d9027e22f880280eb062c082401195fa01d45818011013e2c3c058861f148202fc30a8ae5025a5fd4874862f15fd02c6147809f80ea027c7248b08813f2bf403a8011262e2bec58186a50c3e58f457f815f0bb2290431686152501004603a814901ce01d45818011161a2064584401195fa2c0403a8b032f6a24bc45d890f12621414008809f026205243e887932c8a4d7c0d08a4115ba2b8421d803315ca4ba41f78791025a0b9458280b1078905260a48b08826301d40dd8b02813f2bf403a8b03002206ec5848149013e2bec28587471c921f6c39281a11006108c17a409f96062bfc2da8b0110260b64c4a8b0e80232c2403a814900ea392403a8b03013e0042073d31715f5027e57e8075013e1a945208b0115e21e4c42a8ae4813f39245818aff0b6a01645208615013e2c0402a81b90c4a464a04fc7d71606143c30f92810c5a1aac2fd8afb02461d1c1d1407582622c3c0738afd161a1f34a5a8b0700ea2bb44b78803312e2b8422f8af116121c5457283a12a1a027c46a860d084e2c04a258afe80eb0f1c97c94b5160e2c343c487cd26be2b845848fc910060e1c22f836f0aba01d4a278ae51602159c0cf40e796120cdc57e857901ce2c3c953843b15ca4dcc58085670fa22c143398b0b0f06518c40194b5033a117c58382770f362bb41ab989715e1039e2bc80e682630a342bc8130828f52d472541458cd609520a1d57b07d104fe1098211200904ee80a820f21f504ce6088aeb0c824c5c5fd41278f8e1f2c3ca8119a96a4e5a02dc05b2445041e0e490d303c23f1a082c00d07e103de3258cd681e7023c3df829c816b03cc650406fa4e2083c823405b9f5a0784857404383720d2404d90c28053016c17b84370ee254940148105001a120c011402985ee016c21b83af0efa1dc40c4960d01da03dc978814d04a258040c680290f8e1ca405a83810a660ccc0189667008612dc3548f0e80530bdc02d843701da03dc128818d029a4bc43b8960d2ac200a414986530f8e1ffc356402985ee016c21b877101da1f6c07b8251031a1df41d79601029a0954978960d0e460ccc01487c7016a15542958031252e599c25b87450e820d3a02dc0ed020a0874b00805b01ee5abc3ed82f704aa09440c683010e82079ca0f97bb14ba05dc277814d085a5ccc2098107289e186c037805d0ae20a2c36e84b9023233dc5a192548233364c8fa90c106a2174c3f0851e820f03dc128818d09de1f6c04a81b70086048c1948a5f0d2a1a441518107013a043429790c0821b0a54655409d832e0274320838c820f49542978cf719fa2fcc8fa96070119016e17b80ed020a087412a80f704a2063452e8177029a5abc216810707d60d14b99931900b61cb435641078fb60bdc07680f706025ccc62a80ed020a087412a8a5d092a03dc128818d2c0210b43ed827d25de1ab402e8a5f003904160769563297a02543be83af01ea00349ac9371004503d60db944f04a901be287806f289d010e0a6804281e732944058ca681db0bdc88d40e996860a02037d2b700de17dca9c40e1958e5a6467b40d7814a077452440d1ad46387c7ef81f9045903261ec8266815f07ac07681d503b206fc05740c7844e09745a940c5a642053a061c02500560afa054ca6f15322acc564949d0d16050456682632279024640c8a888103183c37a40058112524c52e800501220c945549565027a04ec25880810dae5cfc01684b9038a127474e91ed23ba15ec8f44091800a297408c87d5001a0c4439287eb0ede61ac3b880892926024421c845f01521c142af85550a56031ca0e80d10d3203142b3860f0192030cb9f86d506e61d042db98d90f5e5f7c35940d1aa7e1d1420486d50b6e127406140c7818e0e4a064c00d093a16dc20483e12a7e08fc0d640c3881e399c8fd91dc815329743ea83b481231f5438383b4800b2974adf87250fe2109471387eb001a524c0029865100e4cfc3829708800b524c006809119fe33b45fb98d1305e00145d0837b0da9024603187fb281d0226c0e87250fe208d400d845280e324ec45d95150f6a213a00dc01b001a51acb809601029a32ac11a80a90372524c03898690dbe45da038d46b196a006c0068cab046a02a40dc94930f6a1edcb00814d0dbe02448ca401b801a08d465580a903721c943f8946b292601c4061801b155255948a6808922ad006e183800d046a32ac05481b90faa0c94188832b228e0b24805906f06fa003457e8be5195e0ee413c914d08120f1c00d849b07be45241a082a10de60a9200dc3e107c6128400d83711731030e006946b1956) (ReplayFast.packedGroup 6 0x5c435381832cca02144438a7d01ce02b4015802502b60a4415e840905d1039ebe7817b081217aa05fc005010605b495385792926001c9b994b510061b54070913f2f9e05ec53e84092192494c295864c8107524c003937301061c9495387ff10061c14212841f2e110226002800726e632ac548823514ea2a7c555819b0ad214141d0879d0761020ea4f8555292615e4392816d000a001c52d93730ca2020c04494b50ffe2ed433780e10daa1c1453e85a72e1200b405681eb2f9e05ec20490c922ee471c0958fbe815b1ffc3a48a5714824cf4c4b800b14e62af4bb78a98811300140b8949f0af2001ca5a87ff176a1d241c898748107157c3ff866f0e0a1d240c197092dfe05c2002c00726e600140418cd0800b020c2bc80ad000e4dcc310800d0112183c05f80050372465a002c6210112527c3cb800d14ba0014777814d16d62fc40738ce6817f00340ca8010815b001c9b994b50af2527c310800d02da1e5c04486d50c1e002c099812d0a2643aa038c7ad0015001e07b833700e2001a046c00b19ed01c6038857904e501c607b80710af2297405681310c86065405f8b6d089215540468ca2817f527c3c080f70bca01c411a860f0ace02b4096857901c604c415b892f121e16140ca800d0f6e5cacb808004815b15e45f9880f17e101c62bc80f7066e001c0388c69101e319a038c0e302ea0cdc07b857901c601c439387f10876001c1398567001a183c0a7801080e303dc19b800700e2319c041c579001501c62bc800b00e2155465040718af21c840388083066e2fb2041c57900e22fcc3cc82ed0e7603dc28287d10ce61c6c4a8898f11e60f5c008407185da1cec07b85050c7e15e43e88337087a020c235846902a602fc339827f107a01c441889090292227c2a080ad063102fe2bc80f7066e02fc5424153866e1c6c38b8ce6810710f439d863f2792020c9c0871b13261ff43cc8ce881071cec04140f7b03a2a042bc981d02a6038c19b81790aaa1574002866d00ea053436f801119a6326407b925482f36074430800b19a105d60448a7c82d7591cb1885be82a70034c0e8a80829f526415b414b8c92190c65d4147862a0d64a0283d4827304e42188d23046634d209ccb3d02a62d4a094ccd710163352090cc6d101631aa08cc00b04b5042640194b50fae1f2ca10814b14be046400e96af04a2508c24195e714fe29cc22b83b30251020e17685050f9e4f24205938113160f4201cd4750005006ea25814e802f05e453e400b8072206c00b82b10016296c1399373293e4a9c5408a7d0f2e4c5c5428a7b0e261b1c00d8a5d14e60f0453697cf12de00440f4819c803710ec529824308a5002e00b803910360ac4407800d00362fdc005949f254e188465c8b710f2e114c002812d19da60bcb00814d1dde09fc36f82972149006e01c801710360ac49b980830036010698b8c9880374dcc006810914ba06e402a949f0c421e5c00d9317193a183c5f186c7025a0102084d49f254e1e5c21d8453262e4d7c64e8be316be20d40ce4083802e00e440d82b1066e00e400b881b0562527c04182d700720034008801710360ac409081950a0a1cc40848b5717ca2fb42b3860f254e19cc294845305d64d7c18b4109802e00e4006801110360ac40418121032a14140848781001a4a9c3108453000a0224b80812d0c1e02043db972a82434dcc5b28be9293e4a9c224879708a6353c666935f11422e72084d3730c8252d45b28be9199e518ca4f84490d822e743cb88a11999020e00b803910360ac49b9800d0022297402a81b9293e4a9c31087970876006c0418003232e4054320821303fa2fa40af8c60810700e400680110c1e353c14c8be918c233344b787d307421c4c5ce84672ff63aec46a8577117605ac27d4039802e00e429c808303d604245b68a8b001605d40908cdf04aa18d411d90930a0204f2090ca8b02ea32d45f981eb254e188452e9373087631a402a81b919a60e84320860f01be000c83f92c5040d04260418039002e0424051981d1516042466f8cd3032a59c4498890715ce518c5d3410995160c1cc0e8cd30c820654953843b011b2a2c9538621196a05d4229860f27b6001449a82392ea9020e585800d151500f63be83a9024204e201ccca30aaa020a00bc6ad00722054c388039102a00f40a3944b011a005c2b38cb4802f00e440a86ad007a051ca318ba7021230e43ff874119e20a7c00b93591f92512c04686410a0a030440185390302062c8b38bd5202d06063e6819128ea10942fa9045125e1f7caa48bf2828f005c356814726b200420a3c039102a331435680590a72042461c8017007a07ac0a0864726be0dbc5d395590182618a084c017312e1ab200bc0390e2a20543568c69002e25bcbe78ba71f9232d42458d72802f00e440a8c690e2a1f343568c390212331400b8ba72bc63f242318039102a32d495c8d72802f4c5c6518017296a33c200bcc39053e31a417884610f5614ec00b909a821300e440a8c390e2a1f3401e86ad0ffe4c5c401946328961cac3a08ca308be2e9c0468cf10a0a0bc40844039807a1ab401c87ff28c61d04a25808d028e4d64be78cfd19e62ea49c98c3b30164ca20a3cfc90d5a4c5c67e8ca528c62ea43ff874119e6051c9c998971876161c4a6890915cd051ec0688d712620e5201cc6ad262e)))) (q (q (ReplayFast.packedGroup 6 0x134402a9156805b0f5c042800504aa0094c0e82b10bb213448f38b25005a0bdc59581e7015202748e0402d87ae02140028255004a60740dc801122ae18c429e40258082021c0128771303a00b4a9881b8805b00943b89525004a1dc43be804f000a0954c0e8451005a004c019800717d205a40084033b03a0152016c7710e4e1fac228852f000a0954016804d0d0a01c4019847e809f1f541c1404d89261244019d80f07520eac02b402db03a00140644025804a001498b9463005a01dcaee852f2bae01f2016c005010e00b40128803262e09d400682550026607489f9369009a14bc3a1402d810e003401290232c8a023ca9a93170f261f5497c8803296a051c27f941e804b0014027856f005a00941fc402d8faa02fa012c00d000a013c2b78025005600b4c0e87d50066030c0ad825304ea16c4a6b9483298a103412296ed067606e499d913f068a5502019c005001a021412a981d0faa102404a91c500660f6422894bd0686125204ac005001a0ac40428255303a0e340cb98d1030e02540dc40338812124401991be809f01040274095b03a1144a5e823506aa02b2027c095016202b404280050e4e1f5405187930d9a02dc157808f080a100c065804f013d02c60568085000a0954c0e80b0817f1e4c15740b1892201c402a9150815b0bdc232409f800a0954c0e83d9005d0256393981d0372510cad681b708a202544cc833905ba254a044c005000e2faa043c00714b5021600280071ba101c61d2807080ff001c5fb407195620042020c00707ad00de003800501a62faa019c00700222fdc2358bda801f003c40c87cd186e27ac230803717e21e2c220950d11ae2354454894b006610aa01bc819001e4c5c6508c3725aa0242019c8c507421ce4178829f0f5223bc1a694df280e113c2c6835330560b3c1f9811101ca165c27297c2801f20645f887dd0ca2042c17897cf262e004465084670e7e18d4060950d11ae241c00789390dce1502007c6170121001e036808d2c7a003c01994930c0a4b4421d800500e2003412a8011008202c40dc8055006e08ec0034037800a00340088c63199604dc1d0864301be32b2007c071000a0034008963d001e332c0ca87930066591401b86432926181411a812d29fa159c497890f035636c484084ab28863ad2007d63d0f2601c4019803725a2204c11a800d002210ec0078cd0806f4b44002800d008200da019c00500e2003412a8011008200cc67d8cdd29e218dc042843b28d6181403f96452a4e319c0af8cb280ff01c4002800d04aa00cc66e94f119ce00440208cfb0c6e0214a3587e90f26114c5b5827f234a05acb238297061a02dc03f8c3701fa330a042d02316d611248e840338f2651540028071001a1e4c0208033006f517c05840339026010403887930faa0d840428033011e1f0c35c8005001a004466c8cad2c7a0924665819529fa021c498803727ba54545b340338f2600cc0478005001a004404486370c96059464d8ccb099658da044c7930066023c00680050162338cb1b84cb04c102160028071001a0044020808503de18c431b8cc8810b1e4ca2f800500e2003412a80110f2601040588085053a099a042c005001a09542918085037244fc58b8235025a03aa042c005001a09540ec88132d0d01c6002815d008300140208071010a02b45418a7315020e8404495e314ae0bc405f80e1126a4e0404f841681c34c5c53d97b514f902fe21d90230199022603880ad1502010404288610c0a004402a80bf11b220b4bf98088817f01c404280ad00820154401845f14e60e849e48199083102b6042804100e200340dc8011104e1e4c3ea8803262e518c97c814728b208fa042c071008201b40028cdf19a62a2c00681c3002209540dc816880830104038d63d00da0232020c00526b20044036804119ee2a2466e8cd12c8a01c45b54041800a4d64008806d0faa010466f8a83002632f466587932c8a4d7c0ca805906b2200c1688b670d860e4c61984490282447489f90f08083002c04293590022010411d8089a62e29ea020d35f2c8a021402093171d850106002964526be0e4c9ac8011010a0104315825523710216002935904aa00440368635010a334cc47964526be0e4c29091b8810b4d64008806d010a2a2ca35810f0c0a08d457394572eed021628280110c6a182c0ca800b0be24d7cb228931120e2b9c5aa80718892003c11a406d80da00340388a8880db1eb400282b10f5a002c54480110f5a01b431580890826002c04240a9800a5ad4b5b84092f8a1582044c06d0c6a022411d88e310064c5c22f8c9518b610fc0af406d8476001412a87ad00da002c6594089800a095430286150c16195415580891956389ca29940f08a256fa044c00504aa0aac0dc8e270a1e503c2fd8123147102165a18cd0810708ec8e8406d825a61fc849956523cd00be0dc805522b5001e31b915a800b038c0428007293e4c5c0418eef254e10ec3c08827000a296ca499373296a200c2ae855f2d5e1b54070941f023a01b452080a9005e12e40c4810d011102a60418007000a209c042949f1006157cb57855d296a4c5ca0f811d00da0534b808a4129261dc4502800b015101b6be7817b081201b453f40858cda020e05f8007293e4c5c002808302da4a9c2bc949326e652d433787ff1c461b54070852b0e92) (q (ReplayFast.packedGroup 6 0x18646738787007e0d0c6504035951204840f5803919f6015c2b280831a92020420980e90f12186461b81410f46020c5f8839f26a200d4677891f0b4212eca7680dd19cd001601c800501990376339871902ad015e02b803919f6020409080830f1211ac09480930c32111c0c989ab131662b437886e126fa61e2002c03919f60484041847301ba104c094841113164a6c448800481bb00e467d8081010603741c440578072015a06ec0dd0aaa337206ec03919f604843d1808103d603a419e8123032251d406e8039010204840f580e919f633740418a7318e2186407d40dd867a04840f5947519ba06cc06e84250256186c09340fb8182085407d90548257020c30c8a9901821f848224127867a07aca3a94f720a90376090803919f611cc19e81eb19ba020c06e8a990c32186c9384123ac9e337201cc12719ba020409081eb010604ac5598d5f0c3252d46ba81230826625c9af9317168630dc5de8d15053e030401c81ed029a555c15d902e807300e482a4123810204ac66e81271abe52d46ba808315661864401845f024207ac3c48c7d088e25740c989ab16ee2294a318bbd05e2122c38887191ae2186c287964f289e155401c83dd0166048c3b78d15269606d451c80c129ba40b429b904d06fa1a841de869320ad04aea31812b000a1ffc3958ba5262e3284a5a808310062f7c30c845f02421e2432380c118ce064c4d5848b12061b9ca808cee82570484075d31726be625ca5a80ea824f200c22f81210ace04a431e8127312e4d7c98b8ca1151230dc5d285050182065410b4127824204a4401845f0106001405c882d1306319c3068789088e049a094c0811985049ea8488ca81032a24041812701020bbc0904081810233ea093ccdd28963342040c12119ba020c3c480e7262e0dbc2d9944b1942334454485050c8202045f8412180220034544411d83d605ba08cc80d010500ce2e6803300ea508208bc119022e41140fd92588233472480f821323a1045e0ff94708223292459b83b701a104360078ba481ef200c0034097974a20645cf40498b9a03dc1b7402583e6446a004c0250eea07ac188808f0ae6002408880972ade493c1338685098a082c0ff906f021a18d4318852707ca454c02484f4821b1dd43b7810c822300943ba81eb021504361ac82b0821714b401640ed89b203b2084ce8f1cde07046ed410385c20eb207ec123289d03ee11c81ec81ef01d4082817f028502ae6f184c31ff101be037913480cb03c4032401d8f2a0dbc00e814d2c02101cc2f4093800a29fa048c23d02ee04ea02cc05922b2409c10491ea80b32b0c049400580462a2404a8005148229cc38a80591506518c52b931728b229ec32381e901822a04a5a88890156413a02cc09101290016401858b1512016498b8a7b0346578c52b809514e6122453680bd06de52d4002821d150e0fbcb2788ef053e2a043f080f6809f200c2e6804e81f3030431a932e81ef49749de403b80763bc2027c04f06dd035e11f842501ad03ae61b8ba519de3284033c29f0e72019a073c04f10050396107846e81bf10040f580df0c8209a2070c7c708ee1f0a002c0050211037e0028138818f001406340b5800a02d2069c0050205033e00283fa819b001417c4023800a008a065c005019d032600281508013001400440c3800a0ff205fc005149902f60028dba816f001421940b1800a36d2056c005157d02a6002944881470014675409f800a30ea04ec005175102560028a8c811f0014311408d800a33ca044c0051791021e0028ca4810b00146634083800a33e203fc00519a901f6002845c80f3001422b407792ae5d3c138406d87ee06d202fc159050a2a7202bc0050242319a027c0570cda52d498b806d009e58040a6805f283e256c093406d80ae19b4a5a9317312e580402f941f00f25214a63404f80ae19b4a5a931728c608e402796372c02110a027c00b009d017eb0096af283d015e33697cf0442120c12780650231013e6338cd104b632845d2887909120042026c005022d01060028128806f00144694033820a173cc41402f8ff20cc2012c00502f9001e0858005810e0094c0e8005001a021412a804d000e03342298040800f001400380a3000a001c01782b0800f01340198005010e003412a8025006e013c1b6845326be001a027c7930faa0d82003c04f009a00cc0028087001a095401280070179013e02b80250726518c0274057804a001436b8393009a00cc043800d04aa54fc09e80f8809f013c3c98025000a1b5c0268033010e003412a981d0faa51f41b2805702aa0d7202bc04d00660014043800d04aa09d407d836c809f0094002839326da028c0028087009a00cc0068255010a0094c0e896f26be033422991d104ca069c9628173032d013601b8005010e003402682b1303a06e4017c02f01190136c0e88030ffe44fc1fa4007800e60da020c055229d00ce044803300821ffc37d852f1c290106003836b00fd00ce04680050562001404380252062003412a8085303a238c01780cd08a606e40dd8535010500be0368005010e003412a8085004a60749af8393306e46e440d8132805b017c1414025805a021c0069645010a001412a8025303a001c5f4808917ce1894017402d805a001c5f9402d80da00b4c0e806d07ae11440dc8085000a095401282b10bb2) (ReplayFast.packedGroup 6 0x112013c01d0002029c071802680673fbc100906a803b002400e800106220e2c01980e31a8100ce00480010047012c0114027802a00446a081cf258a024200ac015004e002400080e30cda0de48cb9193210215f402640278026003a00ac033002a0024000803d006e009cb2782c0808b038c048402781fe009a01bc1350011000e00480f100021d5c022804f009600dc001404580020024078875704a20634022801101ce16bc032854b01bd013e00480f10eae004402780030022031c0a5861119ad013e114976b00bd012e00980e7012500ce000964f001e004401e80092a8600040b38033004500763ed800e801300440008009025e1f643eb87db000a00742aa82410126567c084400980020dbc0008009008f007400240098022011c11f800f0002004c004924f023e4aa42aa82410556008a023c047000255941b74047801e0c4400080e3064a00b600980228013038c000c00f008e0004962804b017600244398311011e01845418255060a011c000804b009e00b405b404f8ee20e9c1cb402d830600b427e8701013210da025c009011e002412a801110e60162000c255002204bc00887d70fb60024000959f07b204247378a8314e60b5440680ac80031f6c004854b0002015473740018fae1dd4004801110da2c942d48005000255941ad40478012004412a808f10e6036a004c50f0c0615cc2b5800902c2180c3b794170079002612a8011047e011c2878255002208fc301856b0bfe0024049404783e21f64a1b810b0bfd006602580191ffa07f48834017802e07d2021c11101a200e452d403b88be018c96280d68073095c0524029ac4e00a2012c4250fb60c44076401791160b1a00ac01325f1003e00b802504aa003c021802500ea005c00a80b3009e00e40a68105092612340bf8005296a47cc264800a8073005401280e30072010c027800f09de01d400b970d0372268403c80c92c0204140bf803b01fa28e201dc1070022011c033929f0075019e3b7877d0ad64e3498b93232eae1242023c04700ce083c83181e11ecd019e7f581e11e7d011e9328fc524c243448218d91226100ee2d584d4805f01bc09f9055041a4502007c025002e09542aa8017004a095407180790086009400b80c9020a05fc00a8075100600441a4824b00e206e400783e8804b009403c8017002a010c06489a10022045cc2d804706220454089402580f2005c00a89a100860044064802504560c44524402588be01e402180170022019c7768605004a00140178393213a60d40548715017e525c1bf8979171e4aec9f5402f808601e40338eed28c6038c00340258086019c00a802f0236009403c8eed002e0054b86811b03e606e42fc89a10e520f2405081010075009600b80152e1a01e4012402f80f2005402180c9002e06e40338011149213647788eed0bf202cc4d0806d005e0362036c9a100f651a41a1949080cf010c0648079002e005400892c5022a01b202bc9450585012e00c81ff04263fd200ac067002a012c03c808f00ad019e03c80e300af00540678043002e004425784ed03a24b1418880aa802b005c0a2801704aa015c2aa8017019e010cacf807906f2005202bc03d008601d402b94212552010c00b8011020a05fc01b809080af010c027c18d0209012e3ec8043002e004408e807901920db418880af01de07f40218017002205cc29a92c506220db2021c005012600fe05e800b009e008a00ec31d0015005e0068a730126008c006801d15165f3c00b401d812a00140278964803700340494013a6be006c0098042803700fc4708005312e006c00e800a807f00fc98b801314ae00140338715009601fc9ac801100ae20b44c194971705015e0098a57000a0b9c05c8bb100ae2eba03fc0131739019e009809c80af013c0054043812e027201fc03d002600fc470935f100611f40028a570086007400d404381860c4c044403f80264d7c0878b9d0c22027200ec005070e52d400e4013807a200c2418013000a0e1c23e94b506de007600e80e08027200c23e8483262e52d40088013007e326c66d8c3300ce32f201fd4b5100611f40098483262e0014021803f00220014046806710320212009c03d1006120c008931708fa117c0028013013e0334041829f0102113ca1e84bb0736015c060804b010d015e0028733069622ac484804300ae141440c807f088a028a066c03f0009027ea5a808d90320232041c8030906004498b845f053e02043aa940681031ccc4a6894f121220bc07c804280af18d42a0404b90320012021c819010d00fe40c809e807b002c00240398436010a01ac66d01c1006610880e4801f00f400c40059966003c58480350106001401c8cfb2bc6043201cc119000900d60078b09000a194406980050ca24d64003400f806a07ac0028651000e330c4019317194218d40078481174a030401c8cd10ad62f1c0d981b128ea03d4a7890288073001432880070106200c0079317194212045d280c10e7e18d4a0c400f800a020c328800718ce003c2668ba4806b020c00286130ca2001c401845f006a319c0078ba5090e30dc0679784806b001432880eb000d001601c8083055a00e467d812101060bbc6688081198600e467d80831a92020409081eb00ae104c07487d90aca001401a8345074e11e4025837b0876008c52f807d19de))) (q (ReplayFast.packedGroup 4 0xd14014800d003e001c00582f7003a532400480252aba07b4008803b162e003e01c80d0800f001c00e97bb001d007600e803c803f0034000401d801a00740078001084a03da00ec01f003a0034000800b084a022c03a8918803f0074006801f00020024212836f2e2e03cc48c401f801a002a00ec00d001e006c00084250091006e0078013000d002e00580008033503c0ff821100ad005e002803f005a024a005c1b90013001400b800b0012513a00bc0470032005400b82470001005e00b964e8033006c00881ed0032000c11f80b106de006411f97310032010c00c80052eda3b140c787bf01aa398a00dc019002e08ba00cc01901c6074c337802b0306058c039801a80330004b8b836e802b005401e4017835e003a00ac015002e07b4bb54017801e06bc0d881b3002e00642eb80e300d654e494f80690b7e007c018840300ed005e00c85d50bae003c07180172a72014a00cc01506dd005e2ad845905b6040a00ac0e3253e00263b780348007006400b40018002038c0028009029a58040088015003a0004001802101ce06942c880910bce0102010c01d002a002400080110042106cbb581248043008400981c30095000e001801c80430044114814b046d0076004813500120004011801d001200540008011004e008414380330396) (q (ReplayFast.packedGroup 3 0x3400d80e3000e002c00081852e621f6c00880030032018a001c00100220c4400180b1001d001e00d801f002a13bc003807d003e00340718007002a097c0059897068a09bc065805b004e001200ac1ed003e001c00680230042026c8189475002a06dc08a807d1dd9008e006800b000e01f41a24021801a007c00580070022008c01080c500490086006801f001600240104023a58a003400f800b000e0044adf8022804f02a440597c6804b035c0014021801a00440108023162e000c06884250071008e0288eec8043001c0068011013640c40db80630236006200ec1c9020e078c0f28f5c800f001c00e800d0016) (ReplayFast.packedGroup 2 0x5c002801b0aaa003c00680030022006c0058379000e000410c80130012038c1a48041009a02d43078641005e109400e400f8006003400d800b2c020de407f80090002001c10c80130cda038c295803d0aaa01742d5824100360024020804d0c1e1772001c01b06de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37857 : (runProg 6 (evenMask 217) (s37857,get4 s37857 0) p37857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h102 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3259 u123 123) u128 128),Z6910,(R u1 Z4 1)⟩,⟨Z716,(R (R Z4468 u32 32) u96 96),(R Z7561 u111 111),Z716⟩,⟨(R Z1420 u32 32),(R (R Z5373 u90 90) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2346,Z6094,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z172 68),Z3470,(R Z7065 u111 111),(R u68 Z172 68)⟩,⟨Z885,(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z7843 u111 111),Z885⟩,⟨Z1594,Z5558,Z1594,Z1594⟩,⟨Z2560,Z6314,Z2560,Z2560⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3652,Z7190,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u117 Z1067 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6562,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3877,Z7366,(R u68 Z580 68)⟩,⟨Z1189,Z5192,Z1189,Z1189⟩,⟨Z2154,Z5816,Z2154,Z2154⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z6937,(R u65 Z25 65)⟩,⟨Z737,Z4612,Z7647,Z737⟩,⟨Z1474,(R Z5417 u90 90),Z1474,Z1474⟩,⟨(R u102 Z2388 102),Z6138,(R u102 Z2388 102),(R u102 Z2388 102)⟩⟩,⟨⟨(R u65 Z218 65),Z3530,Z7091,(R u65 Z218 65)⟩,⟨Z938,(R (R Z4860 u78 78) u106 106),Z938,Z938⟩,⟨(R u65 Z1694 65),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),Z3725,(R Z7235 u111 111),(R u65 Z430 65)⟩,⟨Z1110,(R Z5012 u106 106),Z1110,Z1110⟩,⟨(R u102 Z1955 102),Z5729,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6646,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z621,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7402,Z621⟩,⟨(R u57 Z1242 57),(R (R Z5241 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z6797,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3375,Z6992,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z779 u32 32),(R (R (R Z4738 u32 32) u78 78) u96 96),Z7695,(R Z779 u32 32)⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨Z2416,Z6202,Z2416,Z2416⟩⟩,⟨⟨Z301,Z3572,Z7120,Z301⟩,⟨(R u4 Z973 4),(R Z4882 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R (R Z5620 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2671,Z6453,Z2671,Z2671⟩⟩,⟨⟨Z512,Z3778,(R Z7287 u111 111),Z512⟩,⟨Z1135,Z5036,Z1135,Z1135⟩,⟨(R Z2001 u40 40),(R Z5766 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2843 117),Z6727,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,(R Z4240 u120 120),Z7439,Z654⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨Z2264,Z5966,Z2264,Z2264⟩,⟨Z3098,Z6839,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3424,Z7042,(R u4 Z155 4)⟩,⟨(R u1 Z825 1),(R (R Z4792 u78 78) u90 90),Z7750,(R u1 Z825 1)⟩,⟨Z1564,(R (R Z5513 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2467,Z6256,Z2467,Z2467⟩⟩,⟨⟨(R u4 Z335 4),Z3611,Z7156,(R u4 Z335 4)⟩,⟨(R u68 Z1012 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z541,Z3829,(R Z7317 u111 111),Z541⟩,⟨Z1164,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨(R (R u104 Z2081 104) u120 120),Z5793,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z2922 57),Z6748,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z670,(R (R Z4444 u32 32) u96 96),(R Z7471 u111 111),Z670⟩,⟨Z1373,(R Z5339 u90 90),Z1373,Z1373⟩,⟨Z2293,Z6034,Z2293,Z2293⟩,⟨(R u64 Z3174 64),Z6885,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3265 64),Z6915,(R u1 Z12 1)⟩,⟨Z720,(R Z4540 u120 120),Z7574,Z720⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5384 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2351,Z6114,Z2351,Z2351⟩⟩,⟨⟨(R u1 Z176 1),Z3489,Z7071,(R u1 Z176 1)⟩,⟨Z894,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z894,Z894⟩,⟨Z1598,Z5571,Z1598,Z1598⟩,⟨Z2582,Z6334,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z395 1),Z3686,Z7194,(R u1 Z395 1)⟩,⟨Z1079,(R (R (R Z4987 u32 32) u96 96) u120 120),Z1079,Z1079⟩,⟨(R u53 Z1891 53),(R Z5714 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),Z6586,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3881,Z7375,(R u68 Z587 68)⟩,⟨(R Z1207 u32 32),(R (R Z5209 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2161,Z5823,Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z6780,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3331,(R Z6943 u111 111),(R u65 Z30 65)⟩,⟨Z745,Z4656,Z7653,Z745⟩,⟨Z1479,Z5429,Z1479,Z1479⟩,⟨Z2404,Z6153,Z2404,Z2404⟩⟩,⟨⟨Z242,Z3540,Z7097,Z242⟩,⟨Z950,(R (R (R Z4864 u78 78) u106 106) u120 120),Z950,Z950⟩,⟨Z1706,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2645,Z6394,Z2645,Z2645⟩⟩,⟨⟨Z453,Z3732,(R Z7245 u111 111),Z453⟩,⟨Z1117,Z5023,Z1117,Z1117⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5736,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6678 u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z638,(R (R Z4011 u78 78) u106 106),Z7411,Z638⟩,⟨(R u121 Z1276 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5864 u120 120),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3014 57),Z6814,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3384,(R Z7006 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z783 u32 32),(R Z4743 u78 78),Z7713,(R Z783 u32 32)⟩,⟨Z1517,Z5488,Z1517,Z1517⟩,⟨Z2420,(R Z6222 u111 111),Z2420,Z2420⟩⟩,⟨⟨Z306,Z3581,Z7126,Z306⟩,⟨(R u4 Z982 4),(R (R Z4890 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R (R Z5624 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2679,Z6462,Z2679,Z2679⟩⟩,⟨⟨Z518,Z3787,Z7294,Z518⟩,⟨Z1148,Z5044,Z1148,Z1148⟩,⟨(R u104 Z2009 104),(R Z5773 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2847 117),Z6732,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z658,(R (R Z4320 u32 32) u96 96),Z7444,Z658⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨Z2268,Z5982,Z2268,Z2268⟩,⟨(R Z3102 u123 123),Z6846,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3430,Z7049,(R u68 Z160 68)⟩,⟨(R u65 Z845 65),(R (R Z4797 u78 78) u90 90),(R Z7763 u111 111),(R u65 Z845 65)⟩,⟨Z1568,(R (R Z5518 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2493,Z6278,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z346 4),Z3632,(R Z7167 u111 111),(R u4 Z346 4)⟩,⟨Z1018,(R Z4946 u90 90),Z1018,Z1018⟩,⟨(R u4 Z1834 4),(R (R Z5640 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6518,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z546,Z3837,Z7333,Z546⟩,⟨Z1172,(R (R Z5121 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z5798 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6756,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z677,(R (R Z4452 u32 32) u96 96),Z7481,Z677⟩,⟨(R Z1390 u123 123),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2302,Z6046,Z2302,Z2302⟩,⟨Z3204,Z6890,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3270 64),Z6923,(R u1 Z16 1)⟩,⟨Z724,(R (R Z4576 u106 106) u120 120),(R Z7594 u111 111),Z724⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5393 u90 90) u120 120),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2358,Z6123,Z2358,Z2358⟩⟩,⟨⟨(R u1 Z186 1),Z3496,Z7078,(R u1 Z186 1)⟩,⟨Z913,(R (R Z4849 u78 78) u106 106),Z913,Z913⟩,⟨(R Z1602 u96 96),Z5585,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2601,Z6342,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z402 1),Z3712,(R Z7199 u111 111),(R u1 Z402 1)⟩,⟨Z1092,(R Z5002 u106 106),Z1092,Z1092⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5718,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2753,Z6610,Z2753,Z2753⟩⟩,⟨⟨Z599,Z3885,Z7388,Z599⟩,⟨(R Z1229 u96 96),(R Z5231 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2195,Z5838,Z2195,Z2195⟩,⟨(R u57 Z2956 57),Z6784,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,Z6972,(R u65 Z34 65)⟩,⟨(R Z754 u111 111),Z4676,(R Z7664 u111 111),(R Z754 u111 111)⟩,⟨Z1495,(R (R Z5435 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2408,Z6162,Z2408,Z2408⟩⟩,⟨⟨(R Z253 u38 38),Z3546,Z7109,(R Z253 u38 38)⟩,⟨Z958,(R Z4869 u78 78),Z958,Z958⟩,⟨(R Z1735 u38 38),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2660 u123 123),Z6414,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z462,Z3738,Z7253,Z462⟩,⟨Z1123,Z5028,Z1123,Z1123⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5749 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u53 Z2809 53),Z6694,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z644,Z4080,Z7424,Z644⟩,⟨(R Z1282 u90 90),Z5261,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5869 u120 120),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3062,Z6822,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3393,Z7020,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4752 u78 78) u90 90),(R Z7727 u111 111),(R (R Z805 u78 78) u96 96)⟩,⟨Z1535,(R Z5499 u120 120),Z1535,Z1535⟩,⟨Z2454,Z6234,Z2454,Z2454⟩⟩,⟨⟨Z322,Z3589,Z7133,Z322⟩,⟨(R u4 Z989 4),(R Z4896 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1805,Z1805⟩,⟨Z2706,Z6478,Z2706,Z2706⟩⟩,⟨⟨Z525,Z3799,Z7298,Z525⟩,⟨Z1154,Z5055,Z1154,Z1154⟩,⟨Z2022,(R Z5780 u106 106),Z2022,Z2022⟩,⟨(R u64 Z2870 64),Z6737,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z662,(R (R Z4372 u32 32) u96 96),(R Z7450 u111 111),Z662⟩,⟨Z1350,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1350,Z1350⟩,⟨Z2276,Z5998,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6861,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3446,Z7055,(R u68 Z164 68)⟩,⟨Z859,(R Z4812 u78 78),(R Z7791 u111 111),Z859⟩,⟨Z1572,(R Z5538 u120 120),Z1572,Z1572⟩,⟨Z2507,Z6286,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z365 68),Z3639,Z7176,(R u68 Z365 68)⟩,⟨(R u53 Z1038 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5644 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2729 53),Z6534,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3854,Z7343,(R u4 Z555 4)⟩,⟨Z1176,(R (R Z5126 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z5803 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6762,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z708,(R (R (R Z4456 u32 32) u96 96) u120 120),Z7501,Z708⟩,⟨Z1396,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1396,Z1396⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨(R Z3208 u128 128),Z6899,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3278 64),Z6933,(R u65 Z21 65)⟩,⟨Z732,Z4596,Z7641,Z732⟩,⟨Z1470,(R Z5407 u90 90),Z1470,Z1470⟩,⟨Z2367,Z6127,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z208 65),Z3503,Z7085,(R u65 Z208 65)⟩,⟨Z917,(R (R Z4855 u78 78) u120 120),Z917,Z917⟩,⟨(R u1 Z1666 1),(R (R Z5600 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6362,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z422 65),Z3718,Z7216,(R u65 Z422 65)⟩,⟨Z1101,(R Z5008 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z5723,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z6624,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z609,(R Z3959 u120 120),Z7393,Z609⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2207,(R Z5848 u120 120),Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z6791,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R Z6979 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z758,(R Z4719 u120 120),(R Z7685 u111 111),Z758⟩,⟨Z1499,(R (R Z5440 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2412,Z6182,Z2412,Z2412⟩⟩,⟨⟨(R Z275 u78 78),Z3563,Z7114,(R Z275 u78 78)⟩,⟨Z967,(R Z4876 u78 78),Z967,Z967⟩,⟨(R Z1762 u106 106),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3756,(R Z7269 u111 111),(R (R Z490 u90 90) u106 106)⟩,⟨Z1127,(R Z5032 u120 120),Z1127,Z1127⟩,⟨Z1977,(R Z5759 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z6715,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4167,(R Z7431 u111 111),(R Z648 u78 78)⟩,⟨Z1302,(R Z5275 u106 106),Z1302,Z1302⟩,⟨Z2245,Z5923,Z2245,Z2245⟩,⟨Z3072,Z6829,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3417,(R Z7034 u111 111),(R u4 Z150 4)⟩,⟨(R Z809 u96 96),(R Z4777 u78 78),(R Z7738 u111 111),(R Z809 u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5508,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2460 64),Z6246,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z330,Z3595,(R Z7142 u111 111),Z330⟩,⟨(R u68 Z1004 68),(R Z4902 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5632 u32 32) u96 96),Z1815,Z1815⟩,⟨(R Z2715 u120 120),Z6488,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z532,Z3806,Z7303,Z532⟩,⟨Z1160,(R Z5087 u90 90),Z1160,Z1160⟩,⟨(R u104 Z2061 104),(R Z5787 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2916 57),Z6743,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,(R (R (R Z4432 u32 32) u96 96) u106 106),Z7461,Z666⟩,⟨Z1367,(R Z5324 u90 90),Z1367,Z1367⟩,⟨(R Z2289 u106 106),(R Z6018 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6878 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3462,Z7059,(R u68 Z168 68)⟩,⟨Z873,(R Z4825 u78 78),(R Z7815 u111 111),Z873⟩,⟨Z1590,(R Z5548 u106 106),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6304,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3645,Z7181,(R u68 Z372 68)⟩,⟨(R u117 Z1059 117),Z4978,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6554,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3873,Z7353,(R u4 Z563 4)⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨Z2145,Z5810,Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z6768,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z712,(R (R Z4464 u32 32) u96 96),Z7514,Z712⟩,⟨(R Z1415 u32 32),(R Z5364 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2330,Z6074,Z2330,Z2330⟩,⟨(R u64 Z3218 64),Z6906,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3260 u111 111) u123 123) u128 128),Z6912,(R u1 Z6 1)⟩,⟨Z717,Z4520,(R Z7564 u111 111),Z717⟩,⟨Z1429,(R (R Z5379 u90 90) u106 106),Z1429,Z1429⟩,⟨(R Z2347 u111 111),Z6102,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3471,Z7066,(R u68 Z173 68)⟩,⟨Z887,(R (R (R Z4831 u32 32) u78 78) u96 96),Z7844,Z887⟩,⟨Z1595,Z5564,Z1595,Z1595⟩,⟨Z2576,Z6318,Z2576,Z2576⟩⟩,⟨⟨Z387,Z3682,Z7191,Z387⟩,⟨(R u117 Z1069 117),(R (R Z4984 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z5708 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6570,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3878,(R Z7367 u111 111),(R u68 Z581 68)⟩,⟨Z1195,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1195,Z1195⟩,⟨Z2157,(R Z5819 u120 120),Z2157,Z2157⟩,⟨(R u57 Z2949 57),Z6775,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,Z6938,(R u65 Z26 65)⟩,⟨Z739,Z4620,Z7648,Z739⟩,⟨Z1475,(R (R Z5418 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R Z2397 u78 78) u106 106),Z6142,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3531,(R Z7092 u111 111),(R u65 Z219 65)⟩,⟨Z940,(R (R Z4861 u78 78) u106 106),Z940,Z940⟩,⟨(R u65 Z1698 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6385,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z431 65),Z3726,Z7236,(R u65 Z431 65)⟩,⟨Z1113,(R Z5015 u106 106),Z1113,Z1113⟩,⟨(R u102 Z1957 102),Z5730,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2786 117),Z6648,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z622,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7407,Z622⟩,⟨(R u57 Z1244 57),(R (R Z5242 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z5858 u120 120),Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z6802,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z6997,Z88⟩,⟨Z780,(R Z4740 u78 78),Z7707,Z780⟩,⟨Z1508,(R Z5468 u106 106),Z1508,Z1508⟩,⟨Z2417,Z6206,Z2417,Z2417⟩⟩,⟨⟨Z302,Z3574,Z7123,Z302⟩,⟨(R u4 Z976 4),(R Z4887 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1787,Z1787⟩,⟨Z2673,Z6454,Z2673,Z2673⟩⟩,⟨⟨Z514,Z3780,Z7288,Z514⟩,⟨Z1137,(R Z5038 u120 120),Z1137,Z1137⟩,⟨Z2003,(R Z5767 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2844 117),(R Z6728 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,(R (R (R Z4262 u32 32) u90 90) u96 96),Z7440,Z655⟩,⟨Z1313,Z5284,Z1313,Z1313⟩,⟨Z2265,Z5970,Z2265,Z2265⟩,⟨(R (R Z3099 u123 123) u128 128),Z6843,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3425,Z7043,(R u4 Z156 4)⟩,⟨Z833,(R (R Z4793 u78 78) u90 90),(R Z7751 u111 111),Z833⟩,⟨Z1565,(R (R Z5514 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u64 Z2470 64),Z6258,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3613,Z7163,(R u4 Z339 4)⟩,⟨(R u68 Z1013 68),(R Z4937 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R (R Z5637 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6513,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z543,Z3830,Z7322,Z543⟩,⟨Z1165,(R (R Z5118 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6749,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,(R (R Z4446 u32 32) u96 96),Z7472,Z671⟩,⟨Z1375,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1375,Z1375⟩,⟨(R Z2294 u106 106),Z6038,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3183,Z6886,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3266 64),Z6917,(R u1 Z13 1)⟩,⟨Z721,Z4552,Z7576,Z721⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5387 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2352,Z6118,Z2352,Z2352⟩⟩,⟨⟨(R u1 Z180 1),Z3491,Z7072,(R u1 Z180 1)⟩,⟨Z897,(R (R (R Z4835 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨Z1599,Z5572,Z1599,Z1599⟩,⟨Z2585,Z6336,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z396 1),Z3707,Z7195,(R u1 Z396 1)⟩,⟨Z1082,(R (R Z4988 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5715 u106 106),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2748 117),(R Z6590 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3882,Z7379,(R u68 Z589 68)⟩,⟨(R Z1208 u32 32),Z5217,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R Z5834 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z6944,(R u65 Z31 65)⟩,⟨Z748,Z4662,Z7656,Z748⟩,⟨Z1481,(R (R Z5432 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2405,Z6154,Z2405,Z2405⟩⟩,⟨⟨Z249,Z3542,(R Z7104 u111 111),Z249⟩,⟨Z952,(R (R Z4865 u78 78) u106 106),Z952,Z952⟩,⟨Z1712,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1712,Z1712⟩,⟨Z2646,Z6402,Z2646,Z2646⟩⟩,⟨⟨Z456,Z3733,Z7248,Z456⟩,⟨Z1119,Z5024,Z1119,Z1119⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5737,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,Z6682,Z2806,Z2806⟩⟩,⟨⟨Z639,(R Z4022 u78 78),Z7412,Z639⟩,⟨(R u121 Z1277 121),(R (R Z5246 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5865 u120 120),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),(R Z6815 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3385,Z7014,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z784 u32 32),(R Z4744 u78 78),(R Z7715 u111 111),(R Z784 u32 32)⟩,⟨Z1518,(R Z5490 u120 120),Z1518,Z1518⟩,⟨Z2421,(R Z6224 u111 111),Z2421,Z2421⟩⟩,⟨⟨Z307,Z3583,Z7128,Z307⟩,⟨(R u4 Z984 4),(R Z4891 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1796,(R (R Z5625 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2680,Z6466,Z2680,Z2680⟩⟩,⟨⟨Z519,Z3789,Z7295,Z519⟩,⟨Z1150,(R Z5052 u120 120),Z1150,Z1150⟩,⟨(R u104 Z2010 104),(R Z5774 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2848 117),Z6733,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z659,(R Z4332 u106 106),Z7445,Z659⟩,⟨Z1346,(R Z5309 u120 120),Z1346,Z1346⟩,⟨Z2273,Z5986,Z2273,Z2273⟩,⟨(R (R Z3103 u123 123) u128 128),Z6852,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3441,(R Z7050 u111 111),(R u68 Z161 68)⟩,⟨(R u65 Z849 65),(R (R Z4798 u78 78) u90 90),Z7764,(R u65 Z849 65)⟩,⟨Z1569,(R (R Z5519 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u104 Z2495 104),Z6280,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u4 Z351 4),Z3633,Z7168,(R u4 Z351 4)⟩,⟨(R u53 Z1027 53),(R (R Z4948 u90 90) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R (R Z5641 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6519,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3839,Z7336,(R u4 Z548 4)⟩,⟨Z1173,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1173,Z1173⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z6757,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z705,(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7483 u111 111),Z705⟩,⟨(R Z1391 u123 123),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2308,Z6050,Z2308,Z2308⟩,⟨(R Z3205 u128 128),Z6891,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3272 64),Z6924,(R u1 Z17 1)⟩,⟨Z725,(R Z4578 u106 106),Z7601,Z725⟩,⟨Z1447,(R Z5395 u90 90),Z1447,Z1447⟩,⟨Z2360,Z6124,Z2360,Z2360⟩⟩,⟨⟨(R u65 Z202 65),Z3498,(R Z7079 u111 111),(R u65 Z202 65)⟩,⟨(R Z914 u90 90),(R Z4850 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1603 u96 96),Z5586,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,Z6350,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z415 65),Z3713,Z7200,(R u65 Z415 65)⟩,⟨Z1095,Z5003,Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z5719,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),Z6614,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z602,Z3886,(R Z7389 u111 111),Z602⟩,⟨(R (R Z1230 u96 96) u120 120),Z5232,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2196,(R Z5839 u120 120),Z2196,Z2196⟩,⟨(R u121 Z2973 121),Z6788,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z6974,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z755 u111 111),(R Z4695 u120 120),Z7665,(R Z755 u111 111)⟩,⟨Z1496,(R (R Z5436 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2409,Z6164,Z2409,Z2409⟩⟩,⟨⟨(R Z254 u38 38),Z3547,Z7110,(R Z254 u38 38)⟩,⟨Z961,(R (R Z4872 u78 78) u120 120),Z961,Z961⟩,⟨Z1736,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1736,Z1736⟩,⟨(R Z2661 u123 123),Z6418,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z464,Z3739,(R Z7254 u111 111),Z464⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨(R u102 Z1968 102),Z5751,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2810 53),(R Z6702 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z645,Z4088,Z7426,Z645⟩,⟨Z1291,Z5263,Z1291,Z1291⟩,⟨Z2242,(R Z5871 u120 120),Z2242,Z2242⟩,⟨(R u64 Z3069 64),Z6825,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3412,(R Z7028 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z806 u78 78),(R (R (R Z4755 u32 32) u78 78) u96 96),Z7728,(R Z806 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5500,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2455,Z6236,Z2455,Z2455⟩⟩,⟨⟨Z327,Z3591,(R Z7134 u111 111),Z327⟩,⟨(R u4 Z990 4),(R Z4897 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,(R (R Z5629 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2707,(R Z6482 u111 111),Z2707,Z2707⟩⟩,⟨⟨Z526,Z3801,Z7299,Z526⟩,⟨Z1155,Z5056,Z1155,Z1155⟩,⟨(R Z2029 u111 111),(R (R Z5784 u106 106) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u64 Z2874 64),Z6738,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z663,(R Z4407 u120 120),Z7451,Z663⟩,⟨Z1358,(R Z5318 u90 90),Z1358,Z1358⟩,⟨Z2278,Z6002,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6865,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3452,Z7056,(R u68 Z165 68)⟩,⟨Z864,(R (R (R Z4813 u32 32) u78 78) u96 96),Z7810,Z864⟩,⟨Z1573,Z5540,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3641,Z7178,(R u68 Z366 68)⟩,⟨(R u117 Z1053 117),(R Z4969 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6538,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3861,Z7349,(R u4 Z557 4)⟩,⟨Z1177,Z5147,Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z5804,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6764,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z709,(R (R Z4458 u32 32) u96 96),Z7502,Z709⟩,⟨Z1397,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1397,Z1397⟩,⟨Z2320,Z6062,Z2320,Z2320⟩,⟨Z3209,Z6901,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3281 64),Z6934,(R u65 Z22 65)⟩,⟨Z733,Z4600,Z7643,Z733⟩,⟨Z1471,(R Z5410 u90 90),Z1471,Z1471⟩,⟨(R u102 Z2376 102),Z6130,(R u102 Z2376 102),(R u102 Z2376 102)⟩⟩,⟨⟨(R u65 Z212 65),Z3505,Z7086,(R u65 Z212 65)⟩,⟨Z926,(R Z4857 u78 78),Z926,Z926⟩,⟨(R u1 Z1674 1),(R (R Z5601 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2609,Z6366,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z424 65),Z3719,(R Z7224 u111 111),(R u65 Z424 65)⟩,⟨Z1104,Z5009,Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z5724,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),Z6634,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z615,(R (R Z3987 u78 78) u90 90),(R Z7395 u111 111),Z615⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5238 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2209,(R Z5849 u120 120),Z2209,Z2209⟩,⟨(R u57 Z3001 57),Z6794,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z6980,(R u68 (R u65 Z62 65) 68)⟩,⟨Z762,(R Z4720 u120 120),Z7689,Z762⟩,⟨Z1500,(R (R Z5441 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2413,Z6186,Z2413,Z2413⟩⟩,⟨⟨Z281,Z3566,(R Z7115 u111 111),Z281⟩,⟨Z968,(R Z4878 u78 78),Z968,Z968⟩,⟨Z1765,(R (R Z5617 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2667,(R Z6438 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3757,(R Z7275 u111 111),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1128,Z5033,Z1128,Z1128⟩,⟨Z1990,(R Z5760 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2820 53),Z6716,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4202 u32 32) u96 96),Z7432,(R Z649 u78 78)⟩,⟨Z1304,(R Z5276 u106 106),Z1304,Z1304⟩,⟨Z2246,Z5954,Z2246,Z2246⟩,⟨Z3092,Z6835,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3418,Z7037,(R u4 Z152 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z7743,(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5510 u32 32) u96 96),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2461,Z6250,Z2461,Z2461⟩⟩,⟨⟨Z332,Z3596,Z7148,Z332⟩,⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R (R Z5633 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2716,Z6494,Z2716,Z2716⟩⟩,⟨⟨Z535,Z3808,(R Z7304 u111 111),Z535⟩,⟨Z1161,Z5101,Z1161,Z1161⟩,⟨(R u104 Z2065 104),(R Z5788 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2919 57),Z6744,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z667,(R (R Z4438 u32 32) u96 96),(R Z7465 u111 111),Z667⟩,⟨Z1368,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1368,Z1368⟩,⟨(R Z2290 u106 106),(R Z6020 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6879,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7061,(R u68 Z169 68)⟩,⟨Z877,(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z7827 u111 111),Z877⟩,⟨Z1591,(R Z5550 u106 106),Z1591,Z1591⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6306,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3647,Z7184,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u117 Z1062 117),(R (R Z4980 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6556,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3874,Z7358,(R u4 Z566 4)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨Z2147,(R Z5812 u120 120),Z2147,Z2147⟩,⟨(R u121 Z2943 121),Z6769,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z713,(R (R Z4465 u32 32) u96 96),Z7517,Z713⟩,⟨(R Z1417 u32 32),(R (R Z5369 u90 90) u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2342 u111 111),Z6082,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3221 64),Z6907,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3261 u111 111) u128 128),Z6913,(R u1 Z8 1)⟩,⟨Z718,Z4528,Z7567,Z718⟩,⟨Z1430,(R (R Z5381 u90 90) u106 106),Z1430,Z1430⟩,⟨Z2348,Z6106,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z174 68),Z3472,Z7069,(R u68 Z174 68)⟩,⟨Z888,(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z7846 u111 111),Z888⟩,⟨Z1596,Z5565,Z1596,Z1596⟩,⟨Z2579,Z6322,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z389 1),Z3683,Z7192,(R u1 Z389 1)⟩,⟨Z1070,(R (R Z4985 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1885 53),(R Z5709 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6574,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3879,Z7373,(R u68 Z583 68)⟩,⟨(R Z1203 u32 32),(R Z5205 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2159,Z5821,Z2159,Z2159⟩,⟨(R u57 Z2950 57),(R Z6776 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,Z6941,(R u65 Z28 65)⟩,⟨Z742,Z4650,(R Z7649 u111 111),Z742⟩,⟨Z1476,(R Z5427 u120 120),Z1476,Z1476⟩,⟨Z2402,Z6149,Z2402,Z2402⟩⟩,⟨⟨Z225,Z3538,Z7093,Z225⟩,⟨Z941,(R (R Z4862 u78 78) u106 106),Z941,Z941⟩,⟨(R u65 Z1700 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6386,Z2635,Z2635⟩⟩,⟨⟨Z436,Z3727,Z7241,Z436⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨(R u102 Z1959 102),Z5731,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6673,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z623,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7408 u111 111),Z623⟩,⟨(R u57 Z1248 57),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5859 u120 120),Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z6806,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3378,(R Z6998 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z781 u32 32),(R (R Z4741 u78 78) u106 106),Z7708,(R Z781 u32 32)⟩,⟨Z1509,Z5476,Z1509,Z1509⟩,⟨Z2418,Z6214,Z2418,Z2418⟩⟩,⟨⟨Z303,Z3575,Z7124,Z303⟩,⟨(R u4 Z978 4),(R Z4888 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R (R Z5622 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2674,Z6455,Z2674,Z2674⟩⟩,⟨⟨Z515,Z3784,(R Z7290 u111 111),Z515⟩,⟨Z1141,Z5041,Z1141,Z1141⟩,⟨(R u104 Z2004 104),(R (R Z5770 u106 106) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2845 117),Z6729,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z656,(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z7441 u111 111),Z656⟩,⟨Z1314,Z5291,Z1314,Z1314⟩,⟨Z2266,Z5974,Z2266,Z2266⟩,⟨(R (R Z3100 u123 123) u128 128),Z6844,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3427,Z7045,(R u4 Z157 4)⟩,⟨(R u65 Z840 65),(R (R Z4794 u78 78) u90 90),Z7759,(R u65 Z840 65)⟩,⟨Z1566,(R (R Z5516 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u64 Z2473 64),Z6262,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3620,(R Z7164 u111 111),(R u4 Z340 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6514,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z544,Z3833,Z7328,Z544⟩,⟨Z1167,(R (R Z5119 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u57 Z2086 57),Z5795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6752,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z672,(R (R Z4448 u32 32) u96 96),Z7479,Z672⟩,⟨Z1379,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1379,Z1379⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3202,Z6888,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3267 64),Z6920,(R u1 Z14 1)⟩,⟨Z722,(R Z4556 u106 106),Z7586,Z722⟩,⟨(R Z1444 u90 90),(R Z5388 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2354,Z6121,Z2354,Z2354⟩⟩,⟨⟨(R u1 Z181 1),Z3493,Z7073,(R u1 Z181 1)⟩,⟨Z903,(R (R (R Z4836 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R Z1600 u96 96),(R Z5582 u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2599,(R Z6338 u111 111),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z398 1),Z3708,Z7197,(R u1 Z398 1)⟩,⟨Z1087,(R (R Z4989 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5716 u106 106),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2751 117),Z6594,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3883,(R Z7380 u111 111),(R u68 Z590 68)⟩,⟨Z1209,(R Z5218 u120 120),Z1209,Z1209⟩,⟨Z2190,Z5836,Z2190,Z2190⟩,⟨(R u57 Z2954 57),Z6782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,Z6967,(R u65 Z32 65)⟩,⟨Z752,Z4672,Z7658,Z752⟩,⟨Z1485,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1485,Z1485⟩,⟨Z2406,Z6156,Z2406,Z2406⟩⟩,⟨⟨(R Z250 u38 38),Z3543,Z7107,(R Z250 u38 38)⟩,⟨Z954,(R (R Z4866 u78 78) u106 106),Z954,Z954⟩,⟨Z1726,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2649,Z6406,Z2649,Z2649⟩⟩,⟨⟨Z459,Z3735,Z7250,Z459⟩,⟨Z1120,(R Z5025 u120 120),Z1120,Z1120⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5740,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u53 Z2807 53),(R Z6690 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z640,(R (R Z4070 u32 32) u96 96),Z7413,Z640⟩,⟨(R u121 Z1279 121),(R Z5258 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),Z5866,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3052,Z6819,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3386,Z7018,(R u68 (R u65 Z115 65) 68)⟩,⟨Z791,(R Z4749 u78 78),Z7723,Z791⟩,⟨Z1519,Z5494,Z1519,Z1519⟩,⟨Z2423,Z6226,Z2423,Z2423⟩⟩,⟨⟨Z316,Z3585,Z7129,Z316⟩,⟨(R u4 Z986 4),(R (R Z4894 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,(R (R Z5626 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2690,Z6468,Z2690,Z2690⟩⟩,⟨⟨Z520,Z3791,Z7296,Z520⟩,⟨Z1151,(R Z5053 u120 120),Z1151,Z1151⟩,⟨(R u104 Z2013 104),(R (R Z5775 u106 106) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2857 u120 120),Z6735,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z660,(R Z4355 u120 120),Z7448,Z660⟩,⟨Z1347,Z5311,Z1347,Z1347⟩,⟨Z2274,Z5990,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3443,Z7051,(R u68 Z162 68)⟩,⟨(R u65 Z851 65),(R (R (R Z4800 u32 32) u78 78) u96 96),Z7774,(R u65 Z851 65)⟩,⟨Z1570,(R (R Z5520 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u104 Z2498 104),(R Z6282 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z358 u40 40),Z3635,(R Z7170 u111 111),(R Z358 u40 40)⟩,⟨(R u53 Z1032 53),(R (R Z4953 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1839 u40 40),(R (R Z5642 u32 32) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u53 Z2727 53),(R Z6522 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3840,Z7339,(R u4 Z551 4)⟩,⟨Z1174,(R (R Z5124 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6760,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z706,(R (R (R Z4454 u32 32) u96 96) u120 120),Z7484,Z706⟩,⟨(R Z1393 u123 123),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2316,Z6054,Z2316,Z2316⟩,⟨(R Z3206 u128 128),Z6897,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3275 64),Z6928,(R u1 Z18 1)⟩,⟨Z729,Z4592,(R Z7630 u111 111),Z729⟩,⟨Z1450,(R (R Z5399 u90 90) u120 120),Z1450,Z1450⟩,⟨Z2361,Z6125,Z2361,Z2361⟩⟩,⟨⟨(R u65 Z206 65),Z3500,Z7080,(R u65 Z206 65)⟩,⟨(R Z915 u90 90),(R Z4851 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1604 u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2606,Z6354,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z418 65),Z3715,(R Z7212 u111 111),(R u65 Z418 65)⟩,⟨Z1098,Z5004,Z1098,Z1098⟩,⟨(R u117 Z1911 117),(R Z5721 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),(R Z6618 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z603,Z3890,Z7390,Z603⟩,⟨(R Z1231 u120 120),Z5233,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2198,(R Z5843 u120 120),Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z6789,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,Z6975,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z756 u111 111),(R Z4696 u120 120),(R Z7670 u111 111),(R Z756 u111 111)⟩,⟨Z1497,(R (R Z5438 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2410,Z6170,Z2410,Z2410⟩⟩,⟨⟨(R u102 Z264 102),Z3548,Z7111,(R u102 Z264 102)⟩,⟨Z964,(R Z4874 u78 78),Z964,Z964⟩,⟨(R Z1738 u38 38),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2663 u123 123),Z6422,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z466,Z3741,Z7261,Z466⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨(R u102 Z1970 102),Z5752,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4127 u90 90),Z7427,(R Z646 u78 78)⟩,⟨Z1299,Z5266,Z1299,Z1299⟩,⟨Z2243,Z5903,Z2243,Z2243⟩,⟨(R u64 Z3070 64),(R Z6826 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3413,(R Z7031 u111 111),(R u4 Z144 4)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4767 u78 78),(R Z7730 u111 111),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5501,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u64 Z2457 64),Z6238,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z328,Z3593,Z7135,Z328⟩,⟨(R u68 Z999 68),(R (R Z4898 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,(R (R Z5630 u32 32) u96 96),Z1813,Z1813⟩,⟨(R Z2713 u120 120),(R Z6484 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z529,Z3803,Z7300,Z529⟩,⟨Z1157,(R (R Z5060 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5785 u106 106) u120 120),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u64 Z2877 64),Z6739,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z664,(R (R Z4426 u32 32) u96 96),Z7457,Z664⟩,⟨Z1361,(R Z5322 u90 90),Z1361,Z1361⟩,⟨Z2285,Z6014,Z2285,Z2285⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6867,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3456,Z7057,(R u68 Z166 68)⟩,⟨Z869,(R (R Z4816 u78 78) u106 106),(R Z7812 u111 111),Z869⟩,⟨(R Z1574 u32 32),Z5541,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6298,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3642,Z7179,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u117 Z1056 117),Z4973,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6542,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3866,(R Z7350 u111 111),(R u4 Z560 4)⟩,⟨Z1178,Z5158,Z1178,Z1178⟩,⟨(R Z2131 u106 106),(R Z5807 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z6766,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z710,(R (R Z4460 u32 32) u96 96),Z7510,Z710⟩,⟨Z1398,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1398,Z1398⟩,⟨Z2321,Z6066,Z2321,Z2321⟩,⟨Z3211,Z6902,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R Z3287 u32 32) 64),Z6935,(R u65 Z23 65)⟩,⟨Z734,Z4604,Z7644,Z734⟩,⟨Z1472,(R (R Z5414 u90 90) u120 120),Z1472,Z1472⟩,⟨Z2377,Z6133,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z213 65),Z3506,Z7087,(R u65 Z213 65)⟩,⟨Z930,(R Z4858 u78 78),Z930,Z930⟩,⟨Z1680,(R (R Z5602 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2611,Z6370,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z427 65),Z3721,Z7228,(R u65 Z427 65)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5725,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u53 Z2762 53),Z6638,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z619,(R Z3994 u78 78),Z7399,Z619⟩,⟨Z1235,(R (R Z5239 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2210,Z5852,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z6795,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,Z6982,(R u68 (R u65 Z63 65) 68)⟩,⟨Z765,(R (R Z4735 u78 78) u90 90),Z7693,Z765⟩,⟨Z1505,(R (R Z5442 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2414,Z6187,Z2414,Z2414⟩⟩,⟨⟨Z289,Z3568,Z7116,Z289⟩,⟨Z969,(R (R Z4879 u78 78) u120 120),Z969,Z969⟩,⟨Z1768,(R (R Z5618 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3763,Z7276,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨Z1995,(R Z5761 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2821 53),Z6719,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4204 u32 32) u96 96),Z7434,(R Z650 u78 78)⟩,⟨Z1305,(R Z5281 u120 120),Z1305,Z1305⟩,⟨Z2248,Z5958,Z2248,Z2248⟩,⟨Z3093,(R Z6836 u111 111),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3420,Z7038,(R u4 Z153 4)⟩,⟨(R u1 Z814 1),(R (R (R Z4789 u78 78) u90 90) u106 106),Z7744,(R u1 Z814 1)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2464 64),Z6253,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z333,Z3609,Z7150,Z333⟩,⟨(R u68 Z1008 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1817,Z1817⟩,⟨(R Z2717 u120 120),Z6498,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z538,Z3809,Z7305,Z538⟩,⟨Z1162,(R (R Z5102 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5789,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u57 Z2920 57),(R Z6745 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z668,(R (R Z4440 u32 32) u96 96),Z7466,Z668⟩,⟨Z1370,(R Z5331 u90 90),Z1370,Z1370⟩,⟨(R Z2291 u106 106),Z6022,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,(R Z6881 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3467,Z7063,(R u68 Z170 68)⟩,⟨Z879,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z7828,Z879⟩,⟨Z1592,(R Z5555 u120 120),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6310,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3649,(R Z7185 u111 111),(R u68 Z377 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5650 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2738 117),(R Z6557 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3875,(R Z7359 u111 111),(R u68 Z574 68)⟩,⟨Z1182,(R Z5189 u120 120),Z1182,Z1182⟩,⟨Z2149,(R Z5813 u120 120),Z2149,Z2149⟩,⟨(R u121 Z2944 121),Z6770,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z714,(R (R Z4466 u32 32) u96 96),(R Z7528 u111 111),Z714⟩,⟨Z1418,(R Z5371 u90 90),Z1418,Z1418⟩,⟨(R Z2344 u111 111),(R Z6090 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3237,Z6908,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3263 u111 111) u123 123),(R Z6914 u111 111),(R u1 Z9 1)⟩,⟨Z719,(R Z4539 u120 120),Z7568,Z719⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5382 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2349,Z6110,Z2349,Z2349⟩⟩,⟨⟨Z175,Z3486,Z7070,Z175⟩,⟨Z890,(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z7849 u111 111),Z890⟩,⟨Z1597,(R Z5568 u120 120),Z1597,Z1597⟩,⟨Z2581,Z6330,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z392 1),Z3684,Z7193,(R u1 Z392 1)⟩,⟨Z1076,(R (R Z4986 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R Z5712 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),Z6582,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3880,(R Z7374 u111 111),(R u68 Z586 68)⟩,⟨(R Z1204 u32 32),(R Z5207 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2160,Z5822,Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z6777,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,Z6942,(R u65 Z29 65)⟩,⟨Z743,Z4652,Z7650,Z743⟩,⟨Z1478,Z5428,Z1478,Z1478⟩,⟨Z2403,Z6150,Z2403,Z2403⟩⟩,⟨⟨Z228,Z3539,Z7095,Z228⟩,⟨Z942,(R (R Z4863 u78 78) u106 106),Z942,Z942⟩,⟨(R u65 Z1703 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z6390 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z440,Z3729,Z7243,Z440⟩,⟨Z1116,Z5022,Z1116,Z1116⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5734 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u117 Z2788 117),Z6674,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z637,(R (R Z4010 u78 78) u106 106),Z7409,Z637⟩,⟨(R u121 Z1274 121),(R (R Z5244 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5860,Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z6808,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3382,Z7005,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z782 u32 32),(R Z4742 u78 78),Z7710,(R Z782 u32 32)⟩,⟨Z1510,Z5480,Z1510,Z1510⟩,⟨Z2419,Z6218,Z2419,Z2419⟩⟩,⟨⟨Z304,Z3577,(R Z7125 u111 111),Z304⟩,⟨(R u4 Z980 4),(R Z4889 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R (R Z5623 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2677,Z6456,Z2677,Z2677⟩⟩,⟨⟨Z517,Z3786,Z7293,Z517⟩,⟨Z1146,Z5042,Z1146,Z1146⟩,⟨(R u104 Z2007 104),(R Z5772 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2846 117),Z6731,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z657,(R Z4286 u90 90),Z7442,Z657⟩,⟨Z1341,(R Z5294 u120 120),Z1341,Z1341⟩,⟨Z2267,Z5978,Z2267,Z2267⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z6845 u111 111),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3428,Z7046,(R u4 Z158 4)⟩,⟨(R u65 Z843 65),(R (R (R Z4795 u78 78) u90 90) u120 120),(R Z7760 u111 111),(R u65 Z843 65)⟩,⟨Z1567,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1567,Z1567⟩,⟨(R u104 Z2491 104),Z6266,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u4 Z345 4),Z3621,Z7165,(R u4 Z345 4)⟩,⟨(R u68 Z1016 68),(R Z4943 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6517,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z545,Z3835,(R Z7329 u111 111),Z545⟩,⟨Z1169,(R (R Z5120 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u57 Z2089 57),Z5796,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6754,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z675,(R (R Z4450 u32 32) u96 96),(R Z7480 u111 111),Z675⟩,⟨(R Z1389 u123 123),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,⟨Z3203,Z6889,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3269 64),Z6922,(R u1 Z15 1)⟩,⟨Z723,(R Z4562 u106 106),Z7593,Z723⟩,⟨(R Z1445 u96 96),(R Z5389 u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2355,Z6122,Z2355,Z2355⟩⟩,⟨⟨(R u1 Z182 1),Z3495,Z7077,(R u1 Z182 1)⟩,⟨(R Z911 u90 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1601 u96 96),(R Z5583 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2600,(R Z6340 u111 111),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z401 1),Z3710,Z7198,(R u1 Z401 1)⟩,⟨Z1088,(R (R Z4990 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5717,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3884,Z7381,(R u68 Z592 68)⟩,⟨Z1211,(R (R Z5222 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2194,Z5837,Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z6783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R Z6968 u111 111),(R u65 Z33 65)⟩,⟨(R Z753 u111 111),Z4674,Z7660,(R Z753 u111 111)⟩,⟨Z1487,(R (R Z5434 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2407,(R Z6158 u111 111),Z2407,Z2407⟩⟩,⟨⟨(R Z251 u38 38),Z3545,Z7108,(R Z251 u38 38)⟩,⟨Z956,(R Z4868 u78 78),Z956,Z956⟩,⟨(R Z1734 u38 38),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z6410,Z2658,Z2658⟩⟩,⟨⟨Z461,Z3737,Z7252,Z461⟩,⟨Z1121,Z5027,Z1121,Z1121⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5746,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u53 Z2808 53),(R Z6692 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z641,(R (R Z4072 u32 32) u96 96),Z7419,Z641⟩,⟨(R u121 Z1280 121),Z5259,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5868,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u64 Z3059 64),Z6821,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3390,(R Z7019 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z793,(R Z4750 u78 78),(R Z7724 u111 111),Z793⟩,⟨Z1520,Z5496,Z1520,Z1520⟩,⟨Z2424,Z6228,Z2424,Z2424⟩⟩,⟨⟨Z321,Z3586,Z7132,Z321⟩,⟨(R u4 Z987 4),(R Z4895 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,(R (R Z5627 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2694,Z6474,Z2694,Z2694⟩⟩,⟨⟨Z523,Z3792,Z7297,Z523⟩,⟨Z1153,Z5054,Z1153,Z1153⟩,⟨Z2016,(R Z5776 u106 106),Z2016,Z2016⟩,⟨(R u64 Z2864 64),Z6736,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z661,(R (R Z4370 u32 32) u96 96),Z7449,Z661⟩,⟨Z1349,Z5312,Z1349,Z1349⟩,⟨Z2275,Z5994,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6859,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3445,Z7053,(R u68 Z163 68)⟩,⟨(R u65 Z854 65),(R (R Z4809 u78 78) u120 120),Z7780,(R u65 Z854 65)⟩,⟨Z1571,(R Z5532 u106 106),Z1571,Z1571⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6284 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3637,Z7173,(R u68 Z361 68)⟩,⟨(R u53 Z1036 53),Z4961,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3841,(R Z7340 u111 111),(R u4 Z554 4)⟩,⟨Z1175,(R (R Z5125 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z6761 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z707,(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z7486 u111 111),Z707⟩,⟨Z1394,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨Z2318,Z6056,Z2318,Z2318⟩,⟨(R Z3207 u128 128),(R Z6898 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),(R Z6929 u111 111),(R u65 Z20 65)⟩,⟨Z731,Z4593,Z7633,Z731⟩,⟨Z1469,(R Z5402 u90 90),Z1469,Z1469⟩,⟨Z2364,Z6126,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z207 65),Z3501,Z7083,(R u65 Z207 65)⟩,⟨(R Z916 u90 90),(R Z4852 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5599 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6358,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z421 65),Z3716,Z7213,(R u65 Z421 65)⟩,⟨Z1100,Z5005,Z1100,Z1100⟩,⟨(R u117 Z1913 117),Z5722,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z6622,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z606,Z3891,(R Z7392 u111 111),Z606⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5236 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2204,Z5845,Z2204,Z2204⟩,⟨(R u121 Z2977 121),(R Z6790 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,Z6978,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z757 u111 111),(R Z4716 u120 120),Z7671,(R Z757 u111 111)⟩,⟨Z1498,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1498,Z1498⟩,⟨Z2411,Z6178,Z2411,Z2411⟩⟩,⟨⟨(R u102 Z270 102),Z3550,Z7113,(R u102 Z270 102)⟩,⟨Z966,(R Z4875 u78 78),Z966,Z966⟩,⟨(R u102 Z1744 102),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2665 u123 123),Z6430,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3754,(R Z7262 u111 111),(R (R Z487 u78 78) u90 90)⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨(R u102 Z1975 102),(R Z5758 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2818 53),Z6714,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4138 u32 32) u96 96),Z7430,(R Z647 u78 78)⟩,⟨Z1300,(R Z5268 u106 106),Z1300,Z1300⟩,⟨Z2244,Z5915,Z2244,Z2244⟩,⟨(R u64 Z3071 64),Z6827,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3415,Z7032,(R u4 Z146 4)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4771 u32 32) u78 78) u96 96),Z7737,(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5505 u120 120),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2458,Z6242,Z2458,Z2458⟩⟩,⟨⟨Z329,Z3594,Z7141,Z329⟩,⟨(R u68 Z1002 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R (R Z5631 u32 32) u96 96),Z1814,Z1814⟩,⟨(R Z2714 u120 120),Z6486,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z531,Z3805,Z7302,Z531⟩,⟨Z1158,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5786 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2882 u40 40),Z6740,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z665,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7458 u111 111),Z665⟩,⟨Z1363,(R (R Z5323 u90 90) u120 120),Z1363,Z1363⟩,⟨Z2287,Z6016,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6874,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3458,Z7058,(R u68 Z167 68)⟩,⟨Z871,(R Z4819 u78 78),Z7813,Z871⟩,⟨(R Z1576 u32 32),(R Z5542 u106 106),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6302,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3644,Z7180,(R u68 Z371 68)⟩,⟨(R u117 Z1058 117),Z4977,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2735 53),Z6549,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3868,Z7351,(R u4 Z561 4)⟩,⟨Z1179,(R Z5161 u120 120),Z1179,Z1179⟩,⟨Z2141,Z5809,Z2141,Z2141⟩,⟨(R u121 Z2941 121),Z6767,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z711,(R (R Z4462 u32 32) u96 96),Z7512,Z711⟩,⟨Z1409,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1409,Z1409⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨(R u64 Z3216 64),Z6905,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z6936,(R u65 Z24 65)⟩,⟨Z736,(R Z4608 u120 120),Z7645,Z736⟩,⟨Z1473,(R Z5416 u90 90),Z1473,Z1473⟩,⟨(R u102 Z2382 102),Z6134,(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨(R u65 Z214 65),Z3527,Z7090,(R u65 Z214 65)⟩,⟨Z935,(R (R Z4859 u78 78) u106 106),Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R Z5603 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3722,Z7230,(R u65 Z428 65)⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5728 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u117 Z2784 117),(R Z6642 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z620,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7401,Z620⟩,⟨(R u57 Z1239 57),(R (R Z5240 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨(R u57 Z3003 57),Z6796,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,(R Z6989 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z767,(R Z4737 u78 78),(R Z7694 u111 111),Z767⟩,⟨Z1506,(R Z5454 u106 106),Z1506,Z1506⟩,⟨Z2415,Z6194,Z2415,Z2415⟩⟩,⟨⟨Z290,Z3570,Z7118,Z290⟩,⟨Z970,(R Z4881 u78 78),Z970,Z970⟩,⟨Z1770,(R (R Z5619 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2669,Z6450,Z2669,Z2669⟩⟩,⟨⟨Z493,Z3775,(R Z7284 u111 111),Z493⟩,⟨Z1134,Z5035,Z1134,Z1134⟩,⟨(R Z1998 u40 40),(R Z5765 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2822 53),Z6721,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z653,Z4226,Z7435,Z653⟩,⟨Z1310,Z5282,Z1310,Z1310⟩,⟨Z2254,Z5962,Z2254,Z2254⟩,⟨Z3094,Z6837,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3422,Z7041,(R u4 Z154 4)⟩,⟨(R u1 Z823 1),(R (R Z4791 u78 78) u90 90),Z7749,(R u1 Z823 1)⟩,⟨Z1553,(R (R Z5512 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u64 Z2466 64),Z6254,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z334,Z3610,Z7154,Z334⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5635 u32 32) u96 96),Z1818,Z1818⟩,⟨(R Z2718 u120 120),Z6502,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z540,Z3823,Z7316,Z540⟩,⟨Z1163,(R (R Z5116 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5792 u120 120),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z2921 57),Z6746,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z669,(R (R Z4442 u32 32) u96 96),Z7470,Z669⟩,⟨Z1372,(R (R Z5336 u90 90) u120 120),Z1372,Z1372⟩,⟨(R Z2292 u106 106),Z6030,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3171 64),Z6884,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3469,Z7064,(R u68 Z171 68)⟩,⟨Z882,(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z7830 u111 111),Z882⟩,⟨Z1593,Z5557,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6312,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3651,Z7186,(R u104 (R u68 Z378 68) 104)⟩,⟨(R u117 Z1065 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5651 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2740 117),(R Z6558 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3876,Z7360,(R u68 Z577 68)⟩,⟨Z1186,Z5191,Z1186,Z1186⟩,⟨Z2151,Z5815,Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u123 123),Z6772,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z715,(R (R Z4467 u32 32) u96 96),(R Z7558 u111 111),Z715⟩,⟨(R Z1419 u32 32),(R Z5372 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2345 u111 111),(R Z6092 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z6909,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37857 ok37857)
