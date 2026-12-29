import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31032 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211217) (lf 3589) (lf 3589)) (node (lf 84643) (lf 14594341644352) (lf 84643) (lf 84643)) (node (lf 8740697631) (lf 7895068232945722) (lf 8740697631) (lf 8740697631)) (node (lf 128715) (lf 12941583743014) (lf 128715) (lf 128715))) (node (node (lf 38081159) (lf 207161) (lf 38081159) (lf 38081159)) (node (lf 12804953031818) (lf 6768200607888400) (lf 12804953031818) (lf 12804953031818)) (node (lf 8036632260609156) (lf 31730778220) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64344805) (lf 7330466055086116) (lf 64344805) (lf 64344805))) (node (node (lf 21647138441) (lf 199017) (lf 21647138441) (lf 21647138441)) (node (lf 90769) (lf 7473126079240216) (lf 90769) (lf 90769)) (node (lf 8318658068976836) (lf 12665894236168) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28613165) (lf 8316454725253168) (lf 28613165) (lf 28613165))) (node (node (lf 7612489329617032) (lf 17068642594840) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 21449081646104) (lf 8738529217639468) (lf 21449081646104) (lf 21449081646104)) (node (lf 32940337861) (lf 8314800894396430) (lf 32940337861) (lf 32940337861)) (lf 126647))) (node (node (node (lf 75403) (lf 217369) (lf 75403) (lf 75403)) (node (lf 13838868007) (lf 14595952257100) (lf 13838868007) (lf 13838868007)) (node (lf 50165431) (lf 7473268886903872) (lf 50165431) (lf 50165431)) (node (lf 113357) (lf 16378094476330) (lf 113357) (lf 113357))) (node (node (lf 40705675) (lf 202053) (lf 40705675) (lf 40705675)) (node (lf 10562741395806762) (lf 7473125005498384) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 9816541705) (lf 14527771484202) (lf 9816541705) (lf 9816541705)) (node (lf 62771943) (lf 8601226628356132) (lf 62771943) (lf 62771943))) (node (node (lf 47000211) (lf 209269) (lf 47000211) (lf 47000211)) (node (lf 49640115) (lf 13215362735134) (lf 49640115) (lf 49640115)) (node (lf 16383207117966) (lf 6485625043702792) (lf 16383207117966) (lf 16383207117966)) (node (lf 122575) (lf 7331843665856572) (lf 122575) (lf 122575))) (node (node (lf 79509) (lf 13217241782307) (lf 79509) (lf 79509)) (node (lf 94873) (lf 7895890987624492) (lf 94873) (lf 94873)) (node (lf 111303) (lf 6908800389902350) (lf 111303) (lf 111303)) (lf 17143959761080))) (node (node (node (lf 51712645) (lf 200999) (lf 51712645) (lf 51712645)) (node (lf 46485129) (lf 6765864145661968) (lf 46485129) (lf 46485129)) (node (lf 25954187937) (lf 7895895282591820) (lf 25954187937) (lf 25954187937)) (node (lf 54887) (lf 16241729263666) (lf 54887) (lf 54887))) (node (node (lf 4165213707) (lf 216399) (lf 4165213707) (lf 4165213707)) (node (lf 6589009423) (lf 6767239608948760) (lf 6589009423) (lf 6589009423)) (node (lf 31327621769) (lf 16246164740152) (lf 31327621769) (lf 31327621769)) (node (lf 119527) (lf 6697148158074922) (lf 119527) (lf 119527))) (node (node (lf 55915157) (lf 203137) (lf 55915157) (lf 55915157)) (node (lf 64322197) (lf 7191377027829790) (lf 64322197) (lf 64322197)) (node (lf 11828556983734288) (lf 6909074462504968) (lf 11828556983734288) (lf 11828556983734288)) (lf 31736307888)) (node (node (lf 5155429569463331854) (lf 25812566062) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25416263339) (lf 15418957791278) (lf 25416263339) (lf 25416263339)) (node (lf 31769177) (lf 12116141563924) (lf 31769177) (lf 31769177)) (lf 13378460767533116))) (node (node (node (lf 43851399) (lf 198961) (lf 43851399) (lf 43851399)) (node (lf 15967660887204) (lf 7259819748120592) (lf 15967660887204) (lf 15967660887204)) (node (lf 102083) (lf 14523469160462) (lf 102083) (lf 102083)) (node (lf 124611) (lf 15970877886544) (lf 124611) (lf 124611))) (node (node (lf 14177456430730) (lf 218455) (lf 14177456430730) (lf 14177456430730)) (node (lf 5444222897855681550) (lf 7049676660438040) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 10891859525) (lf 16799283079276) (lf 10891859525) (lf 10891859525)) (node (lf 28628523) (lf 8316591358901290) (lf 28628523) (lf 28628523))) (node (node (lf 48053911) (lf 14594739316752) (lf 48053911) (lf 48053911)) (node (lf 25684176535) (lf 14179318127660) (lf 25684176535) (lf 25684176535)) (node (lf 59089553) (lf 11291506264078) (lf 59089553) (lf 59089553)) (lf 64349909)) (node (node (lf 25946308249) (lf 13426116558906) (lf 25946308249) (lf 25946308249)) (node (lf 17070651) (lf 7472305472045110) (lf 17070651) (lf 17070651)) (node (lf 48733) (lf 11429486808100) (lf 48733) (lf 48733)) (lf 199939)))) (node (node (node (node (lf 9739) (lf 218385) (lf 9739) (lf 9739)) (node (lf 84517) (lf 15418957792832) (lf 84517) (lf 84517)) (node (lf 8471211567) (lf 8739905486232634) (lf 8471211567) (lf 8471211567)) (node (lf 113245) (lf 15965240741926) (lf 113245) (lf 113245))) (node (node (lf 38081157) (lf 220475) (lf 38081157) (lf 38081157)) (node (lf 16105366963338) (lf 8738525459543056) (lf 16105366963338) (lf 16105366963338)) (node (lf 27041351) (lf 14525085546532) (lf 27041351) (lf 27041351)) (node (lf 62245573) (lf 8175440747327524) (lf 62245573) (lf 62245573))) (node (node (lf 42279561) (lf 207209) (lf 42279561) (lf 42279561)) (node (lf 15450533427) (lf 8740313239693336) (lf 15450533427) (lf 15450533427)) (node (lf 6020685853485732934) (lf 14315161690120) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62245581) (lf 7331293373167672) (lf 62245581) (lf 62245581))) (node (node (lf 15482395) (lf 13425303909406) (lf 15482395) (lf 15482395)) (node (lf 50688695) (lf 7472304129867820) (lf 50688695) (lf 50688695)) (node (lf 7755433910044820) (lf 6204150870201358) (lf 7755433910044820) (lf 7755433910044820)) (lf 31780409))) (node (node (node (lf 99987) (lf 213279) (lf 99987) (lf 99987)) (node (lf 10351220965000198) (lf 14596229081166) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 98881) (lf 8740318608402496) (lf 98881) (lf 98881)) (node (lf 115297) (lf 12942925920304) (lf 115297) (lf 115297))) (node (node (lf 53302923) (lf 206151) (lf 53302923) (lf 53302923)) (node (lf 31855040165) (lf 8739899849088016) (lf 31855040165) (lf 31855040165)) (node (lf 14112033289) (lf 16795916888106) (lf 14112033289) (lf 14112033289)) (node (lf 60657319) (lf 6697147621204006) (lf 60657319) (lf 60657319))) (node (node (lf 11415071251) (lf 214393) (lf 11415071251) (lf 11415071251)) (node (lf 64322227) (lf 6767927609027614) (lf 64322227) (lf 64322227)) (node (lf 10892384841) (lf 7330049980126216) (lf 10892384841) (lf 10892384841)) (node (lf 62771921) (lf 8177093236006972) (lf 62771921) (lf 62771921))) (node (node (lf 96929) (lf 13767023562796) (lf 96929) (lf 96929)) (node (lf 33470902937) (lf 13218583964718) (lf 33470902937) (lf 33470902937)) (node (lf 126675) (lf 6909075267811342) (lf 126675) (lf 126675)) (lf 128747))) (node (node (node (lf 51718789) (lf 208167) (lf 51718789) (lf 51718789)) (node (lf 61165193) (lf 7469551592681488) (lf 61165193) (lf 61165193)) (node (lf 25953657505) (lf 8741145121177678) (lf 25953657505) (lf 25953657505)) (node (lf 118501) (lf 15967656661048) (lf 118501) (lf 118501))) (node (node (lf 6316368399) (lf 203089) (lf 6316368399) (lf 6316368399)) (node (lf 14911036943) (lf 7893139524179992) (lf 14911036943) (lf 14911036943)) (node (lf 8177644761352328) (lf 15968178841148) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65393381) (lf 6626916852327466) (lf 65393381) (lf 65393381))) (node (node (lf 77335) (lf 13421542128656) (lf 77335) (lf 77335)) (node (lf 16792833582228) (lf 7473126884546590) (lf 16792833582228) (lf 16792833582228)) (node (lf 54894281) (lf 8386818101245960) (lf 54894281) (lf 54894281)) (lf 64875251)) (node (node (lf 25677346447) (lf 27691621422) (lf 25677346447) (lf 25677346447)) (node (lf 33738815155) (lf 17069305270318) (lf 33738815155) (lf 33738815155)) (node (lf 31765017) (lf 14315164835860) (lf 31765017) (lf 31765017)) (lf 65662190))) (node (node (node (lf 6977933276680327) (lf 208177) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15967660886152) (lf 12526286298128) (lf 15967660886152) (lf 15967660886152)) (node (lf 11427678725) (lf 14522665423892) (lf 11427678725) (lf 11427678725)) (node (lf 117349) (lf 16799269709932) (lf 117349) (lf 117349))) (node (node (lf 6581132809) (lf 221531) (lf 6581132809) (lf 6581132809)) (node (lf 8737021457) (lf 7894101596861464) (lf 8737021457) (lf 8737021457)) (node (lf 11687544482993220) (lf 6202225919532040) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62248651) (lf 8600952555753514) (lf 62248651) (lf 62248651))) (node (node (lf 3361483273) (lf 13421544225816) (lf 3361483273) (lf 3361483273)) (node (lf 24608853655) (lf 6556823253969964) (lf 24608853655) (lf 24608853655)) (node (lf 58963) (lf 12665895809038) (lf 58963) (lf 58963)) (lf 64342741)) (node (node (lf 50676377) (lf 14594750326842) (lf 50676377) (lf 50676377)) (node (lf 50690747) (lf 8739492632498230) (lf 50690747) (lf 50690747)) (node (lf 42571) (lf 12666437398564) (lf 42571) (lf 42571)) (lf 206083)))) (node (node (node (node (lf 71301) (lf 199957) (lf 71301) (lf 71301)) (node (lf 20079518696452) (lf 14045667956808) (lf 20079518696452) (lf 20079518696452)) (node (lf 11193036841708590) (lf 7261750335934528) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 24422989) (lf 12254925841450) (lf 24422989) (lf 24422989))) (node (node (lf 52769417) (lf 209815) (lf 52769417) (lf 52769417)) (node (lf 14642600491) (lf 7472300371771408) (lf 14642600491) (lf 14642600491)) (node (lf 60658375) (lf 14525086070822) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 7331290688813092) (lf 60132005) (lf 60132005))) (node (node (lf 54870673) (lf 197999) (lf 54870673) (lf 54870673)) (node (lf 10774259140674578) (lf 7048715393062942) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6020685853350202382) (lf 5992631513925640) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 8597930777802808) (lf 122479) (lf 122479))) (node (node (lf 79499) (lf 14044987168798) (lf 79499) (lf 79499)) (node (lf 50688695) (lf 7261747651579948) (lf 50688695) (lf 50688695)) (node (lf 48729) (lf 6486038165872654) (lf 48729) (lf 48729)) (lf 16271069753))) (node (node (node (lf 9703941) (lf 220447) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 17070935568468) (lf 60649127) (lf 60649127)) (node (lf 17071673) (lf 8739769926326344) (lf 17071673) (lf 17071673)) (node (lf 30255981217) (lf 15966582919216) (lf 30255981217) (lf 30255981217))) (node (node (lf 74373) (lf 216393) (lf 74373) (lf 74373)) (node (lf 62218925) (lf 6062590089247768) (lf 62218925) (lf 62218925)) (node (lf 5912387943877872648) (lf 14526162438192) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674634408839240) (lf 6909078489036838) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 18977855382532) (lf 199555) (lf 18977855382532) (lf 18977855382532)) (node (lf 49640101) (lf 7894102402167838) (lf 49640101) (lf 49640101)) (node (lf 10892382737) (lf 6486037360566280) (lf 10892382737) (lf 10892382737)) (node (lf 62247601) (lf 8389848737566780) (lf 62247601) (lf 62247601))) (node (node (lf 113301) (lf 15416273426467) (lf 113301) (lf 113301)) (node (lf 8471737899) (lf 13219120837678) (lf 8471737899) (lf 8471737899)) (node (lf 126615) (lf 8386818906552334) (lf 126615) (lf 126615)) (lf 63085))) (node (node (node (lf 10228231) (lf 208171) (lf 10228231) (lf 10228231)) (node (lf 48581257) (lf 6766276462525456) (lf 48581257) (lf 48581257)) (node (lf 13288409755808) (lf 14523467587592) (lf 13288409755808) (lf 13288409755808)) (node (lf 117411) (lf 14318926078012) (lf 117411) (lf 117411))) (node (node (lf 10611334663) (lf 214357) (lf 10611334663) (lf 10611334663)) (node (lf 8468059663) (lf 15413589072920) (lf 8468059663) (lf 8468059663)) (node (lf 20748875) (lf 16383604743228) (lf 20748875) (lf 20748875)) (node (lf 65393381) (lf 8597654020845610) (lf 65393381) (lf 65393381))) (node (node (lf 14433815) (lf 26210229264) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 7895889108576286) (lf 93751) (lf 93751)) (node (lf 30253882057) (lf 8598474091169800) (lf 30253882057) (lf 30253882057)) (lf 64874163)) (node (node (lf 13078217176206) (lf 33328787502) (lf 13078217176206) (lf 13078217176206)) (node (lf 33737762475) (lf 17070915889198) (lf 33737762475) (lf 33737762475)) (node (lf 56994457) (lf 6204151675507732) (lf 56994457) (lf 56994457)) (lf 33619041470))) (node (node (node (lf 9804452359) (lf 205107) (lf 9804452359) (lf 9804452359)) (node (lf 14376787499) (lf 14175560031248) (lf 14376787499) (lf 14376787499)) (node (lf 5840189336935760900) (lf 16795911120916) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576869) (lf 6626366291203108) (lf 27576869) (lf 27576869))) (node (node (lf 18702439554056) (lf 215393) (lf 18702439554056) (lf 18702439554056)) (node (lf 20897309677584) (lf 7261195211407384) (lf 20897309677584) (lf 20897309677584)) (node (lf 54893259) (lf 7328125834763272) (lf 54893259) (lf 54893259)) (node (lf 62772907) (lf 6697698719199280) (lf 62772907) (lf 62772907))) (node (node (lf 5047131659050690568) (lf 12803740038168) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668024526163094) (lf 7893829403307052) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 124627) (lf 14315163262990) (lf 124627) (lf 124627)) (lf 31254071)) (node (node (lf 59081377) (lf 17068651507770) (lf 59081377) (lf 59081377)) (node (lf 96955) (lf 8741141899952182) (lf 96955) (lf 96955)) (node (lf 6237280849675981850) (lf 14315704852516) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220075)))) (node (node (node (node (lf 71303) (lf 208149) (lf 71303) (lf 71303)) (node (lf 117413) (lf 15420049113160) (lf 117413) (lf 117413)) (node (lf 50691771) (lf 7262025213843520) (lf 50691771) (lf 50691771)) (node (lf 59095757) (lf 13491876431914) (lf 59095757) (lf 59095757))) (node (node (lf 73355) (lf 217409) (lf 73355) (lf 73355)) (node (lf 8200149541) (lf 7261743893483536) (lf 8200149541) (lf 8200149541)) (node (lf 8106588688450694) (lf 14523744937002) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31248999) (lf 8597928093448228) (lf 31248999) (lf 31248999))) (node (node (lf 13380115) (lf 218023) (lf 13380115) (lf 13380115)) (node (lf 63794867) (lf 7893140329486366) (lf 63794867) (lf 63794867)) (node (lf 32132931215) (lf 8314800089090056) (lf 32132931215) (lf 32132931215)) (node (lf 122603) (lf 8601229312710712) (lf 122603) (lf 122603))) (node (node (lf 49102491) (lf 17068644167710) (lf 49102491) (lf 49102491)) (node (lf 33468804761) (lf 8739766168229932) (lf 33468804761) (lf 33468804761)) (node (lf 42519) (lf 6626913094231054) (lf 42519) (lf 42519)) (lf 17144231350456))) (node (node (node (lf 18106885) (lf 204069) (lf 18106885) (lf 18106885)) (node (lf 48582309) (lf 6062176698642448) (lf 48582309) (lf 48582309)) (node (lf 17070641) (lf 8741144315871304) (lf 17070641) (lf 17070641)) (node (lf 30256767136) (lf 12668316446770) (lf 30256767136) (lf 30256767136))) (node (node (lf 105093) (lf 218445) (lf 105093) (lf 105093)) (node (lf 8468586027) (lf 8736602387921944) (lf 8468586027) (lf 8468586027)) (node (lf 31327621829) (lf 16795918460976) (lf 31327621829) (lf 31327621829)) (node (lf 24755145329736) (lf 8386822127777830) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 55913107) (lf 213919) (lf 55913107) (lf 55913107)) (node (lf 64320165) (lf 7261196016713758) (lf 64320165) (lf 64320165)) (node (lf 13040392721) (lf 8315624722817032) (lf 13040392721) (lf 13040392721)) (node (lf 32005804208) (lf 8319481066606660) (lf 32005804208) (lf 32005804208))) (node (node (lf 10069194215795726) (lf 17065558470700) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5660817894048293930) (lf 13769684058158) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 23374409) (lf 7331837491841038) (lf 23374409) (lf 23374409)) (lf 55901))) (node (node (node (lf 39654023) (lf 219437) (lf 39654023) (lf 39654023)) (node (lf 61174449) (lf 6415394811697168) (lf 61174449) (lf 61174449)) (node (lf 99907) (lf 16246152157192) (lf 99907) (lf 99907)) (node (lf 118435) (lf 16792827258940) (lf 118435) (lf 118435))) (node (node (lf 27824824975) (lf 210263) (lf 27824824975) (lf 27824824975)) (node (lf 14914706983) (lf 7049401782529048) (lf 14914706983) (lf 14914706983)) (node (lf 61710027) (lf 16246171031632) (lf 61710027) (lf 61710027)) (node (lf 119497) (lf 8175716430542890) (lf 119497) (lf 119497))) (node (node (lf 48050839) (lf 13770105589776) (lf 48050839) (lf 48050839)) (node (lf 8470687255) (lf 12804923350060) (lf 8470687255) (lf 8470687255)) (node (lf 54893201) (lf 8599298724896776) (lf 54893201) (lf 54893201)) (lf 31779413)) (node (node (lf 42286737) (lf 14182432414774) (lf 42286737) (lf 42286737)) (node (lf 8809175004828826) (lf 8738530559816758) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 65385161) (lf 6626776460582932) (lf 65385161) (lf 65385161)) (lf 31769153))) (node (node (node (lf 9293624183622660) (lf 219447) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 5372023466279846922) (lf 6767925729979408) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 30791801541) (lf 28366159920) (lf 30791801541) (lf 30791801541)) (node (lf 30722629) (lf 8315216164049956) (lf 30722629) (lf 30722629))) (node (node (lf 38084233) (lf 197987) (lf 38084233) (lf 38084233)) (node (lf 90797) (lf 7191376222523416) (lf 90797) (lf 90797)) (node (lf 62235341) (lf 11428943645704) (lf 62235341) (lf 62235341)) (node (lf 121453) (lf 6697973597108272) (lf 121453) (lf 121453))) (node (node (lf 24872563337) (lf 13770107686936) (lf 24872563337) (lf 24872563337)) (node (lf 8739122713) (lf 7190416834196524) (lf 8739122713) (lf 8739122713)) (node (lf 6128983214411523140) (lf 16789064443918) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65400503)) (node (node (lf 18979) (lf 13770118172736) (lf 18979) (lf 18979)) (node (lf 96941) (lf 7472306008916026) (lf 96941) (lf 96941)) (node (lf 113307) (lf 16789606033444) (lf 113307) (lf 113307)) (lf 201993))))) (node (node (node (node (node (lf 5639) (lf 213265) (lf 5639) (lf 5639)) (node (lf 85667) (lf 14594751899712) (lf 85667) (lf 85667)) (node (lf 8740695599) (lf 8739493169369146) (lf 8740695599) (lf 8740695599)) (node (lf 104091) (lf 13079022697510) (lf 104091) (lf 104091))) (node (node (lf 27015844487) (lf 210235) (lf 27015844487) (lf 27015844487)) (node (lf 16105367230114) (lf 7190413076100112) (lf 16105367230114) (lf 16105367230114)) (node (lf 8036632797480068) (lf 32804520052) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196997) (lf 8174890991509540) (lf 61196997) (lf 61196997))) (node (node (lf 28089589385) (lf 201065) (lf 28089589385) (lf 28089589385)) (node (lf 50684561) (lf 8739763483875352) (lf 50684561) (lf 50684561)) (node (lf 106063) (lf 12940772145160) (lf 106063) (lf 106063)) (node (lf 12814616116631596) (lf 8386823469955120) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7612490269928584) (lf 11841668929566) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 21456599675446) (lf 7050091661656108) (lf 21456599675446) (lf 21456599675446)) (node (lf 32941386389) (lf 6485350971100174) (lf 32941386389) (lf 32941386389)) (lf 64868023))) (node (node (node (lf 83595) (lf 218393) (lf 83595) (lf 83595)) (node (lf 13838863879) (lf 14595960645708) (lf 13838863879) (lf 13838863879)) (node (lf 50165407) (lf 7895481355115584) (lf 50165407) (lf 50165407)) (node (lf 49759) (lf 16790411339818) (lf 49759) (lf 49759))) (node (node (lf 44899979) (lf 204101) (lf 44899979) (lf 44899979)) (node (lf 46488235) (lf 8739762410133520) (lf 46488235) (lf 46488235)) (node (lf 14112034313) (lf 15971283161130) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 6626366559638566) (lf 61197991) (lf 61197991))) (node (node (lf 47001235) (lf 203659) (lf 47001235) (lf 47001235)) (node (lf 48588453) (lf 15414394379294) (lf 48588453) (lf 48588453)) (node (lf 16383207115918) (lf 6626362533106696) (lf 16383207115918) (lf 16383207115918)) (node (lf 62773993) (lf 8176268602279996) (lf 62773993) (lf 62773993))) (node (node (lf 96923) (lf 13217267744812) (lf 96923) (lf 96923)) (node (lf 127673) (lf 8740315924047916) (lf 127673) (lf 127673)) (node (lf 126681) (lf 7331012858114062) (lf 126681) (lf 126681)) (lf 128635))) (node (node (node (lf 76421) (lf 202023) (lf 76421) (lf 76421)) (node (lf 61170343) (lf 7047339124469776) (lf 61170343) (lf 61170343)) (node (lf 25954185905) (lf 8740320219015244) (lf 25954185905) (lf 25954185905)) (node (lf 58983) (lf 12943999662136) (lf 58983) (lf 58983))) (node (node (lf 10607664651) (lf 218447) (lf 10607664651) (lf 10607664651)) (node (lf 14911036967) (lf 7048714587756568) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663940) (lf 16383603694648) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481412297) (lf 7330466860392490) (lf 33481412297) (lf 33481412297))) (node (node (lf 76421) (lf 33337176099) (lf 76421) (lf 76421)) (node (lf 64309909) (lf 7895064474849310) (lf 64309909) (lf 64309909)) (node (lf 11828556983210000) (lf 7331286930716680) (lf 11828556983210000) (lf 11828556983210000)) (lf 124531)) (node (node (lf 25677872795) (lf 26222821422) (lf 25677872795) (lf 25677872795)) (node (lf 25416263323) (lf 17068231524398) (lf 25416263323) (lf 25416263323)) (node (lf 25473561) (lf 12253580518420) (lf 25473561) (lf 25473561)) (lf 65924799))) (node (node (node (lf 52240007) (lf 201009) (lf 52240007) (lf 52240007)) (node (lf 15966584522888) (lf 7470925982226448) (lf 15966584522888) (lf 15966584522888)) (node (lf 104131) (lf 14525079779342) (lf 104131) (lf 104131)) (node (lf 124579) (lf 16795511613520) (lf 124579) (lf 124579))) (node (node (lf 14177456430726) (lf 221527) (lf 14177456430726) (lf 14177456430726)) (node (lf 90673) (lf 7190414149841944) (lf 90673) (lf 90673)) (node (lf 14649955909) (lf 16799551514734) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 8176266186360874) (lf 29152811) (lf 29152811))) (node (node (lf 48049799) (lf 15415078076432) (lf 48049799) (lf 48049799)) (node (lf 33201943223) (lf 14591636560940) (lf 33201943223) (lf 33201943223)) (node (lf 7895689420968080) (lf 11428945218574) (lf 7895689420968080) (lf 7895689420968080)) (lf 33484557013)) (node (node (lf 25946308241) (lf 13770116599866) (lf 25946308241) (lf 25946308241)) (node (lf 16021037) (lf 7894517940256822) (lf 16021037) (lf 16021037)) (node (lf 47691) (lf 11704364717092) (lf 47691) (lf 47691)) (lf 201607)))) (node (node (node (node (lf 34315) (lf 220433) (lf 34315) (lf 34315)) (node (lf 20072002503684) (lf 15419385626688) (lf 20072002503684) (lf 20072002503684)) (node (lf 8471211551) (lf 8740317803096122) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 16377557605414) (lf 25475669) (lf 25475669))) (node (node (lf 40182409) (lf 203069) (lf 40182409) (lf 40182409)) (node (lf 88621) (lf 7050087903559696) (lf 88621) (lf 88621)) (node (lf 27037191) (lf 16246159497252) (lf 27037191) (lf 27037191)) (node (lf 62245541) (lf 8597653215539236) (lf 62245541) (lf 62245541))) (node (node (lf 46473865) (lf 209257) (lf 46473865) (lf 46473865)) (node (lf 15449482771) (lf 8741137873420312) (lf 15449482771) (lf 15449482771)) (node (lf 6020121941324106766) (lf 15964429144072) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62245549) (lf 8175718309591096) (lf 62245549) (lf 62245549))) (node (node (lf 15480331) (lf 13216058474526) (lf 15480331) (lf 15480331)) (node (lf 94903) (lf 7894516598079532) (lf 94903) (lf 94903)) (node (lf 8600134121530516) (lf 6485625849009166) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271594041))) (node (node (node (lf 6836920372497540) (lf 215327) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351222038742022) (lf 15420862808142) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740698681) (lf 8741143242129472) (lf 8740698681) (lf 8740698681)) (node (lf 25473617) (lf 13080364874800) (lf 25473617) (lf 25473617))) (node (node (lf 74379) (lf 211273) (lf 74379) (lf 74379)) (node (lf 62216875) (lf 7895887229528080) (lf 62216875) (lf 62216875)) (node (lf 14114132489) (lf 14523746509872) (lf 14114132489) (lf 14114132489)) (node (lf 8671741968485542) (lf 6627328632320038) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11415071237) (lf 215971) (lf 11415071237) (lf 11415071237)) (node (lf 47008405) (lf 7893827524258846) (lf 47008405) (lf 47008405)) (node (lf 13040393805) (lf 8174474916549640) (lf 13040393805) (lf 13040393805)) (node (lf 62771889) (lf 8317830725410876) (lf 62771889) (lf 62771889))) (node (node (lf 113313) (lf 13770112929836) (lf 113313) (lf 113313)) (node (lf 65368729) (lf 14180660309038) (lf 65368729) (lf 65368729)) (node (lf 108183) (lf 7331287736023054) (lf 108183) (lf 108183)) (lf 128699))) (node (node (node (lf 51726981) (lf 197931) (lf 51726981) (lf 51726981)) (node (lf 48587429) (lf 7891764060893200) (lf 48587429) (lf 48587429)) (node (lf 25952608929) (lf 8741145926484052) (lf 25952608929) (lf 25952608929)) (node (lf 120549) (lf 16242534570040) (lf 120549) (lf 120549))) (node (node (lf 10611335695) (lf 206161) (lf 10611335695) (lf 10611335695)) (node (lf 8468059687) (lf 8737564460603416) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663880) (lf 15971287879740) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197001) (lf 6627329169190954) (lf 61197001) (lf 61197001))) (node (node (lf 8139287) (lf 11841665259536) (lf 8139287) (lf 8139287)) (node (lf 16792295131284) (lf 8739764289181726) (lf 16792295131284) (lf 16792295131284)) (node (lf 28105872017) (lf 7331424369671176) (lf 28105872017) (lf 28105872017)) (lf 65923827)) (node (node (lf 25677344399) (lf 27700010030) (lf 25677344399) (lf 25677344399)) (node (lf 25684694683) (lf 14595931543598) (lf 25684694683) (lf 25684694683)) (node (lf 59093717) (lf 15964432289812) (lf 59093717) (lf 59093717)) (lf 65662142))) (node (node (node (lf 70153) (lf 197939) (lf 70153) (lf 70153)) (node (lf 7931189803) (lf 13213483686928) (lf 7931189803) (lf 7931189803)) (node (lf 13578312261) (lf 14523470733332) (lf 13578312261) (lf 13578312261)) (node (lf 28627557) (lf 6626091413294116) (lf 28627557) (lf 28627557))) (node (node (lf 10876100105) (lf 207763) (lf 10876100105) (lf 10876100105)) (node (lf 8737020433) (lf 8738526533284888) (lf 8737020433) (lf 8737020433)) (node (lf 11688643994620996) (lf 6483700898339848) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 62248619) (lf 8601227433662506) (lf 62248619) (lf 62248619))) (node (node (lf 7656974857) (lf 11841667356696) (lf 7656974857) (lf 7656974857)) (node (lf 25683644055) (lf 6767929488075820) (lf 25683644055) (lf 25683644055)) (node (lf 42515) (lf 12940773718030) (lf 42515) (lf 42515)) (lf 17075377129684)) (node (node (lf 59064985) (lf 15418170064954) (lf 59064985) (lf 59064985)) (node (lf 25953662637) (lf 8739767510407222) (lf 25953662637) (lf 25953662637)) (node (lf 42523) (lf 12941315307556) (lf 42523) (lf 42523)) (lf 207763)))) (node (node (node (node (lf 75397) (lf 202005) (lf 75397) (lf 75397)) (node (lf 88741) (lf 14183098522696) (lf 88741) (lf 88741)) (node (lf 11192967450090526) (lf 7472856570040384) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 47701) (lf 12667242704938) (lf 47701) (lf 47701))) (node (node (lf 7047339141565572) (lf 211265) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8199099941) (lf 7894512839983120) (lf 8199099941) (lf 8199099941)) (node (lf 52792967) (lf 16246160021542) (lf 52792967) (lf 52792967)) (node (lf 8601235784829092) (lf 8175715625236516) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 54878865) (lf 203119) (lf 54878865) (lf 54878865)) (node (lf 10774259677545490) (lf 7189452882466846) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32132931275) (lf 6203737748031496) (lf 32132931275) (lf 32132931275)) (node (lf 25166254492750) (lf 7331843128985656) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 95899) (lf 14182426123294) (lf 95899) (lf 95899)) (node (lf 33470902967) (lf 7472853885685804) (lf 33470902967) (lf 33470902967)) (node (lf 45639) (lf 6626775655276558) (lf 45639) (lf 45639)) (lf 31773241))) (node (node (node (lf 18092549) (lf 198949) (lf 18092549) (lf 18092549)) (node (lf 60640903) (lf 17072537792608) (lf 60640903) (lf 60640903)) (node (lf 17071665) (lf 7895482428857416) (lf 17071665) (lf 17071665)) (node (lf 30256771280) (lf 16241460828208) (lf 30256771280) (lf 30256771280))) (node (node (lf 88721) (lf 211277) (lf 88721) (lf 88721)) (node (lf 62216869) (lf 10878090492952) (lf 62216869) (lf 62216869)) (node (lf 5912387943877871624) (lf 15971284734000) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 24755145329764) (lf 7331290957248550) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 18977856170500) (lf 201607) (lf 18977856170500) (lf 18977856170500)) (node (lf 49640085) (lf 8738527338591262) (lf 49640085) (lf 49640085)) (node (lf 13040393745) (lf 6626774849970184) (lf 13040393745) (lf 13040393745)) (node (lf 62235313) (lf 8600954971672636) (lf 62235313) (lf 62235313))) (node (node (lf 113341) (lf 15416291016748) (lf 113341) (lf 113341)) (node (lf 8202774059) (lf 14181197181998) (lf 8202774059) (lf 8202774059)) (node (lf 16934037458070) (lf 8597925140658190) (lf 16934037458070) (lf 16934037458070)) (lf 63037))) (node (node (node (lf 18616839) (lf 211245) (lf 18616839) (lf 18616839)) (node (lf 61174437) (lf 7469963909544976) (lf 61174437) (lf 61174437)) (node (lf 13288409751712) (lf 14524541333512) (lf 13288409751712) (lf 13288409751712)) (node (lf 120551) (lf 15968193531964) (lf 120551) (lf 120551))) (node (node (lf 10615537167) (lf 217429) (lf 10615537167) (lf 10615537167)) (node (lf 14914706987) (lf 17062862806040) (lf 14914706987) (lf 14914706987)) (node (lf 20747787) (lf 16795921606716) (lf 20747787) (lf 20747787)) (node (lf 61197001) (lf 6697972791801898) (lf 61197001) (lf 61197001))) (node (node (lf 14429703) (lf 13425300239376) (lf 14429703) (lf 14429703)) (node (lf 7664854567) (lf 8740314044999710) (lf 7664854567) (lf 7664854567)) (node (lf 54893257) (lf 8177086256685064) (lf 54893257) (lf 54893257)) (lf 65922739)) (node (node (lf 13078217174158) (lf 33337176110) (lf 13078217174158) (lf 13078217174158)) (node (lf 6697975103968410) (lf 17072526508078) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 59093705) (lf 6485626654315540) (lf 59093705) (lf 59093705)) (lf 62049))) (node (node (node (lf 3359904261) (lf 210231) (lf 3359904261) (lf 3359904261)) (node (lf 14373639691) (lf 14587878464528) (lf 14373639691) (lf 14373639691)) (node (lf 28642218693) (lf 28363014180) (lf 28642218693) (lf 28642218693)) (node (lf 30726757) (lf 6696735035905060) (lf 30726757) (lf 30726757))) (node (node (lf 18702447682062) (lf 217441) (lf 18702447682062) (lf 18702447682062)) (node (lf 20899323730960) (lf 7472301445513240) (lf 20899323730960) (lf 20899323730960)) (node (lf 53843653) (lf 11015016163336) (lf 53843653) (lf 53843653)) (node (lf 65918635) (lf 6908804953305136) (lf 65918635) (lf 65918635))) (node (node (lf 9857679021583368) (lf 13425302336536) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8668436978551958) (lf 8738254339730476) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108179) (lf 15964430716942) (lf 108179) (lf 108179)) (lf 31247927)) (node (node (lf 25946305169) (lf 13769684058147) (lf 25946305169) (lf 25946305169)) (node (lf 50690733) (lf 7050093540704314) (lf 50690733) (lf 50690733)) (node (lf 113363) (lf 15964972306468) (lf 113363) (lf 113363)) (lf 222127)))) (node (node (node (node (lf 75399) (lf 211225) (lf 75399) (lf 75399)) (node (lf 60119717) (lf 15420057501768) (lf 60119717) (lf 60119717)) (node (lf 25954184863) (lf 7473131447949376) (lf 25954184863) (lf 25954184863)) (node (lf 115421) (lf 14316510158890) (lf 115421) (lf 115421))) (node (node (lf 79499) (lf 222127) (lf 79499) (lf 79499)) (node (lf 14642600485) (lf 7472850127589392) (lf 14642600485) (lf 14642600485)) (node (lf 102985) (lf 14524550246442) (lf 102985) (lf 102985)) (node (lf 27577927) (lf 8316590553594916) (lf 27577927) (lf 27577927))) (node (node (lf 4938833749578622995) (lf 199029) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 49112723) (lf 8737565265909790) (lf 49112723) (lf 49112723)) (node (lf 32132404879) (lf 6626087655197704) (lf 32132404879) (lf 32132404879)) (node (lf 62772943) (lf 7331431348993084) (lf 62772943) (lf 62772943))) (node (node (lf 49100435) (lf 23128202284) (lf 49100435) (lf 49100435)) (node (lf 99001) (lf 7473266202549292) (lf 99001) (lf 99001)) (node (lf 36375) (lf 6697281838933006) (lf 36375) (lf 36375)) (lf 17144231342264))) (node (node (node (lf 70277) (lf 207141) (lf 70277) (lf 70277)) (node (lf 43862665) (lf 10464699887632) (lf 43862665) (lf 43862665)) (node (lf 17068593) (lf 7473270497516620) (lf 17068593) (lf 17068593)) (node (lf 30255718560) (lf 12943194355762) (lf 30255718560) (lf 30255718560))) (node (node (lf 105133) (lf 210255) (lf 105133) (lf 105133)) (node (lf 6589011471) (lf 11840163174424) (lf 6589011471) (lf 6589011471)) (node (lf 28104297097) (lf 14525089216562) (lf 28104297097) (lf 28104297097)) (node (lf 24755145328712) (lf 8597928361883686) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 40184453) (lf 217469) (lf 40184453) (lf 40184453)) (node (lf 64320149) (lf 7472302250819614) (lf 64320149) (lf 64320149)) (node (lf 13040390673) (lf 7330599735944200) (lf 13040390673) (lf 13040390673)) (node (lf 16386971771056) (lf 8601235755161704) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 10069198377858070) (lf 17068647837740) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5660817894048289818) (lf 14044563013678) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31765077) (lf 11291507836948) (lf 31765077) (lf 31765077)) (lf 55869))) (node (node (node (lf 43848327) (lf 213295) (lf 43848327) (lf 43848327)) (node (lf 61170313) (lf 6556132301101072) (lf 61170313) (lf 61170313)) (node (lf 35395) (lf 16795907975176) (lf 35395) (lf 35395)) (node (lf 124651) (lf 14319999819844) (lf 124651) (lf 124651))) (node (node (lf 10877042234502) (lf 213335) (lf 10877042234502) (lf 10877042234502)) (node (lf 14910508559) (lf 7893826718952472) (lf 14910508559) (lf 14910508559)) (node (lf 54367883) (lf 16795926849616) (lf 54367883) (lf 54367883)) (node (lf 65393353) (lf 8316453919946794) (lf 65393353) (lf 65393353))) (node (node (lf 41758355) (lf 14044983498768) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091158) (lf 13217241783340) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 59089609) (lf 8319473013542920) (lf 59089609) (lf 59089609)) (lf 13096848487663700)) (node (node (lf 50676383) (lf 15419383005238) (lf 50676383) (lf 50676383)) (node (lf 8809037429298330) (lf 7050093003833398) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56988313) (lf 8315626333429780) (lf 56988313) (lf 56988313)) (lf 51571114048))) (node (node (node (lf 9293625257364484) (lf 198969) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 5372024290913567754) (lf 7471613176998928) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8036632798268098) (lf 28366684210) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722597) (lf 8596691142857764) (lf 30722597) (lf 30722597))) (node (node (lf 42279567) (lf 204131) (lf 42279567) (lf 42279567)) (node (lf 25950509713) (lf 7261744967225368) (lf 25950509713) (lf 25950509713)) (node (lf 58038981) (lf 11703821554696) (lf 58038981) (lf 58038981)) (node (lf 28628557) (lf 6909079831214128) (lf 28628557) (lf 28628557))) (node (node (lf 6484940155332744) (lf 14044985595928) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 16257413687) (lf 7260785578898476) (lf 16257413687) (lf 16257413687)) (node (lf 6128138514200037396) (lf 5992632319232014) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 126707)) (node (node (lf 20003) (lf 14044996081728) (lf 20003) (lf 20003)) (node (lf 97855) (lf 7894518477127738) (lf 97855) (lf 97855)) (node (lf 108235) (lf 11704633152550) (lf 108235) (lf 108235)) (lf 204041))))) (node (node (node (node (node (lf 9735) (lf 215313) (lf 9735) (lf 9735)) (node (lf 87715) (lf 15418957791267) (lf 87715) (lf 87715)) (node (lf 8740695583) (lf 7473130642643002) (lf 8740695583) (lf 8740695583)) (node (lf 128667) (lf 13491339560998) (lf 128667) (lf 128667))) (node (node (lf 40178311) (lf 212283) (lf 40178311) (lf 40178311)) (node (lf 16103487915146) (lf 7471888054907920) (lf 16103487915146) (lf 16103487915146)) (node (lf 101959) (lf 14522669618212) (lf 101959) (lf 101959)) (node (lf 61196965) (lf 8315628480913444) (lf 61196965) (lf 61196965))) (node (node (lf 23798817423) (lf 202089) (lf 23798817423) (lf 23798817423)) (node (lf 91699) (lf 8739900922829848) (lf 91699) (lf 91699)) (node (lf 14919441991) (lf 13078211099656) (lf 14919441991) (lf 14919441991)) (node (lf 62248653) (lf 8597929704060976) (lf 62248653) (lf 62248653))) (node (node (lf 7612490269927560) (lf 13423424854046) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 21456597838872) (lf 7190829151060012) (lf 21456597838872) (lf 21456597838872)) (node (lf 32939281045) (lf 6626088460504078) (lf 32939281045) (lf 32939281045)) (lf 127609))) (node (node (node (lf 99979) (lf 220441) (lf 99979) (lf 99979)) (node (lf 10347922430116870) (lf 15420594372684) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 50163359) (lf 8739906291539008) (lf 50163359) (lf 50163359)) (node (lf 48719) (lf 12255731147824) (lf 48719) (lf 48719))) (node (node (lf 53288587) (lf 206149) (lf 53288587) (lf 53288587)) (node (lf 25412589221) (lf 7473262444452880) (lf 25412589221) (lf 25412589221)) (node (lf 14114132549) (lf 16246161070122) (lf 14114132549) (lf 14114132549)) (node (lf 62770855) (lf 6486041387098150) (lf 62770855) (lf 62770855))) (node (node (lf 7400970914441363) (lf 211321) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64320179) (lf 17063668112414) (lf 64320179) (lf 64320179)) (node (lf 16383071587470) (lf 6696731277808648) (lf 16383071587470) (lf 16383071587470)) (node (lf 62773969) (lf 8317006091683900) (lf 62773969) (lf 62773969))) (node (node (lf 82581) (lf 13217242578988) (lf 82581) (lf 82581)) (node (lf 65368729) (lf 8741140557774892) (lf 65368729) (lf 65368729)) (node (lf 111255) (lf 8175437794537486) (lf 111255) (lf 111255)) (lf 63035))) (node (node (node (lf 84613) (lf 204071) (lf 84613) (lf 84613)) (node (lf 48582281) (lf 7188076613873680) (lf 48582281) (lf 48582281)) (node (lf 25954185889) (lf 8741144852742220) (lf 25954185889) (lf 25954185889)) (node (lf 58987) (lf 13493755480120) (lf 58987) (lf 58987))) (node (node (lf 4165213703) (lf 221519) (lf 4165213703) (lf 4165213703)) (node (lf 8468585999) (lf 7259820821862424) (lf 8468585999) (lf 8468585999)) (node (lf 7614145052117128) (lf 14526165583932) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65393383) (lf 8174891796815914) (lf 65393383) (lf 65393383))) (node (node (lf 55913093) (lf 11221713563664) (lf 55913093) (lf 55913093)) (node (lf 12944004434068) (lf 8739489411272734) (lf 12944004434068) (lf 12944004434068)) (node (lf 28105874121) (lf 8175711867140104) (lf 28105874121) (lf 28105874121)) (lf 31255155)) (node (node (lf 25677872791) (lf 26894700590) (lf 25677872791) (lf 25677872791)) (node (lf 25684698795) (lf 14183076237358) (lf 25684698795) (lf 25684698795)) (node (lf 31765065) (lf 12665897381908) (lf 31765065) (lf 31765065)) (lf 65920703))) (node (node (node (lf 43855495) (lf 203057) (lf 43855495) (lf 43855495)) (node (lf 15967658264712) (lf 7893138450438160) (lf 15967658264712) (lf 15967658264712)) (node (lf 100933) (lf 16795909548046) (lf 100933) (lf 100933)) (node (lf 100003) (lf 16248977021032) (lf 100003) (lf 100003))) (node (node (lf 14177456166022) (lf 210267) (lf 14177456166022) (lf 14177456166022)) (node (lf 8737021485) (lf 7260782894543896) (lf 8737021485) (lf 8737021485)) (node (lf 14651005509) (lf 11014210853896) (lf 14651005509) (lf 14651005509)) (node (lf 62773995) (lf 8317828309491754) (lf 62773995) (lf 62773995))) (node (node (lf 6414433838244998) (lf 15419373043728) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25683650215) (lf 15416273427500) (lf 25683650215) (lf 25683650215)) (node (lf 108115) (lf 11703823127566) (lf 108115) (lf 108115)) (lf 65399525)) (node (node (lf 30249665183) (lf 14044994508858) (lf 30249665183) (lf 30249665183)) (node (lf 17070637) (lf 8738942876680246) (lf 17070637) (lf 17070637)) (node (lf 47643) (lf 12116681580580) (lf 47643) (lf 47643)) (lf 203659)))) (node (node (node (node (lf 4650039322884967428) (lf 210195) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20079520533026) (lf 17068242825280) (lf 20079520533026) (lf 20079520533026)) (node (lf 8471207455) (lf 8741142436823098) (lf 8471207455) (lf 8471207455)) (node (lf 25475661) (lf 16789874468902) (lf 25475661) (lf 25475661))) (node (node (lf 27017945737) (lf 205117) (lf 27017945737) (lf 27017945737)) (node (lf 6588487205) (lf 7190825392963600) (lf 6588487205) (lf 6588487205)) (node (lf 5876288089845695494) (lf 14522670142502) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64342725) (lf 6697971986495524) (lf 64342725) (lf 64342725))) (node (node (lf 54862473) (lf 200045) (lf 54862473) (lf 54862473)) (node (lf 10770410849977362) (lf 11840968480798) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6020685853485732878) (lf 16239307053064) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62233261) (lf 8316455798995000) (lf 62233261) (lf 62233261))) (node (node (lf 81563) (lf 13426109218846) (lf 81563) (lf 81563)) (node (lf 48590489) (lf 8738941534502956) (lf 48590489) (lf 48590489)) (node (lf 8600133718083732) (lf 6626363338413070) (lf 8600133718083732) (lf 8600133718083732)) (lf 31779433))) (node (node (node (lf 68101) (lf 217375) (lf 68101) (lf 68101)) (node (lf 5299825684776764422) (lf 17070130262094) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17071677) (lf 7473132521691208) (lf 17071677) (lf 17071677)) (node (lf 12391577405141072) (lf 13492681738288) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 88715) (lf 213321) (lf 88715) (lf 88715)) (node (lf 46488229) (lf 8740312165951504) (lf 46488229) (lf 46488229)) (node (lf 5912387943877872708) (lf 14524551819312) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 119401) (lf 8175441015762982) (lf 119401) (lf 119401))) (node (node (lf 18969802318852) (lf 219513) (lf 18969802318852) (lf 18969802318852)) (node (lf 64317093) (lf 6768202486936606) (lf 64317093) (lf 64317093)) (node (lf 10892384785) (lf 8315212405953544) (lf 10892384785) (lf 10892384785)) (node (lf 62759601) (lf 8388199470112828) (lf 62759601) (lf 62759601))) (node (node (lf 58030753) (lf 14182429793324) (lf 58030753) (lf 58030753)) (node (lf 95803) (lf 15417615608878) (lf 95803) (lf 95803)) (node (lf 126663) (lf 8175712672446478) (lf 126663) (lf 126663)) (lf 65922747))) (node (node (node (lf 69127) (lf 199979) (lf 69127) (lf 69127)) (node (lf 46484105) (lf 8736188997316624) (lf 46484105) (lf 46484105)) (node (lf 6803665794982048) (lf 28364553770) (lf 6803665794982048) (lf 6803665794982048)) (node (lf 124645) (lf 16792290388024) (lf 124645) (lf 124645))) (node (node (lf 10615529999) (lf 211285) (lf 10615529999) (lf 10615529999)) (node (lf 6319525391) (lf 13214557428760) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701662856) (lf 16243057796668) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 119525) (lf 8175441552633898) (lf 119525) (lf 119525))) (node (node (lf 6565383) (lf 13423421184016) (lf 6565383) (lf 6565383)) (node (lf 16792832002196) (lf 7895476791712798) (lf 16792832002196) (lf 16792832002196)) (node (lf 59089615) (lf 7331836686534664) (lf 59089615) (lf 59089615)) (lf 64349875)) (node (node (lf 11016497343630) (lf 30107549742) (lf 11016497343630) (lf 11016497343630)) (node (lf 33738815147) (lf 17069842143278) (lf 33738815147) (lf 33738815147)) (node (lf 56994505) (lf 16239310198804) (lf 56994505) (lf 56994505)) (lf 65658046))) (node (node (node (lf 3359904263) (lf 199987) (lf 3359904263) (lf 3359904263)) (node (lf 6320051723) (lf 13763241597968) (lf 6320051723) (lf 6320051723)) (node (lf 5840188786643076100) (lf 14525081352212) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30724709) (lf 6204153822991396) (lf 30724709) (lf 30724709))) (node (node (lf 10884489743) (lf 211297) (lf 10884489743) (lf 10884489743)) (node (lf 10700453750265872) (lf 7050088977301528) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 11688645606021706) (lf 6624438387743752) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65920747) (lf 6626917657633840) (lf 65920747) (lf 65920747))) (node (node (lf 9857674860046344) (lf 13423423281176) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33201942183) (lf 7049404466883628) (lf 33201942183) (lf 33201942183)) (node (lf 109267) (lf 13078212672526) (lf 109267) (lf 109267)) (lf 126583)) (node (node (lf 50676369) (lf 15419384053818) (lf 50676369) (lf 50676369)) (node (lf 50690747) (lf 7895480012938294) (lf 50690747) (lf 50690747)) (node (lf 38427) (lf 13078754262052) (lf 38427) (lf 38427)) (lf 208131)))) (node (node (node (node (lf 83589) (lf 205077) (lf 83589) (lf 83589)) (node (lf 60119717) (lf 14183106911304) (lf 60119717) (lf 60119717)) (node (lf 25954186935) (lf 7895069038252096) (lf 25954186935) (lf 25954186935)) (node (lf 47693) (lf 12942120613930) (lf 47693) (lf 47693))) (node (node (lf 71179) (lf 213313) (lf 71179) (lf 71179)) (node (lf 14641550885) (lf 8738937776406544) (lf 14641550885) (lf 14641550885)) (node (lf 60661447) (lf 16795915839526) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 8316453114640420) (lf 118375) (lf 118375))) (node (node (lf 7330465535302792) (lf 205711) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 49114803) (lf 7259821627168798) (lf 49114803) (lf 49114803)) (node (lf 28105873039) (lf 6625950216243208) (lf 28105873039) (lf 28105873039)) (node (lf 25166254492718) (lf 8177092699136056) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 41760403) (lf 14594742986782) (lf 41760403) (lf 41760403)) (node (lf 48590489) (lf 7895066353897516) (lf 48590489) (lf 48590489)) (node (lf 45591) (lf 6697144399978510) (lf 45591) (lf 45591)) (lf 6777679273082794040))) (node (node (node (lf 9710085) (lf 199973) (lf 9710085) (lf 9710085)) (node (lf 15829951136902) (lf 17072546181216) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740172337) (lf 8739907365280840) (lf 8740172337) (lf 8740172337)) (node (lf 15491466895520) (lf 16378899782704) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 105105) (lf 212301) (lf 105105) (lf 105105)) (node (lf 8316454742348964) (lf 6766277536267288) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 28104298121) (lf 16246162642992) (lf 28104298121) (lf 28104298121)) (node (lf 24753131276360) (lf 8175715893671974) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 40184467) (lf 211325) (lf 40184467) (lf 40184467)) (node (lf 64322233) (lf 7050089782607902) (lf 64322233) (lf 64322233)) (node (lf 13040392777) (lf 6697143594672136) (lf 13040392777) (lf 13040392777)) (node (lf 61186737) (lf 8390123615475772) (lf 61186737) (lf 61186737))) (node (node (lf 15143559836820) (lf 15416273438252) (lf 15143559836820) (lf 15143559836820)) (node (lf 8471209515) (lf 15418152481838) (lf 8471209515) (lf 8471209515)) (node (lf 111193) (lf 8175850111400974) (lf 111193) (lf 111193)) (lf 60013))) (node (node (node (lf 10231303) (lf 212269) (lf 10231303) (lf 10231303)) (node (lf 61164169) (lf 8736601314180112) (lf 61164169) (lf 61164169)) (node (lf 13288408703136) (lf 14525078206472) (lf 13288408703136) (lf 13288408703136)) (node (lf 124647) (lf 16243071440956) (lf 124647) (lf 124647))) (node (node (lf 21378702987) (lf 218453) (lf 21378702987) (lf 21378702987)) (node (lf 14910510607) (lf 6556820569615384) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 16246167885892) (lf 54368971) (lf 54368971)) (node (lf 65393353) (lf 6909079025907754) (lf 65393353) (lf 65393353))) (node (node (lf 40185491) (lf 13216054804496) (lf 40185491) (lf 40185491)) (node (lf 15986880051) (lf 8741138678726686) (lf 15986880051) (lf 15986880051)) (node (lf 59089613) (lf 8317823746088968) (lf 59089613) (lf 59089613)) (lf 8813030826419378)) (node (node (lf 13078081645710) (lf 13425310200886) (lf 13078081645710) (lf 13078081645710)) (node (lf 8809175004832938) (lf 6768205708162102) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 65389273) (lf 6626364143719444) (lf 65389273) (lf 65389273)) (lf 62017))) (node (node (node (lf 9804456457) (lf 213303) (lf 9804456457) (lf 9804456457)) (node (lf 5370334616419582986) (lf 15412515331088) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 30789702341) (lf 22858999338) (lf 30789702341) (lf 30789702341)) (node (lf 28625477) (lf 7330053738222628) (lf 28625477) (lf 28625477))) (node (node (lf 9575653213215752) (lf 220075) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 20899323729936) (lf 7894513913724952) (lf 20899323729936) (lf 20899323729936)) (node (lf 62233291) (lf 7328538151626760) (lf 62233291) (lf 62233291)) (node (lf 61707947) (lf 8175442357940272) (lf 61707947) (lf 61707947))) (node (node (lf 24872563349) (lf 13216056901656) (lf 24872563349) (lf 24872563349)) (node (lf 8668436843023510) (lf 6768204365984812) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 109141) (lf 16239308625934) (lf 109141) (lf 109141)) (lf 127735)) (node (node (lf 30241272465) (lf 13769707917376) (lf 30241272465) (lf 30241272465)) (node (lf 99005) (lf 7190831030108218) (lf 99005) (lf 99005)) (node (lf 113355) (lf 16239850215460) (lf 113355) (lf 113355)) (lf 198921)))) (node (node (node (node (lf 83591) (lf 213273) (lf 83591) (lf 83591)) (node (lf 85543) (lf 17069324955720) (lf 85543) (lf 85543)) (node (lf 50691767) (lf 7895343916161088) (lf 50691767) (lf 50691767)) (node (lf 58043085) (lf 15965777612842) (lf 58043085) (lf 58043085))) (node (node (lf 87691) (lf 198981) (lf 87691) (lf 87691)) (node (lf 14645748269) (lf 7895062595801104) (lf 14645748269) (lf 14645748269)) (node (lf 10890808901) (lf 14525087119402) (lf 10890808901) (lf 10890808901)) (node (lf 27577895) (lf 8317827504185380) (lf 27577895) (lf 27577895))) (node (node (lf 39660179) (lf 205173) (lf 39660179) (lf 39660179)) (node (lf 63796915) (lf 12528165346334) (lf 63796915) (lf 63796915)) (node (lf 16383207118022) (lf 7329775102217224) (lf 16383207118022) (lf 16383207118022)) (node (lf 122599) (lf 8316593774820412) (lf 122599) (lf 122599))) (node (node (lf 49100427) (lf 26217569324) (lf 49100427) (lf 49100427)) (node (lf 50688665) (lf 7895478670761004) (lf 50688665) (lf 50688665)) (node (lf 6165082517612825622) (lf 6627325411094542) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8777846451450040))) (node (node (node (lf 39129733) (lf 208165) (lf 39129733) (lf 39129733)) (node (lf 61165221) (lf 6414020422152208) (lf 61165221) (lf 61165221)) (node (lf 11263474171670576) (lf 7895482965728332) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 52837) (lf 14317583900722) (lf 52837) (lf 52837))) (node (node (lf 14041896522884) (lf 213327) (lf 14041896522884) (lf 14041896522884)) (node (lf 14911036971) (lf 6415395885439000) (lf 14911036971) (lf 14911036971)) (node (lf 31325522569) (lf 16246163167282) (lf 31325522569) (lf 31325522569)) (node (lf 65393383) (lf 6486041923969066) (lf 65393383) (lf 65393383))) (node (node (lf 78485) (lf 219517) (lf 78485) (lf 78485)) (node (lf 49629845) (lf 7894514719031326) (lf 49629845) (lf 49629845)) (node (lf 11828556983736392) (lf 6627324605788168) (lf 11828556983736392) (lf 11828556983736392)) (lf 32005791920)) (node (node (lf 10069198377858062) (lf 26220194862) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25685227187) (lf 14182002491438) (lf 25685227187) (lf 25685227187)) (node (lf 23374361) (lf 11428946791444) (lf 23374361) (lf 23374361)) (lf 47677))) (node (node (node (lf 52236935) (lf 216367) (lf 52236935) (lf 52236935)) (node (lf 61174409) (lf 6767238535206928) (lf 61174409) (lf 61174409)) (node (lf 36419) (lf 28361956366) (lf 36419) (lf 36419)) (node (lf 120515) (lf 16244145182788) (lf 120515) (lf 120515))) (node (node (lf 7258857692533894) (lf 214359) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14914706959) (lf 8738251655375896) (lf 14914706959) (lf 14914706959)) (node (lf 8247326714725514) (lf 16248990390376) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 8386822664648746) (lf 120427) (lf 120427))) (node (node (lf 48049811) (lf 14182422453264) (lf 48049811) (lf 48049811)) (node (lf 5588619561984085014) (lf 13766999694380) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30253879953) (lf 6484114020509710) (lf 30253879953) (lf 30253879953)) (lf 33484564181)) (node (node (lf 59064991) (lf 17068650459190) (lf 59064991) (lf 59064991)) (node (lf 8809174868251802) (lf 7190830493237302) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 65385113) (lf 6909076073117716) (lf 65385113) (lf 65385113)) (lf 197891))) (node (node (node (lf 9293625259201030) (lf 201017) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 5372024291182003210) (lf 7893825645210640) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 7473132551373956) (lf 28369305660) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 6626778608066596) (lf 26511909) (lf 26511909))) (node (node (lf 46473871) (lf 207203) (lf 46473871) (lf 46473871)) (node (lf 50684589) (lf 7472851201331224) (lf 50684589) (lf 50684589)) (node (lf 62233285) (lf 12116138418184) (lf 62233285) (lf 62233285)) (node (lf 28628525) (lf 7331292299425840) (lf 28628525) (lf 28628525))) (node (node (lf 7610840062175368) (lf 14182424550424) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16255315481) (lf 7471891813004332) (lf 16255315481) (lf 16255315481)) (node (lf 6128983214411523092) (lf 6625951021549582) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64874167)) (node (node (lf 22051) (lf 14182024780864) (lf 22051) (lf 22051)) (node (lf 8740697655) (lf 8738943413551162) (lf 8740697655) (lf 8740697655)) (node (lf 128723) (lf 12116950016038) (lf 128723) (lf 128723)) (lf 206089))))) (node (node (node (node (node (lf 34311) (lf 216337) (lf 34311) (lf 34311)) (node (lf 91811) (lf 15418975371328) (lf 91811) (lf 91811)) (node (lf 8740691487) (lf 8739768047278138) (lf 8740691487) (lf 8740691487)) (node (lf 17209452237978) (lf 14315973287974) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 52761223) (lf 219451) (lf 52761223) (lf 52761223)) (node (lf 8245948021818506) (lf 7894100523119632) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20746823) (lf 14523474927652) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 6627328363884580) (lf 64346853) (lf 64346853))) (node (node (lf 28093784719) (lf 204137) (lf 28093784719) (lf 28093784719)) (node (lf 7933290003) (lf 7895888303269912) (lf 7933290003) (lf 7933290003)) (node (lf 14919441935) (lf 13490527963144) (lf 14919441935) (lf 14919441935)) (node (lf 62248621) (lf 6909080904955960) (lf 62248621) (lf 62248621))) (node (node (lf 79387) (lf 26213899294) (lf 79387) (lf 79387)) (node (lf 21456599675416) (lf 7261197895761964) (lf 21456599675416) (lf 21456599675416)) (node (lf 8600134121530564) (lf 6696457205206030) (lf 8600134121530564) (lf 8600134121530564)) (lf 31780457))) (node (node (node (lf 83603) (lf 210207) (lf 83603) (lf 83603)) (node (lf 10351222040579618) (lf 17069861826636) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 13219823971486) (lf 7895893671979072) (lf 13219823971486) (lf 13219823971486)) (node (lf 48671) (lf 12668048011312) (lf 48671) (lf 48671))) (node (node (lf 44906123) (lf 209221) (lf 44906123) (lf 44906123)) (node (lf 45438629) (lf 7895474912664592) (lf 45438629) (lf 45438629)) (node (lf 10890807817) (lf 16383600024618) (lf 10890807817) (lf 10890807817)) (node (lf 64868007) (lf 6626778876502054) (lf 64868007) (lf 64868007))) (node (node (lf 76309) (lf 213369) (lf 76309) (lf 76309)) (node (lf 49637029) (lf 6556821374921758) (lf 49637029) (lf 49637029)) (node (lf 107089) (lf 6907837511914504) (lf 107089) (lf 107089)) (node (lf 62773937) (lf 8387374836385852) (lf 62773937) (lf 62773937))) (node (node (lf 58016405) (lf 13426112888876) (lf 58016405) (lf 58016405)) (node (lf 65372857) (lf 12806265531438) (lf 65372857) (lf 65372857)) (node (lf 108231) (lf 6697969033705486) (lf 108231) (lf 108231)) (lf 128755))) (node (node (node (lf 100997) (lf 207143) (lf 100997) (lf 100997)) (node (lf 61174439) (lf 7258445358575632) (lf 61174439) (lf 61174439)) (node (lf 25954181793) (lf 8740320487450702) (lf 25954181793) (lf 25954181793)) (node (lf 6381115388755739682) (lf 14318389207096) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10607664647) (lf 201041) (lf 10607664647) (lf 10607664647)) (node (lf 14914708015) (lf 7470927055968280) (lf 14914708015) (lf 14914708015)) (node (lf 8177095005538440) (lf 14527776202812) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61198025) (lf 8315629286219818) (lf 61198025) (lf 61198025))) (node (node (lf 109205) (lf 13420736819216) (lf 109205) (lf 109205)) (node (lf 16792833582244) (lf 7262020650440734) (lf 16792833582244) (lf 16792833582244)) (node (lf 54894285) (lf 8316449356544008) (lf 54894285) (lf 54894285)) (lf 30729779)) (node (node (lf 25677872783) (lf 27431573550) (lf 25677872783) (lf 25677872783)) (node (lf 25684698779) (lf 15420031537198) (lf 25684698779) (lf 25684698779)) (node (lf 23368217) (lf 12940775290900) (lf 23368217) (lf 23368217)) (lf 64872127))) (node (node (node (lf 52252295) (lf 207153) (lf 52252295) (lf 52252295)) (node (lf 15967660887176) (lf 8737563386861584) (lf 15967660887176) (lf 15967660887176)) (node (lf 11428729413) (lf 28361959444) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 16798732839016) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 74257) (lf 212315) (lf 74257) (lf 74257)) (node (lf 6589012497) (lf 7471889128649752) (lf 6589012497) (lf 6589012497)) (node (lf 5984586550283113540) (lf 5991119685426184) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65919723) (lf 8319477576945706) (lf 65919723) (lf 65919723))) (node (node (lf 78361) (lf 17068640497680) (lf 78361) (lf 78361)) (node (lf 25683650199) (lf 17065547160620) (lf 25683650199) (lf 25683650199)) (node (lf 43603) (lf 12116139991054) (lf 43603) (lf 43603)) (lf 65399509)) (node (node (lf 42283665) (lf 14182433463354) (lf 42283665) (lf 42283665)) (node (lf 21723960603692) (lf 7895067696074806) (lf 21723960603692) (lf 21723960603692)) (node (lf 48667) (lf 12254120535076) (lf 48667) (lf 48667)) (lf 205711)))) (node (node (node (node (lf 69253) (lf 198933) (lf 69253) (lf 69253)) (node (lf 10280714512909316) (lf 17068653080640) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8470158879) (lf 7191381591232576) (lf 8470158879) (lf 8470158879)) (node (lf 49757) (lf 12117486886954) (lf 49757) (lf 49757))) (node (node (lf 52765321) (lf 197951) (lf 52765321) (lf 52765321)) (node (lf 8200149547) (lf 7261194137665552) (lf 8200149547) (lf 8200149547)) (node (lf 54366919) (lf 14523475451942) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 6909078220601380) (lf 64342693) (lf 64342693))) (node (node (lf 46482065) (lf 203117) (lf 46482065) (lf 46482065)) (node (lf 10774259678340642) (lf 6767240414255134) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6020685853485730830) (lf 16789062871048) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16317982808236) (lf 8386824543696952) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 79507) (lf 13770109259806) (lf 79507) (lf 79507)) (node (lf 65368759) (lf 7191378906877996) (lf 65368759) (lf 65368759)) (node (lf 45651) (lf 8315213211259918) (lf 45651) (lf 45651)) (lf 31779385))) (node (node (node (lf 5509637) (lf 218399) (lf 5509637) (lf 5509637)) (node (lf 48057991) (lf 15421668114516) (lf 48057991) (lf 48057991)) (node (lf 8740696625) (lf 7895344989902920) (lf 8740696625) (lf 8740696625)) (node (lf 30257029793) (lf 14317315465264) (lf 30257029793) (lf 30257029793))) (node (node (lf 105099) (lf 214345) (lf 105099) (lf 105099)) (node (lf 49636013) (lf 8741136799678480) (lf 49636013) (lf 49636013)) (node (lf 5911824443228325896) (lf 14525088692272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16267923017) (lf 6697972254930982) (lf 16267923017) (lf 16267923017))) (node (node (lf 9716662359303172) (lf 221561) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 64317077) (lf 7190414955148318) (lf 64317077) (lf 64317077)) (node (lf 13040393801) (lf 8596687384761352) (lf 13040393801) (lf 13040393801)) (node (lf 62247633) (lf 8319479992864828) (lf 62247633) (lf 62247633))) (node (node (lf 96917) (lf 14594746656812) (lf 96917) (lf 96917)) (node (lf 8471737907) (lf 17066889341998) (lf 8471737907) (lf 8471737907)) (node (lf 102039) (lf 8316450161850382) (lf 102039) (lf 102039)) (lf 65918651))) (node (node (node (lf 3936775) (lf 203051) (lf 3936775) (lf 3936775)) (node (lf 61170341) (lf 6062589015505936) (lf 61170341) (lf 61170341)) (node (lf 13288409755824) (lf 14522662278152) (lf 13288409755824) (lf 13288409755824)) (node (lf 117443) (lf 13494292351036) (lf 117443) (lf 117443))) (node (node (lf 10611334667) (lf 212309) (lf 10611334667) (lf 10611334667)) (node (lf 14910510631) (lf 14176633773080) (lf 14910510631) (lf 14910510631)) (node (lf 104011) (lf 16246165788732) (lf 104011) (lf 104011)) (node (lf 33481411273) (lf 8316179042037802) (lf 33481411273) (lf 33481411273))) (node (node (lf 14430743) (lf 21915261968) (lf 14430743) (lf 14430743)) (node (lf 16792833575060) (lf 8739901728136222) (lf 16792833575060) (lf 16792833575060)) (node (lf 54894225) (lf 8316999112361992) (lf 54894225) (lf 54894225)) (lf 65924851)) (node (node (lf 13078217176214) (lf 30115938350) (lf 13078217176214) (lf 13078217176214)) (node (lf 25145726619) (lf 17070110579758) (lf 25145726619) (lf 25145726619)) (node (lf 65385173) (lf 6625951826855956) (lf 65385173) (lf 65385173)) (lf 64609470))) (node (node (node (lf 9802355207) (lf 202035) (lf 9802355207) (lf 9802355207)) (node (lf 14376786475) (lf 14038120553488) (lf 14376786475) (lf 14376786475)) (node (lf 5840189336398889988) (lf 16246155302932) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576901) (lf 6485628801799204) (lf 27576901) (lf 27576901))) (node (node (lf 10884489737) (lf 213345) (lf 10884489737) (lf 10884489737)) (node (lf 20899323730988) (lf 7190826466705432) (lf 20899323730988) (lf 20899323730988)) (node (lf 11688645606021700) (lf 6694807132445704) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772939) (lf 6627329974497328) (lf 62772939) (lf 62772939))) (node (node (lf 9857679021583380) (lf 26212326424) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8668436978558102) (lf 7471616935095340) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108227) (lf 13490529536014) (lf 108227) (lf 108227)) (lf 31780407)) (node (node (lf 59064977) (lf 17067437518906) (lf 59064977) (lf 59064977)) (node (lf 49641133) (lf 8739904949361718) (lf 49641133) (lf 49641133)) (node (lf 63003) (lf 13491071125540) (lf 63003) (lf 63003)) (lf 209815)))) (node (node (node (node (lf 99973) (lf 206101) (lf 99973) (lf 99973)) (node (lf 84613) (lf 14595423774792) (lf 84613) (lf 84613)) (node (lf 25954186911) (lf 8739493974675520) (lf 25954186911) (lf 25954186911)) (node (lf 59095765) (lf 13079559568426) (lf 59095765) (lf 59095765))) (node (node (lf 11279883) (lf 215361) (lf 11279883) (lf 11279883)) (node (lf 14645746219) (lf 7191375148781584) (lf 14645746219) (lf 14645746219)) (node (lf 54365831) (lf 14523476500522) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 8386821859342372) (lf 29151847) (lf 29151847))) (node (node (lf 75283) (lf 209263) (lf 75283) (lf 75283)) (node (lf 48064147) (lf 7470927861274654) (lf 48064147) (lf 48064147)) (node (lf 28105870991) (lf 7329637663262728) (lf 28105870991) (lf 28105870991)) (node (lf 12885122300288046) (lf 8319479455993912) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41760395) (lf 15419376713758) (lf 41760395) (lf 41760395)) (node (lf 65368759) (lf 8739491290320940) (lf 65368759) (lf 65368759)) (node (lf 42567) (lf 8315625528123406) (lf 42567) (lf 42567)) (lf 17144231350488))) (node (node (node (lf 18098693) (lf 202021) (lf 18098693) (lf 18098693)) (node (lf 46485157) (lf 5569595485728784) (lf 46485157) (lf 46485157)) (node (lf 17070649) (lf 8740319682144328) (lf 17070649) (lf 17070649)) (node (lf 30256771232) (lf 16791216646192) (lf 30256771232) (lf 30256771232))) (node (node (lf 88709) (lf 216397) (lf 88709) (lf 88709)) (node (lf 6589011495) (lf 7258858749180952) (lf 6589011495) (lf 6589011495)) (node (lf 29180138181) (lf 16383601597488) (lf 29180138181) (lf 29180138181)) (node (lf 12674634408839240) (lf 8316453383075878) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 76435) (lf 212349) (lf 76435) (lf 76435)) (node (lf 48581269) (lf 7190827272011806) (lf 48581269) (lf 48581269)) (node (lf 10891858449) (lf 7330462296989704) (lf 10891858449) (lf 10891858449)) (node (lf 32005804240) (lf 8601229849581628) (lf 32005804240) (lf 32005804240))) (node (node (lf 81439) (lf 15419380383788) (lf 81439) (lf 81439)) (node (lf 5658706694147429402) (lf 17067426214958) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473621) (lf 8598062579612686) (lf 25473621) (lf 25473621)) (lf 59965))) (node (node (node (lf 37556871) (lf 216365) (lf 37556871) (lf 37556871)) (node (lf 48587401) (lf 11839089432592) (lf 48587401) (lf 48587401)) (node (lf 13288140267680) (lf 14527762571272) (lf 13288140267680) (lf 13288140267680)) (node (lf 118467) (lf 16380510395452) (lf 118467) (lf 118467))) (node (node (lf 21378702983) (lf 221525) (lf 21378702983) (lf 21378702983)) (node (lf 8468057615) (lf 6767926803721240) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 16795923703876) (lf 61709003) (lf 61709003)) (node (lf 127721) (lf 7331291494119466) (lf 127721) (lf 127721))) (node (node (lf 41759383) (lf 13426105548816) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 12530044394540) (lf 8470687271) (lf 8470687271)) (node (lf 30253882001) (lf 8388192490790920) (lf 30253882001) (lf 30253882001)) (lf 125557)) (node (node (lf 42286745) (lf 13426115510326) (lf 42286745) (lf 42286745)) (node (lf 8809175004832922) (lf 7894105623393334) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093657) (lf 8315214016566292) (lf 59093657) (lf 59093657)) (lf 49729))) (node (node (node (lf 9290325648739332) (lf 214327) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 5372024291182269986) (lf 17061789064208) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28641168005) (lf 28364587050) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 8174478674646052) (lf 28625445) (lf 28625445))) (node (node (lf 18702447682056) (lf 221537) (lf 18702447682056) (lf 18702447682056)) (node (lf 50684589) (lf 8738938850148376) (lf 50684589) (lf 50684589)) (node (lf 54893253) (lf 11291504691208) (lf 54893253) (lf 54893253)) (node (lf 8812479994762410) (lf 8316179847344176) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 29165431433) (lf 13426107645976) (lf 29165431433) (lf 29165431433)) (node (lf 94777) (lf 7049679344792620) (lf 94777) (lf 94777)) (node (lf 15725791765) (lf 16376747580430) (lf 15725791765) (lf 15725791765)) (lf 65400551)) (node (node (lf 7894515137982608) (lf 13769684059712) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 50690733) (lf 7261199774810170) (lf 50690733) (lf 50690733)) (node (lf 128733) (lf 16377289169956) (lf 128733) (lf 128733)) (lf 200969)))) (node (node (node (node (lf 99975) (lf 214297) (lf 99975) (lf 99975)) (node (lf 7394315783) (lf 14183643782220) (lf 7394315783) (lf 7394315783)) (node (lf 50691743) (lf 8739768852584512) (lf 50691743) (lf 50691743)) (node (lf 113365) (lf 16240655521834) (lf 113365) (lf 113365))) (node (node (lf 104075) (lf 200005) (lf 104075) (lf 104075)) (node (lf 14645746213) (lf 8739487532224528) (lf 14645746213) (lf 14645746213)) (node (lf 14112034373) (lf 14526160865322) (lf 14112034373) (lf 14112034373)) (node (lf 29150759) (lf 8319476771639332) (lf 29150759) (lf 29150759))) (node (node (lf 40708755) (lf 207221) (lf 40708755) (lf 40708755)) (node (lf 8527424342803602) (lf 12803044301854) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14321487285390) (lf 6204150064894984) (lf 14321487285390) (lf 14321487285390)) (node (lf 62770895) (lf 8386962519522364) (lf 62770895) (lf 62770895))) (node (node (lf 82587) (lf 13425307579436) (lf 82587) (lf 82587)) (node (lf 65372857) (lf 8739903607184428) (lf 65372857) (lf 65372857)) (node (lf 111315) (lf 6697694155796494) (lf 111315) (lf 111315)) (lf 17144228196536))) (node (node (node (lf 43324037) (lf 197927) (lf 43324037) (lf 43324037)) (node (lf 48587431) (lf 6554757911556112) (lf 48587431) (lf 48587431)) (node (lf 25954187953) (lf 8739907902151756) (lf 25954187953) (lf 25954187953)) (node (lf 54885) (lf 15966851354674) (lf 54885) (lf 54885))) (node (node (lf 73231) (lf 215375) (lf 73231) (lf 73231)) (node (lf 8468586023) (lf 6556133374842904) (lf 8468586023) (lf 8468586023)) (node (lf 29180138121) (lf 14525090789432) (lf 29180138121) (lf 29180138121)) (node (lf 61198025) (lf 6626779413372970) (lf 61198025) (lf 61198025))) (node (node (lf 55915157) (lf 211867) (lf 55915157) (lf 55915157)) (node (lf 64322213) (lf 8738939655454750) (lf 64322213) (lf 64322213)) (node (lf 11827525788405776) (lf 7331012052807688) (lf 11827525788405776) (lf 11827525788405776)) (lf 32004743344)) (node (node (lf 10069198377856014) (lf 26221245486) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25685227179) (lf 14594320924718) (lf 25685227179) (lf 25685227179)) (node (lf 25473609) (lf 11703824700436) (lf 25473609) (lf 25473609)) (lf 30726717))) (node (node (node (lf 39657095) (lf 219439) (lf 39657095) (lf 39657095)) (node (lf 12668049639560) (lf 7048713514014736) (lf 12668049639560) (lf 12668049639560)) (node (lf 101059) (lf 14522663851022) (lf 101059) (lf 101059)) (node (lf 120483) (lf 16793901000772) (lf 120483) (lf 120483))) (node (node (lf 14175577117830) (lf 217431) (lf 14175577117830) (lf 14175577117830)) (node (lf 5442533085787212814) (lf 6768201681630232) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 105037) (lf 16798746208360) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 8597928898754602) (lf 29153899) (lf 29153899))) (node (node (lf 41758343) (lf 14590444349456) (lf 41758343) (lf 41758343)) (node (lf 25684176563) (lf 14041878649900) (lf 25684176563) (lf 25684176563)) (node (lf 54891153) (lf 6624851509913614) (lf 54891153) (lf 54891153)) (lf 65399539)) (node (node (lf 21650813585) (lf 13219146793018) (lf 21650813585) (lf 21650813585)) (node (lf 96829) (lf 7261199237939254) (lf 96829) (lf 96829)) (node (lf 8741146621743256) (lf 8386819711858708) (lf 8741146621743256) (lf 8741146621743256)) (lf 199555))) (node (node (node (lf 9293625259201028) (lf 205113) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 31590275755) (lf 8738250581634064) (lf 31590275755) (lf 31590275755)) (node (lf 8036082504795268) (lf 28371402820) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62247653) (lf 6697147352768548) (lf 62247653) (lf 62247653))) (node (node (lf 54862479) (lf 209251) (lf 54862479) (lf 54862479)) (node (lf 98993) (lf 8739488605966360) (lf 98993) (lf 98993)) (node (lf 62241485) (lf 12253577372680) (lf 62241485) (lf 62241485)) (node (lf 28625453) (lf 8175717235849264) (lf 28625453) (lf 28625453))) (node (node (lf 7612490269928596) (lf 15419375140888) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 16257413657) (lf 7894104281216044) (lf 16257413657) (lf 16257413657)) (node (lf 6128982939130169364) (lf 6696319766251534) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 126695)) (node (node (lf 26147) (lf 14182435036224) (lf 26147) (lf 26147)) (node (lf 8740697647) (lf 7261749530628154) (lf 8740697647) (lf 8740697647)) (node (lf 108187) (lf 12666705834022) (lf 108187) (lf 108187)) (lf 208137))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69f886a7c89a3a0039ed669483fa425909a3ef8fc643d90821c1844a00191f669d865a3c79ab17c8da7e68e86a669d864e6a1865a7b6cf6e6ac454b1d6854947dc00e1399ed668e9a520fe9fb63208c8634e84f26a9909a42784a63f18fca69f908243786a67cb84493eec6227cf844939dcfba006477f0039a521399a6e19886466a19eda69d400f0039a7e1399a6e39d885e6a5886a6a1877e10984023f3c13a1404e7704e8fce68e847a10984e6100850a3758de239d4fcf3f39a96109800e69f840247d86a669d878a1408fce6a5800e69f91f61a99a761e286a21098402010863e32d850547dc13a3f39a961099fb61399a6e10085021428de26ab85865ad882a5ab50e32669aa9412c0c21428ca611a4fcf04e8fce3ef907e41284267ec504b0039a7e1399a6e3758de26ab8e76163847a68e83f61ab8d3e1134fcf1099fb61399a6e10090c204e85de1639f713f0c58e177461f0fd86a6187400f3f08de20034fc312984e60038dd639d400f00384261d68402141466f3f08019003d04a0038549154c38e684454b11c9a3a0fd867219b9ab267a8e8e08c8625003c47268e84e669b8402003858216199e26ab81463788426142400f7c8847268e90da3f190820fd84a66a98d3a11480aa678814600390e23f391f61008cda3a38c8e36e850a15285526a19fbb3df9aa97edc5161399a6e1009fa26a1851e14e9a526aa813a2665fb310085097ebcde63035fab04d813e0d98c0e7e9cdce3875fa30d49a117e7c8be241c9fa2415f9b22d8cf22bb88e17e5c67e6ac5f933ef90d61885f8f49890d5412c64669d4fe73f990497e2c8be2415f870338b657e0cf4e3aa523b451922a48e5f7f3428d163a05f7b08c8e8e0ff913a4518fbe3f390d640a923a1888eb61be825d7ddd2664315f6f6ab99e2051918d7dad26241f50873f2908547fcc8e3f791fd7d9cdce3748c0d7d4da5269b9ed615c86ca6a55f4f177907e49890c17d0c7827d45f374999099139c46e1395f171d8876a7d39a75266cdd614244e77d09ab21399f69186c232186475f1659f1669444e71399a967d09ab2266875e1969a75266c55a1399f6e6949f426ac9f7668e849669f84e66a586ae7d09ab20fd9f3667a8146678849e19680aa6a99a7626682327d95f7710087be1409ec619683261eb5f1716c85ae7c55f731428de26ab5f6f1259a7e1399a9668e86ae7d09ab20fd9f3667a85961d8849e1969aa669d8d3a08c844e7d9df3e18644e77d09ab27d9867e6a19aaa7db9a5214b8dc268e83f67cd99ea1259a7e127865a6a99a7634e8cd608c86a61d9861a43690de3f18fca420909e11384e613d5f6f7d09ab268e9f36156849669f8402022849e1969aa669d86a604e99ea69d823234e83f662b850a1408cba37a8de21d687966ab861a4368fc6420844e26685b602699e2015824a2d7839628e81c97d9df426ac9f667dac67e6a15f671ef9f426ac8d1e156849669f840262b8e626a99efa3c99f666948dd6141850a1e5879a0548c0e3108e1d7d9df426ac9a3a0fd9f3667a849669f865a69d82321a9876618687067d8d0d649890f57d0da3a7d09a761938f6e6a15f5f22f809634888fd7d6caea2bb9a9a7d5c8be0258d222405f53375850d7d3c64e6a15f4b41f8fbe40bd2023594fd73f5902d7d1d2624255f431259a7e1a983f63a39f3667a823218890d63ef92021279aa63368f2234e8d657cfd0827ced2664365f330ff86a67cc5f370d29a117ccc99a7cbc00a1885f2b00c85097c9cb9a486cc3e2c551434919141139c12e67881fa156812a022817a26f8d3a16784e66ab8e4e6aa8e064868fc64818d663c98f1a69f9f2319c9ab1487d21e7c7d24641b5f1b37a81521435f176789aae0519f1337885097c3cc2e2e58c697c2c7f63e75f070fe80aa16684517c0c1966125eeb2d18b427ba5eff40081c749f904d070c1c200c81c57beda8621b9a7d7bdc0a234e845169acb3e0c89a4b0548c0d68fce9a3408ed5674d9d268f9a4a15d99dd68fc58a15c99cd674da6a67485a268f5ef30528c0d7bbc14637585117bacc627b9cf927b8cc0228e5edf2cf8c0d7b6c51e1d996b1458d2324585ed768e9a6e15b9a517b4cba62ae8c6906bc1ae7b25ecf2ea8c6d7b2c31a0e65ec737985093a7cb663038e9e3d48ccd7b0c7b63d7cf5e3d68ccd7a4de920ea9ebf0cb8055266cd3a115498f2668b422635ebb22f8b0a34689057adc8be27b8d220a3890555bc19255b5eb33778dda3035eaf2ed830155bd566066956d7aac31e0c880557a9d1de35dd2724674d7335d8c7a35c49d326889d17a8c9b62925e9f100840613251872d98f863034fe33f891857a6cf563e65e9726a8a01463cde2144430b140850a0c98de637a8c0d0bdc30a2d282f51eac94e2368a8644f926646347a71ea8c0a1e95e930ad832a0ea5e8f0cc839d7a2cb5a2d181222644bc31d083012c8cace2c88bc22be5e870c6839d7a0c13604f8c0d79fc3fa169876213b5e7b0fc841d) (ReplayFast.packedGroup 6 0x62b89fe16e84ea04a812e1d799e116ed8ae11687921e389fe1e29a527d6840e16e803204c99e216a859a6ab9a3a35286ca11a45bb1d785ba678475f07e9e7e05e45bb16a9099116c5ba0039a2e7e89a861499a5211685ba7d6840e0039a2e1e0813a6a1853e43845bb16e8852116875a1f49a8618ac77e01645bb116875a6a59f5a103800e68b83f216e9a5218a9a3a1d79fb2322462b121800e68b9aa633885ba694845a7d6862a1d69a96103800e68b83f21e1846a3529aae37185a641b47876a58f4269f80c203299e216896b65ab88562029a8658687860ea45bb1169a967d68f4269f840e1e087a26a1885618a96d61ab9a3a5ad86d26ab8fa216e8d4e7e546d33528de27ca8469116da967d68f4269f840e003845a1329fa26a1885648285fe5ba934e1d89a5214185025ad90da00c8022051881a1b49e925875ab337389fd31ecdd6141445b7d68f4269f840e0039a2e1219a3a1ab875e31e845a6a188626ac8705116c40e7d6875e3d09a7e1ab800e68b83f2482805a419926241f845a1139a5234f9aae37885057eddfa26a15fb349890660165f9715299e1482c00e4829a2d6accf1e1949ab131ec3f243d90fe498922a41f9072113844a31e80021085f931a88f221c25f5b1579f591b3c2ae1b3884d7d6da861589a9b3dd9aa9435cdc616a812e13c455311a80c20169066498909632a84623529aae37190d66a59a9a01085516a6c40e0039a2e0fc863e1d684f604a8551426ce4e6ab405b0039a2e0fc80593efc0aa16683f23ef845231e8c821069a9a7d64fbf0fc907e42092624999066426841a31f9f59016c41a3ef841633b9ab20169aa9446d22a4465f730fc8ce23c9841a1c1906a49990f97d6c12e16684f17c8c59e34f9f217d0cd3e38a5f3f30b8b157b6c146142445b41f90961165ebb0d99e8179fc01e154c55206d5a9b7d19065452d1d645259eb7da906527fc9ea27f8c0d490c9e6303523734e8d6d482c52614f9a526aa813a3759115116c5961d884ee13a8c82001845947dc9f63035117151850d437c8b62bb88dd41bc4ee427924641b8419436c40e3298cb611a803618f50d73719e7d3f7d06a7dd85dd3f2c40e3f244e710384e63f2c032010846a32a863d139c40e3f2846a00d80c218f99e232d85761394fcb3298d4a1449aae15e9a51241c40e0039a2e145851a14d9a526aa813a7d0405b343800e68b805a01c806a6a699ea22f8b0a2414fbf0fc8cf61064f43190864a7b69a85322d09641f84ee13a8c8200184511dfd06e49191161f344e71449a51138cb9a2d940173838ccd004c0927ae400f1098016320801211c9a7e0039a521399a6e3d084e215c877e6a586a27d49a767dc9a8621a8c893d0c01211e9aa611c9a7e7ed8fbe6a1867e6ac8f223d04fc73f792413efc4e669b801211c9a7e21a80120058c8231f847a6a9847269f9fb61399a6e17790ca3f28f264828d65005c01211e9aa60058d2e6ab8fbe6a190da437865a6a591f61b2875a1df8fc53efc0163218c7a004847a6a9847269f800e69483fa193867a19f9a7667a9ab208c8f227cf877e1a886224358fbe48092367d68d717cfc01211c9a7e11e9aa619f9ab23c89fb63d0d6ce3cccf322d18f41005df3e6a1864e69d80161df86a27dcc00e69483fa19e867e67a9ab208c8e8e7e49f71005df3e6a1864e69d801211e9aa60039a520fe9fb619e867e67a9ab23a38cda7dc8fbe42591f213c80163235f73004847269f847a6a98f22336920248d8d6e7d6ceb624d9f597cfc01211e9aa611c9a7e7ed84e669b886a436865a6ac8cda3c890de6a586ca1df9f2f1778d664329f17491920947dc0121b2877e11c9a7e11e9aa66ac8f227ed840235296ce11a803618f8ea23cc477f004800e69484e669b84021df50df0039a521399a6e15c9f163f150db1399a6e004847269f886a1ef800e6949a761d98fc615c8c8a6a54fc71399a6e004847269f886a0039a520fe9fb63eec4ee7cb9095322c43210b801211e800e6949fb61399a6e100857a15d9aae6788d4a030846a1b68c8a3a09fb64cf8012352843211e9aa611c9a7e1008dca3338f265c08ebe3cc4c8b20a934e7b083370ce8336015477f15e85766ab861f6788d4a152c0c211a4013187864669d8426004909e3f290de187800e1399ed6152877d004da3a18784a66a98d3a00384e67b59a527ed80121d986626a140130fe84ee13a8c8a00180121149f3e189461f00384e67b59a3a69483fa7ed9a7e3ee91f669d86a611390823f1909a4369f726a187661878c8a13b5f730039a520fe867a67a82321888e8e7e551f71939a861969ab27ee84e61338e466ab84e669b800e7b59a7e47d9fb66949a3a3ee8dc67c89f2f3ef90c21775f230fe907e425845200184f147dc4e621d9a6d3eec42632184e60039ed668e9a520fe9f227cb9a86193867a69d99ea47d82320018fb97cbdf221398c8269f800e7b59a520fe9fb669b886a7cb84ee7c59a965ad883a5ab5f2f1399a6e)) (q (ReplayFast.packedGroup 6 0x18f5f233bd9f21163c40a1635f1b1029f197f2cc360f79fc9827c3ba82782e582bcd5a3cc60ab3e58f9e3d48f4e38e882262b8f31829cbb236aa0a33ba8f3d827c2965874b172e78b1581be06e0b74b1730f8ada0a38b15826cbee0da609705a9709824ca9e2ac970e5c2890e233895d823c0560ad9ec9822c3722f68a152a5c91e2a589952c5cece2c560875b59f6f0a7877f2e18c460b99f6e1df608336a8f2d364c84a364607f0a786b909ccc3e0da828a09ca07b05580553aecb9e4d1934e3ba8f363cf8eba2086077442905181ccaee65c606f0a796d581ad27a45cd1ea45c60673ab8f313eec90e274895e3ee9169818ceea1d2a05f3cd8f3e3af8821816c2ae7f060573e99715814cc4e0a58375813d03e0b9515f495915d0bec2ae0ef811a0be604b3bc87323cf60473908f923e6a0433c0884d80fc84a139603b39081b23e48b5a7ed603745d91552bdcace2bd6033243896180bd176400602b243970d809ceea3cd4fd300691d63f460230a582dd7f3ca4e2998a725c39fce5c2601f2479f5146ad1ea46a601b07b901744d9015402d03e402517749f9175266c40a266512f40f912d5cdd4c629997352c3cada2c3475f2b6875d805ceea3e550bb48c90b97efcada7ef60130cc83a9803c96a2d9600b2fb8bf21eb60072b38eb22be60030b0884a7a15fff0ac871a09e82fd7feca320705ff718188ad7c9cada7c9510b49c91097fccace2338af1439d27e4395fef2eb8c6d41fcc3e41f5feb3928f917f9c90e46cd27e46c8b397f8cef63bf8ccd456c3b6456883e2d88f95486cada4865fdf2ad9fdb2e98c65460d2324605fd703a82e57f4c73a0bd5fcf390891e26a8a397f2cac231c5fc720f8f567e08f957f0c8467a35fbf0a08b157eecae23035fb72a78a457eccc322aa8c657e8c8ce72d5f972df8a763165f832d89f7720b9e8d7cfcada7cf506344d906143bd25643b5f6f478903f495903d7d6c9aa7d4ce4228e5f4320f839e3028f950cbcc460c48c5a476927e0a5881a0cb515b20f9e85413d15a4135f2b3d48f4e3335f232b89f817c4c5aa7815ed73d588463e85e932b68c3a2c55e7f2b68b152c3c8e62c35aaf71a9c1e1679bf96aac0d60b94d930b08d916a9cada2c35a9b0f78c6d6a5c2964114d930ec9e85208cd922085a6f05f81e9694c6ee3cf5a3b38c98af3af8eca333526f3af8eca468520b3e491a338c8e3a333519f2ee82fd456d27e476432f413837506bc2be06b41ab0cb81aa0e6511f0f5906d322cb7a2b38c89438cbb2426cdaa3cf50972ea84e941fc27e0da44eb0f88fdd09dc84213a426b09d826a015506f30d9ecd417d27249b504731388020c483753f7cc3631b4fcf4678fbb49c91593d0d2564684c8b2be82de320d19e49c9039241cf563ba885720c8f95209d19e49c9051208ceea35e8cce3d48e323e447a30ac82fd1e4d1ea417478f413927e44947873ba8ece1e0cb9e3cd477f2e18c59107c07210747632e68c3e2c4475f30e88e62c4462b04e9f1115ccd523538b6513acf56139cf023e5445b47a9045016c4e618a805a3d09a7e1169a6e13a9ed613bd06a49990c621d85dd13ac4ea67884e668e84ee18a805a4199262488845a69b840e05185124638dba6ab84f71619f4113ac4e668e84ee18a805a419926241f800e68b845a69b840e0fc85823ef80aa694845234f9aae04e918d139c4ee18a805a41a9266481906649890961169a6e3d0840e0039a2e0fc84ea6a586ca13990da3f284f614499e2694812e43584f21d79aad13dc54a13444eb7ed84f6694845a69b84ee15c86a2139862a016906649890963d0840e0039a2e0fc876213a84d204b854a678462b1169a6e0039a2e14c89066a1458f375813a155850d15cc45a69b84f669485723d09a7e217800e68b851a0169066498911e20887627ed44f73d09a7e1169a6e21784f604e84ee1169a6e10385021458fde016458b7dd906913dc4ee1169a6e103858e1629f6d13bcf4269f800e68b845a69b875a13b9a9621784f669487826a1853218a454b351854913dcf4269f845a69b84ee6a5885e1d6800e68b840e0fc851a15c84f6016906641a926249990964478c8a43184ea68e85da04a812e35281ce67880c211a81b61a8836e20944f713b9a961169a6e15c800e68b851a3d09a7e217875a0fc9aae3718fb913bc75a0039a2e1169a6e0fc878a694851a0169066498909613d9aae15e8dc613b44f70039a2e1169a6e694851a016906a4999206419926242584f61d7cc7e3208dc26aa8f4269f8e466a9861f3c98d6513dc45a69b800e68b9a52146840e0fc84f613b812e7b59f5218745bb0538c0d116c40e16e845a4829fb5116c40e7d685ba3f39a521169fb5154c6523cc445b3dd9aaa0169066498845a103875e07e8e4e6ab8dc67c89a3a1b280c2154475f3dd9aaa016906649890960039a2e0fc99e2435909916ec45a1de9a866a6845a1e29a520039a2e1de9a86149875a016906649890961e387927d683f2) (ReplayFast.packedGroup 6 0x5608b8600494ba29c8c5a477916a499a0868285267035926626588ca24789d25c3609336b8c1e5608b8600494ba5c28a7231691de35d87468249706233a0662bc609300494ba5c28a721d18dae5608bb23078b8631691de35d8f323ab8af22329f96261603b5c5801252ea03a7f3ca767f3970580ed71680ea045823c29e1be82e580ec0120fb800e5c49716307958252ea03a3aed70603a8eba821d5821bb872e821603b2e7834a1d7400f5c5a046310831a0034f3b2438a15003c74636b8c1e5608b8631691ee405801252e93464d38f3a5c180ea3cc800e3af8eca3ba91a28178e7e3e48b421208d567ca400f00494ba00384d27e8c5c607b4f3b36b91de35d8c1e5608b862ec93464d38eea3ce8eae2bc88ca2618b4e2488eca62b9f2a488c9ae30340137f280110b1c2c64884a972ea8c65004c0122939716180816a5c28a6a29597065c3811e36c8a962638b9a0239f8a3448e8172dd16e46941a306b81fe055816282340130048ac20685c8b0a38ed56a6cbaa49ccc366a652470ad8055068e0565c5971a0689245498cb4a7b25247004821a49187465608b863058c5a4778d762be8af63ab88ca4989706233a095498cbb236da03a26441a35c5971a49195825c681a20b58b860048c1631691e24578abe8249705068d24600481a25608c161d19262680877e08182920a59eca58752631d18aea0358012068816a36b8abe1809c925c192622549c89044c30e0c9831a5ba961e2058375004c1a20449f0e5c49fa26e4a0e65c6927230c970a3ac9cc60049cb6233970681bcba631d52730688c72044c1120689b9249ca0dd044d2725c4958283081a24d1934e09382d66848102044811e83a86fa5b59eaa81b8b4a055805618bc62e09260eb068958283082d60939a12047811249c97125c68b9e81bcc3e2c49e7e05a927f34688fd49cd7165608b867e892728308c1631691de35da06d49cd7165c692727e88c165608b8683086ee0689a12316811e47791e25c18d76457903e2be82da3ab8b3649f52735c6971630595822e18c5a03592727e8caea83081a256082d66848112047970605a970a23e9fa1839cbaa31d60c3068a0c2838cc3631c60df0a39711836de7a16285e9835c9a228560d32f68a15830d716830a045833c2b609260cb3f3895d831cd4a11a52734778d762bd927282560c3068874672360bf3f491c182bcd0623f4c8332082d9822cc2e2e58c6581bcf1e2be6063307a0b1284c9a228460473e99719068c1a25c683de815603b2d68f39807d5821bb872e81b5f972d68f3d7adce7643d527f82b896149cc8ca2339706499cdb626341a308881a1498c74649484d236d925734188f5494c43210b9f89068c1a22c595820f797162e183b258782965c48c1682c877e47886ee40f82da0938212016800e1a296b61f8832e5ba41a30f797160ec961e36b860206892472c59711068c0d65608b86305a0b247691de071917635d81a205a97065c288ce2bd82d61d19e267d784d1068c0d65608296073934a4d089362ec8db62a58996263970e24288ca47e8af606781a219bc05e09480f219b8fed48cc91e261522f30b8c6d48ac8f26a952230ae8055485c9ce284917645951fb312a0891eac8b61ea51f32eea06147ae03a811430b10283090cbcb860cb51d734b8e29474c08a7ad51372a4a01d445cc467e5441f33e841d412c40a4124c7b1028c791b4c40a445461b10286d10ffc3fe186437b3138379112c3f611246230ff8621189c3fe18944530fd8451113c3f611344f30fe84f113ec3fa13e48db22d88d9237c8b623748e322d88e12bfcace2bf441b0fc8419285cc4a2854afb2b38af92bccace2bc438331383810dccc4e0dc437f313837d288cc4a2884a1f3128a1d284cc4a2844a1b3128a19108c3f210844170fc8415444d136444501b47a9019404d1ea404502749190253fcd2463fc466f499866d44fd26644f5023499902141ad26641a516f48c916d42bd23242b500f48c900d454d25645451cf495925146ed27246e516b49c916942ad27242a51bf49f91bd08dd27e08d510749f9105448d12248b51cb4489215453d122453491b4758919465d1d64654ffb4758ff943fd22a43f502b48a9029323d2623234e774988e75471d2624884c8f47c8c8d470d1fa3234be34748be146fd1ca2f851bb4738be12ced1be2ce51b74718b39454d1ba2ce501b4708b393f6d1b62ce491b454891908dd01a08d401b3f6801982ecd3a115c3f611560b70a88377313837582ccb86316cc463164b0f2e68c3a2c3604b2eea0490becbb60be47632b687617e6c06e7e6454b1018549435c3fa4355edb1029ed918ac40a18a5eef1029eed7b1c40a7b1518f102918d23dc8be23d490322f89013aacae23aa424b2b9824911ac40611a450310285012c6cada2c64b132b68b1126ec8c626e48fb22f88f923fc8be23f49332308931144c40a14445071028505143c40a143450b102850968bc00e68b5a770169a7518fc40e))) (q (q (ReplayFast.packedGroup 6 0xf692964d496e25b696d23058a765ab56b31fa889d52ccc16316535300389061cf8ace31394b229396b20c494ba41493524db93665caa0ca3098f4a2988b4246e973a2679f514d4ca4e29d8a7229993564d4971e5c8a0ca26aa1895acd6ee29d96fd52cc00e24194b252e81c6476905a4038c26316972a03a96ca06481e152cd6ee5bf8c2644591da07196b14a6c1c647691154a5cace31389063ba93464a5929a52c94be52d8c163d2831252e905207191ba476899e3168a4e297873e530a05e862ce422d08a39861ceea860c73e4384da33688f3185fd4ba241957d7e8dfa222756b30a596b25b496af0cb96ad5ace17a52e96b14b6cb620ea52d74b692d63ba890655f94ba55e883a1c98f963e7a0263cf8f523d38d423408ccd85ec81e85dc1920df61737ca8f9185bc31285ac81a0de5ab385396e65c08312205a051369cfa66ac4d8f3638da63336167343a1633728ccd857c32e5b151c3470914a236615b36988ea26161573d587ad854c1925b2534b065934a286614f0ed9635852c1960dc61473108c0d850c83a7ca8f9551cc3da51c5ab30f694cd26bc9ae3108a020cf9ab152cc3da52c549f0f683b6527613f84f958e2e1974184fcb7a2db95914d1c3da5324fdf0f694c5003d3460038bae3f7800e0f5934584ecd1223f61233e48f9638887f68488a1d84dc9322d961330658f3984bcaf272d89dd84acc222749cb62bc61273d291bd848d18a4188379587d61e0dc611f34688f5846cf563e861172478a39844cb5a843ce423e4610b26891bd841c08e23e571b2d882fd5c5c08e4d3cd1a24053475c5800e4d1934e3e991f25c661032438a1183fcbba36ba0fb1d58f3d83dc0c211a60eb243a0e97a5ca8e7a560cb3baa05d81bd04e316411704582f506ac2ae06a81ae09a60673ba8f91811cb422d78301807cda23335fcf3489f897c2ca723165a3f06581e15c4ce223e7570f1a29a3e1a7570b46091e55bad6ea2be57072bd96eb35d91de316561f2cd8a15560c08e7e254bb205831282d534b2f6837148bcb9648b534302d84c13c3cb5a292493b212839d234cdae3cc401302388fd003c00e293893a004a0e25c540130049fce52e400f24e95820038b6a2de8b865c4922e5c5400f24e800e5c48c3e80797162e58c6d063c29606582da061d03e825411304c8179003e066309893a81b818e5c1800e30d8c722aa8a9a5c2970e233890e8328af1003c18e5c1a066044961e81b8c2600494ba560934a4d0971631691de47b8d764058af22be88d223382525c28186003418f24e818d18bcb620e741138198c262b3893a00494ba5608c4e0a5a06e044971630d9eb67b397065c68c722aa8a9a5c2970e233890e065862e8258f0e45441135608c26819829681b8c8209582520938c5a4778d762bc811281152672a49265044d1ee40591da07195820a58c261df86ee4d1934e3c28dae83d9706233970a31081121f896ea3cc83123af8eca3ba91a27c2a05183dcdae5608296309877e1bba0c32eca0a181bceae3ac971a815cdae815606724e801252e958203a9706063deb606360571d18f317adcab681b418b2438196062a095320cc822be418b4578961060d15e2574113560829624e801252e934a4d0836a04481e21c181820629eb5433cba631b4efb0b08f0221286dd24ed58243397062e3801252e80ea24e8a4e3be971230fa0565c58c622a683ba5c3961e24381960a5a096457903e25782da232824e2c460573be9712807cb168114efb3098efa5c68eb2815958243397062e3893a293801252e8aaa2a683ba5c2970e58788ce24381960a58af23d0a0953becefa80797153becdae2b3958243397062e3893a293801252e8c622a683ba3be970e5878eda312890e0658296830601f36b8c2656090ce5c18b8e00494ba03a893a293934a4d08c5a1d191de47891ee3cc8d7680790163ab82520958af2233970a061ca8e061970d3c1c4623c18d55433c93a2ad818f5c5a0462ec8db2827418707881ee063818606685de3f490cd807d5822de903e3d0a01e8198af983cc0ae04960ef0a5a0eb06591f9839c846837cf563e5609f3ba8ef980acf963e487f6388837e2869f5b46090595b5c9f205e4f137e589913bec7463cf46333be86323aa4ebb7a0817938dcb3a4588961259c9b238d8a3924eceba00494ba5608c362a5971a2e4a0de5c180ea24e970a29b8c2a3198b965c48eb2233862e2bc8f2646b8fe6827493b560801252ea0de5c180ea3ae8c362a5971a2e483ba58782963138c662d08b9625997122b38c263ac9f5a5b582765ba83120dc9052415905a35d903e4038af20b98f12454893a0785f5b2e482963138ede823903646c9f5a80a60df3ae96b730d9fdd3f3ccaa3b5496706496b518bc9663f38af10aec2ba18b60c3454a097415917e47e609330d8a95821dfe23e4603b01d817a00c812528ddeb228d89b9499c91e28f4ebb5c5a0465c58c1e560801252ea03a5c28a7282497122e78eba36b8c1e) (ReplayFast.packedGroup 6 0x41d623b59d88ce59a623737084f188cc6461eb622f5de8196535622b0a08ed5889c09e03c622367aa1fd887cb7e609621b028a1f5885c0a2115621307381c1883c34a1a2620b29c8a5a29b9865881cce234b9f36106620334b8d6987fc0aa16da1f587ec73613061f734f845187cc13206e61ef051918d52ccb6e52c61eb35aa1e74729091878cbba3cf61df0189e79876d21e38140837d788fe02084d1875c9767d761d32438a5e28561cf2d88f923e58d4a1b5846938fce3e24a8a39872cc3a26a8a8e38488f2280497b25e8d06020890168fca5a68f525f2dc925d08fccfe3438f2d050c23e0508055871c13a14461c30208d0625e88fd762c27e2c4571f181971d741dd0676c9d261469dfd741dd06147853273b5d07741852676261bf3908ac63a061bb1a78243090863d73fdd8273f852677c56eb2db96e986dc73622761b340591ed86bc3c20e7504f2db904d86acde214161a714a9b99868c4d62069c2d83dcd4a83d619f286a19b2f18c59865cf9a3e78efe7ca48ef36c88ed2f4cbd245461934848d69863c40610084c5862ce422a78e7d809ca8e809617f41691824158c4e065890e4548bd228542df2e482dd857cdb2265615715c84691d7cb9a1d7615337489b9853cb9a265613f15d8592710612f1609c1583ac83e22960cf021808e2c45ebf33f84c509cdeaa09c57375cd83a60e882be7af60ab7f88f9d81ec13206f602739089aa39f8a3a3608d9a7f9cb5a85c5fa32a49f733908e7d215cf562155f3735a9cb747290796dac31a31083696bfcdb239f5af30cc83a16accb4a2d789912c8c11e2c85a77058a0790cac32a83357370ad9e855c9c31a0da571f0f688a55bdcd6a03c96ef3fe92115b7c9a228656db3008f99491c2be4914aaf30c8aad5b4c62e31b8b462d29f4118bcbf22fb883e18b96af20f8f9558bcc4a7f9557f30c957d2aecba62ae8c7538dcc4a2438e352abcaae31c560f1e490f14d8d3620e0525f30888ce84b4b830749af12c8cdb22af898d2bfc51a14d853276d4947149852a78049432e0960d24fcace24f919a46b8d7646c8fe649382e22518f2924fcace2c88afe25082e240d8fe646c925e24f4943250895246c924a3ca560f2dd8b92583562b3088af9589d6122e19895588cc222769cb62be561b3c68d712bdc8ce2bd558f233a129562ca9a31c5587155899955fcaaa31c491f7cd90c523bc91e2a489951d8c326855428b23b828a1d8504f41394b155ecbb236a8985558ceea82a54c3351846952fc02204954731cfa025006d14e006504b0519049036d1fe03680194dacde214240a700383e202953637d68a1d4d4cdb23a0534704e850940eca8e2904da72318c0d269cd1e3b547271cd84cd029c72600380a63f78f02003883a1a883da0ed89a64db97424d9934658c974a3ac82763e58f9e5bf8f4e39091a25ce96ca07081962069b6e3478d021c49afe6da9f726cf49a73c0883a0f683b6269962e30782763e796fa390973685749a72698da63058f0220e82763e78e423e99039496c7224a5503b5cf97025b38a660cb40a70298fdf5648fa656540a70ed80a658c89a73e9a14d029e13e313829602989a65d093465b8972a5d28ace30986fa3b780ea3ac82e640d903a11691b235d925a2bc893f24f8f29269c0a60a5a13e2698fde5d197265b78c1e4d849a70f68da626993514d8ca7603a86fa1df535351c8a763e9972d269c2961f6832620c8f567a68f961ec87ae38c8e422d4860a142803200881520498c0e3108ac652f94b269d91da03a81c65b6a17a5ae40a70a58c4e0f683b684f89364d493624da97424d196e25d28ace30986fa3b78eb2322825609494c25bf83123d294ba414905635d91ba473903e4548af22678f2a0b980a644d8cde34d973a35a89a64728019530c7ea0c988323d59e9a1eb8e4207096ca854881e6cf864a6db53534d4949f3e997454d4cda64d4949d52dc9aa44d549f51c8a4e29985fe36c8e7e3908fa65cf547352c91da0718fa66ac53531f688324b5c7364a5c5fe227472700383b684f8726563959251c95623058eea241957e0c48f4a4a5a17e4b5957a2ec883a5618f9e29d91163888e42476958a45d890e0658a1d4a5cc163118ace41481c646e91da26794b24458a665619136562472700383b684f8eea4a5872620e8f9e38893064d4963258b949e5888c1629d911639091da58a961a45d890e0668a1d4d4c9064d497423f797265be8c1e29da15d4d4ceea3e58f4e3e789060f6935253094b652fca7629994bd52dd4b652c54c34db936646888223b28f3152dc2963e791da47b81c640594b60c4837206594be03a87ea7e854bf390972152dd17607196ee83a8e425bd53534d194be52d8c1639094c252b8a5e0cb53073ba8726438529700383b684fa1864a5963258b949e4c1930a5888c16445874e47785fe36b8d763cc8eae3af8eca2bc91a22338e7e39c89f2589529700389064a597423f797265b796fa307929a52e52970038906)) (q (ReplayFast.packedGroup 6 0x2c664af348890192ad1224245e7f2c4927e79f411709e8115929c2a2202837d928c40e10186e9881c532881649f103840a1e9649b2438a5225764973e4a30e46863eb2d68b4636ca3e9924ca5606996dd923c83a8e4648b3b08631921e0761dd648302b805591fc062108647b27ba1057bfdefe07a647717481e991ccc3e8bf4b1b203974d23cced223c8b191e8c28e7c9471b1c687a191bc7e20c9836991ade8226e646703081b57badeea3908a9a2fa8bee28ea4632d68f91840ca528406007309a005917c8e6762645b2d38c0d060c18247864573039eb226e645345d9349913cabe3a060d7295a0d5912c8ce911cb763088af1910e426303643f762808e8cd643b04888ed90dc54e8e564333c0884284648f734488f51cac2b21ca830190bc84e3e5642b064819656764273d5a3561eca42337a89b9907ca5a274641b3d78c0d2ccc1962688c2a31383122008f4a0dea3fe4148b3246e64172968a1584cca6e268a131904cb523e45f3f2e59f3d903ca6e07b640b40081e9901d00207960cf2328bdd2f1cb968338bc50b1c15a0b15eeb3908a9a5629eea31963ff313a3fd900cf023e463ff2688196296a31e0dc8b2e8fed1ba4145a4b69283098fdc69e343a3013f4cfd242363f345288dd8fbd18e249832230363eb047899546fd1824694a13268917646f8b2e284638b390a3898f9c46a24a8d4a29263e312f854a13463df04c81b68f6c01e05e63d704ca3d302b81b58efc7368ef63cf40281e986ee1ba1a363cb04c81b58f1d34204384d12f1cb967cf927e2f749df0d08c0d249c15214444e324984e1275c9d62f189dd8d6c9b230360af20ca35a31b497325ca0ad801cb7680163c30c98f561ec63bf17e88ad8eecb462d286dd864cb4a2d186e28cca1918ecc1962855c978ec9c958edcc9632d8ed58ecdb9a0b59a198ebc5468e5558334695818eac296852634f30f86728d363a73c08f9d8e8cd0e3448b198e7c7c65746127313a1258e6c926265571f1f688325c7639704e81798e4c60622a638f40f82e18e2ca9e290638730fa34f7c9a34d8e0c1c62b5637f3438ed5365ce42365637b08c86258ddcc3e30363733ac925d864c45e01548bb22ea191821cc3e2c64d9744d9fa230089b2365a0858dbc8327a653434d084d1892c81a892636b20e889d4d0d34204961bf86f8e710aec31e0ae636720c88a18d8c83a228635f38089d985dc29685d42fb20c889d06ac1aa0be42bf0c69e860e881320af635b2d1a0dd226c3d209e9fd11b9c89a12086e58d5cf5669287b18d4c8321f683263d587b20f4827a1ce971a226813a84685464da634f7d78b198d2c4021a2631b2e8a3198d1c2d6078634313587758cfc01e00881b58c7c9a206583727d68a158bccc362e5a2f1775cd823669f29763dd0a2519d8d750ddd679b85267505b1f09ea31d6c0db5e6c085266c7633b2308ade2d963377628ba249fa3195c6cb465c6633310384061b8632f77d9e0a2bb9bb18cac9962628d067e263270c7840e18f8cc27aa40ff2b38c2246e40fb03e800203f61270c4a125045c74204563231a7868a3a6863d8c7c1220bdc7420bd631b09f92198c5c27a1d082fd8c4cc3e0c987e28bfc28e0da62cb30d8b960a39e7d2bdcc222bd42bf0af823a01541a308881a106ac3b206a414b2fa814985ecb928bf608f1d3a2c95bacc165ba49471468945589c9425894ad70a8a179246cb9282342372b5823522ec8ba2464773346877186bc2ae86b61cf032a1cd24ec146140441f0b089390fcc3f210757072db8c165c15f770ab9f757b4cc367b44bdf2e58bdd5b4c3d689e43cb0f296d106bc3b206b630f18e9f218c2c31a0eb83697ddc3c27dd63073bf8ef67ca91a23e644e32b684e128dcc0e052c14a28d5ed30f79ed1485c9a248563031a7868a3a68ed58bfcede1be8f298bec3320e662f722f8c3e8bcc28e2c462ef268a1d18bacfae3e9941d8b9cade2308bba3ba8b654dec81620693798b8c3da1fa827a0bd821622b5d8b30f9d898b7c63e1a462db2e58c2e6a962d71f988ad8b4cb722e294618b3cabe8a862cb17f8dae13362c71cda2c317f88ad8afc79630362bb29b925d8ade1c615a62b32b788c2413cf0241362af77d9b5215d9da98aae2aa2958a6a50a62ab50f8a5e5085d8b2e89d898a9c31a30362a322f88c20468bb6262629f2a7a29b23188c27d4557b22f88c255e62974b3816a513629330f8b118a3cbba2b788c23bc904f0ac8b650ddd04e0dd628b0b086e58a1c81a4e762831fa88a1807d3f623394051b4c53614a9dde765813a1b452332a492312f7cc2e2c447732c289011dbc7722f7876d362cd8a807627f3508dda333627b30d9fed89dc01e00c81797e7c08e3449f9d89cca6e60a626f3789ed989ac26e015558704e9585899c40e10287b5898cdee3335ef70fd9ef5897d022481625b04e8501895df8e189625308281c1893ce8e189624b0c4a05172dc06a3599cb6108624741d8ffa03b62434088fed88fcffa) (ReplayFast.packedGroup 6 0x7a48d9e3b183d23eb97ed367cfae0658bca3ba8ec62ee83d24f78312367a0d20de91da95890ba52c8e223e48b1650194026098d8683e4d9f4f783120658bca3ba87f63678f9e3888e9d4f7cec60f49e9236794b25fca45e4f797e5367cbca3ba90464764d873678d867ca559f610a45e4f798212cac37e0de8b2a93752e345d81c69394ec72f282da0738c520db83ee3b18a6629d959d3b1de920b68bca3b195ca314836e07383ee30792e2445959f86195f54b8d1da071a16a5674ec7314836e07383ee3ba904647694b206582da7a48c423b192e20c4837a9588b1686195f94b8d5ce307911695f95c13b1ceea1fd8f963e78f4e3888ec60c48e9f42e83722ca8e9d42ed05a86791822c98a1d3b1d4b24b992e25738ec6468504706581c645da0d21fd8f9e388a3452f2d0ba0f48fa62f28a664114bcb42e83d23e98bca411cfae6124bcb2f2831242e83d23e98196411a0d20de91da95894b23eba569411cbca42e83d23e98802307904652c911695a504720088165f28f021fd819647681c645d90462cd97122874bcb42e83d27a48fa65fe981229981965e2a0d247694b2605a45e60191169588bca0de578b203976d411c3120dc90467c050bb0b68fa658282da3e98c1e2999e9257595a6206a0d247694b2445961293295fd242c03a01181b50b6c2ce314836e07383ee24290ba0b6522b80691ed3b1cec62e79229242c2ce24257670c9a325052cc0605257572dba5152bdcb722bd492737a89255c8c6ca1e28fca436851124fcb8e24f5427298a17d09cc16209c534b3c0a141320cb7a3204fbb2948fb91eac0661ea50bb3ba9f5294b8e428438b42230892e3e78f4e06d888a01188223cf42db0db8c5207383ee2428b867a4a1860b6905a42e934a5d58a4e2998a76509942a5c8888a2238dae3cc926e39f57235e281923ba8f9e388a4d205d97215d5cb860b681c64768e9d4d2c1c6476a57a3a7cc1e31642db073836e31483ee242a1863ba82967a482da0c4a16a52e8372065a5025d542db2e1a57a3a797fe5d98c1e03a911606482d93a7c29606583720df8bca1fda0b23e791da388a451242c36e31481ce0fba4c23e9890a3a781c6476905a42e934a2e1836e31481ce0fb8aa63078c5a299979e95c9afe17f8db23888e829348e1a5cf4e9f0a58e9d4d2c90a0db8c5207383ee3e9a4c20a58e9e07191da4d2986a4f7cc1e445534b07191da299a0613a7c31295c8371242cb860db8c5207383ee7a48fa6307a5763a798122428a6681b4e9f4f893de935490b4f893de2e1829631098120658a660dc837e316830e1fd91da45da0ee4d2890a3888f9a3e78bfa3008b462d88efe3a78aa685665777a48fa6601a57629d911647b901607881925db4f0f3c38f9d958cb7e29d8196958658336d89917e5cb427e5657f2e78aa636a88e62618b5a1d38f3d95eca6629d97fd95dd80603a95d595cc196064979d95bc80a203975d95ad852917982d872cf56819605f3baa0fd7a4cc420c98f569168da67a483d20f38fa63078fae09da05e87265673e587f60658a669068b2a2c9a02a2f69361872d52a61297ca5e18a660a8881e834a1ca47694b2614605f3ba8bba1f8827a1d2a34a81761cb0c98c422baa45e872a55660b6563243a199957ca66834655b069a419955ca660658b7e445890e476a19a45d91f9954cdae3cf654f04984cd952cdae13461cb5069852872984994ec1a694e5e9305a8c520db9e920fb63838e094b17a4cf5620ca5223e642e72e79e910b6c29647b9016478903e0b682e5834d17607181960df837a2cda0d1951c2960df650f1d0a50d950c7420488db26ac653f022a4356accbb66ac830194ec80e0df653720697a9846cf560c987b2692862a2d4a11994cc11e1344da72b78da594bce4240e652b17581e5269c9a61a26527299982179bde6e76f852278265230c9835205d862a1ec634b103a349947c4aa3a055ab1bf95a9946d02a45165173058af1944cae62b8863d943c1227ab650b0358301941cdb2261503b26a9039872cada26a8a8e38fa1c9940c83a93fc7ea4b564fb17e850993dc5fa0be64f327c89ea28e64ef44f920593ac35630364e7065a3450aec26e0ae63474d28b3628742db8d182d985ac31285a611726a8a8a84564e303a81e9866d05a0719182476a19a2855aff17f9afd8e0e38247664d3206a4d1906cf923e58e221fda19e0de8bca2f68c5a5c28a197c2cc1a7c261cb872a4197eeccce3d79fb9937cbca316560f1ad960e0df645b26aa45a7d464db3c0883a3e7561f065961d935ce42365913622396d9934c5ce13585c1933cd5a85e64c37d48b5a930a10d932c28e1d764c70658372867d05a0719182476a19d930ca8e3008e422909f528a68f9e031888e06d8e7e0119dd57d4c9aa2a39f5185ac19285a63eb2afa3e992fca9e7d45f237c891a18c1e3063e564bb3449f89899c32689964b714a9c2992cc06233b842156dccee10647731bd86fe56d409302487712c6c80a)))) (q (q (q (ReplayFast.packedGroup 6 0x26891bd041c10669d56db3baa0dd51ccb9e3b394713c3d6da3c356bf36d96bd6dcceea83943bf0ab83be8be558f2e28eb256359e31bba509666e16a29ca06d664c0ea7f5887607a474b0eb8749377cdde26e576323397533809cb95b2e0765c256c70f8a5915b0cb4a97156bf2ec8995500ccde50056bb0cc8f5621187b1593ddb275a859a6d6563f0eb9ec958edf4a114557767889526dc555b7079c521499bc9555e5be39b554b29a94b12f4d05a4609056313890e0698bd228842b30f482b1550c03a01181bd54dc40e10287b9548ccb618f550b30aa35d2c6cb1a542964e1ff9639542c7fa201963d4c5c31a4c693167aa54f7233982d2c6c8022c64cf733da47d539d76259088165d454af7ac8a2626e533b390a06531dcc765b253370c9879a6924c7731d96ce2ea933a4cd87468324c7731d83e2458cfaa0034c7755f94e648b96c65af9eb65ae88ce89e95762de8eb2912919a469917645894f62fb94ae31d8b463e48e22390a1025b054af2a694ad53dd22e5b196be7ad96ba233a27a55d8b7a31c958a52bcac25b094ae03aa499539d06e5b3494709d9f0286a8f91226e1022df8c1a53d46e71b98afe2519d7d1b9dcfa74a852273842b30ac873a7ff889a2d186e5531c27a226849a1a254a73c98f1e79954932fe8f954d8c90e29881964d852c30efa0594afce5296f520f0e3a2511c2c70a7d8a57946dc86a359870e43f920d3c5c05e33689522bb88de38de4ee35b4d9f1618e2d2efcb8a298915e40fa0323c59fd51f9c90e2e48e3646d8f263f99fd51f4c7e6367952220c87e636795221f48bbe1cd88a12efcd9e54892be2ef9491467c3b62284bbf367952224187e7367952246787e68ef8d9e5488bbe4afc3e2555519f5318bbe555950a36795223d287c6467955a0f294a631383121fa83e230d9eb655f958a31c9536550954a2938e0230a89a24af917a41791ba3e0999a3c68e5e66452bf268890e28581a6539519f2ef9556367909654843c381a8f810e9c83e1fa83b60c6862e0da82bf0a182bd01ec83e0f082ae86b83a67d08b4601e4bbf2ef919e5244bbf36795221cd92c24af8c1e3e98bbe83295592efcb462ef90e2524cfa65564bbf2d09492314950a36795224b092be54d8bbe55894e620f94a60cb8a5e96d570b3d287c68d054f75c28c59367e5ba97494a631394f60c48f4a3ea955a2eaa5c27ec8e223909542539954a30a81a62688d9e414905a46e91822cb8a212a5ca9a2a554f7542a5ce3d5a5d25298baa3ba940609d94e653d82a27ec8e42550954a06989a280a8a4e82455f7313917e462915241895f5488d22233365d3972a5cf3ea9559971cc3697165b3212a5b1972cc362eaa5c70ee8c6d1e3c80621e878e95a65c34af92c296fa5ba2eaa09d96fc8223d3a06596ecfae55565b729a954a7d49541467d2c24af91f11d2c2ae09e874a46765b30b0959d4b6d2da3e865af2ea8eea3cb4bc32d58b3e2f065ab3848ccd060cb7e2438a5e0608c59969ceca33f8f31470c8b647065a317790ca421a1fd967ceea3e7659b4dc937686562632b78ae22fd8bfa8986597341890148ec9ca25388d929fcaee437923a3ad4a0f2838a7d964c7ea22963f341d8aee8fc658f8baa58b5058faa51a622388897a63ea9781888cfae3e9978584be2221085aef9629c6a84b9aed962e58a16485b66fe658b6b385866b1627389c9525961d82a29898456eee58601a80726ee65876e7806e7474ea33a48ea21a6657f08c825d95ece8e188632733d806a108623f019a23e03c50a3338842113cc6a68c9400742490a2114800613c57ff0b097fe95dcc0a0ea656b069837f0a8837d94bce427f8a1717f5cb8e7f565173068a7282c51bf2bd91be28564e705fa389938c0ae81e64df0ec9ec9935c31a0ea5a0f26f8aea233a10668364d3097a51a23864cb08c8259248c92226464c3012802e05e645f011802a05e645326c8a49910c03601081bd8fec9a28fe623f88f83f17f4c146144411b0f9811a7f461b386c81e58d1c4d213080b611a633321183328379e9a2d8a26e0ea63277da9f8e8858c8618841430f082ae3ba9f4101ec3060bf80ae01e81418b0c3120a888160e042bf0d282bd867ccd634e895635a617f6f5851a70a615b02b812600881bd850cf569104a3728d92d97efcba27ef61371fa83691c4c712228610f0c681120e660fb30d8c6524bca3a290892e06d4f372ee8f3583bc0aa16084510e8c31a0e860636fc9b762bb9bdd806c57284d5f033798505587d176071961d7a1ca76938581729ca06e2b557ff3c08fa15e2c2763c085123798f915c4cb5e0e655f72f58381573c3ba7ad50bb299a55e42e95cb4768b29567c3ba7a154073d58f91500c95223653fb1e2918d4f7c74e8b04ec71d4a1e13a7cdea14249a72698691367c31220083791ccc2b23bc87312f2cbca3b18d9e2998fae0f493fe4fe91f1367cfae36747331cca331367ce9e3678ec60f493de47694b256753df071a16a5de4e9f) (ReplayFast.packedGroup 6 0x6df9c46437867e7118aee19386627089f7a7094627707853a70a835e02c9bc60229c1e14e9c2a19f9c4633986ae67d9b7e01786ce70ca4ae2ba864e1989c2270982323a382d6097901e40c84f23f19bf63ad847a18946cf01780b26f19c1e14e9c2a19f9c463398aee1b3914a484955a7099f7a1939c21556c4721299bf670e8d3a2548d691b3c0b26f19c1e14e9c2a19f9cca71146af02c9bc637c807e12a9c3a33586ae707853a70a867e71184761289bf67098d3a3c88d6648092067da913e83b9aca07c80ae13781268c6835e26fa4ae6df9f9a70c46af02c849a6f146677e6806e2bb891502cc53614a9c1e19999f612b852a37c97a202c806a55640b314a8df25e8955a1049bd214a866667d85367078cee37c97a2108906641c907a7da902a4729b9a63d80b224d98fe35a40b308580761209bf61b3812602680ae02ca0ba7b287e21fa86a21ab884e70b46cf1209bf601d82ce0429c8204d81326b280aa82e86a21a986ae7089c2e1de887e1b3839a2135c831f8a4ca0969c2208b800a103805682e8cc21a8863d6e6c52a14d9c1e19984b667d590726f88d963fcd3a1209bf5426c9764268125199c4121999bd237c9c82641806214a85367078cee92c907241d902a4528ffa48e9c3663f940239a9c3963fc0625e8835e63f82d6096826600288ce03d466737c841272099065e8866a1999b9a63fa32641d914a732ce027e65c8314a8df25e89c820d798fe0b59c263da866a7115cbb08ca24d720c52a37c97a2556852a33b8df20238062108907241d902a3fe9c6a24d82662baa59623e98f6409c9ee4095c6b03d800a09659076419bdd6f4dbd214a9c25716dbc66fa852e6f55b9b711852a734590772e852a70c58ff8699b7d63ddc3a14a9cc9633cd0623fc08e23f9f267e257a35e8853e92d57a370f852672a561b34e9639556c35e6df51b719a9bf1409c95670d4d5f35b96ee03d4cf78798d6d258dc3a3c99c25189cf2270e444793b8d7104accb638740df1378516037812a18989620d983461119f663874963556851e85f44470d98445189d8f214698e5111c35e1898d121119bde1469c59189db821469b75111cd0e33f8cd2145806e1119c6e6f29c6218999fa33d89528fc462701d817a00c86268c949179468265189caee01b907241d902a452826643782ce13ec93604944473438cfe334851a6f99bf213e99ee01d844513ec06e25490de45292125864447145835e8e88d12343851a81887d21739bf233f9be6334817a04c9ac20769be23929bee3c68dc634b8d6648083234718e2904ac0de14584de63b9c1e6f1853270a835e0d983466df806a7d98e1e3348cfe3438d1270e9c4670c8aee108907241d902a452826643782ce24d895280e99f5037c516137808a345817a0c880de63b9faa04a9c3291c9f8904ac0de14584de0228d1605e98ee7ea9c2a04c9aca707832204a868619c9b7e0da9c263878c3e372a3b67108f0a36b9c3a3378d2e35991b648082d67da99f687f84766fd412b0379c46145808a05e81326b29c1e137a4c2917812a70886561919b7e8e19c262bb87d217381d267d84aa70e8f323c997a104adc461ef98ee04f832234585161828e1e3298dce7b08c0e30f83626df86922bb8625037c516022817a1378d16037835e0d8844614798f204a4447345851663e812b7e99e81037c3fa145808a05e81320c8812a1378d163878dba3738dca037867e196836a30f95828ed8f0a36b891622d84fa1119ad672b9c76729806e08c8cde34b8d664809f6a39da1fe0279c0211d9a0513ec51e6b39c6a7129c6216a87663378d2e13e8d667c5909d245dc5a1479c9d037c4de1458d16022817a3878dca3738dba8e19fce0379c5a63f851e7a0836672740df04c812a037891614784463579ad671d86467219cb22bb87d217581d22584d5f0d9864e63d9e81258da0612a94a622b8f3261449176b39b8271a9c6e712806e16a8aee19386467149c4e245909e1f184f9245d086409a1fe0999bfa0b5847667e40df0c8860a03798f26e09c6e7a08aee0d987b67148692189c7ca1f187365fc40df04a851e11180de6419eba72c444704f83226339b8e0d98c0d037ce8e33c88b60fe806e08c8aee09887d240790321739f467e38e76323914e3f184fa18882a61118ee62459f9a4378eb61da8b8a0378a6e357896245590e63c786b9137c51681ba1ae70f83fa147851a72a9bea0d7808a6e6817a19f8132734a3861939aea7f39c8272e82323a388b633c8aee01b87d209881d240790326869f8e4538fc612a86264378eb673284de3578c8d86bc53a14d85226f19c2a022835e6df867e8e19c46339864e7088e021989c267f39c322bb806e7de9f9981bdc1e719852a14b9bca714867e3da9c6d81ac0ea91d605b06b9a7544bd12e21e509b8cd88f93c4cbb23c440e72ec8ef21cb9099036c0e6036603301d81257d8c0ea29881e1275ce022755f4b2438a622875f43268a35d799d95a65586a664751bf)) (q (ReplayFast.packedGroup 6 0x8989ee7f3817a4748c3e04d8369185c236024852214b80b237c85161859c5a1259c51185c6621ab8cd66f29bde0238a7a1859be227b817a0d9835e04f81326b086ce11f9bc234e859a7bd90924728b3a2f3c93635a4b3b23e927e7cf9e7e2b18b423968a49185c61629e98e633589560d98346137847e6f08ad28679bee4809f6a7bd85963e29bd92b4cd2e35a92027da859e7bd4a7b335821607e82266f899ee6b08956238847e6f048e334e8d6a8799f051abc6626f284b26f944df02392423ae423702c8cf608d86623da91b508dc4de08d8cf602480b21ab9bd26f988e26dd82d61489bca01989c61949bce08c84f313c901e09644f312184f26f049c73da9bf1245c4866f048e30d78cf522ec3fa04b809e39d46af137823633d88ba0d7867e7339c920199b960b586ae1939c7d1abcaee33a86ad22ec4de33d8092148867a0198cea19f849e1939c4e6e09c6e71282d62bb86af08c8e0293444df08d8cf6024852202c86ce13786ae67e849e68546af12a9c9219f9cce19e864e6e586ae71f44df02c809214882366f299ee12d9be508dccf6024852202c8236254835e13786cf1989bca185c4ae67b44df08d8952024852202c84de6dd99e61269b81137c236252895224d8cf623288b6024852202c806e1379bca6f486161b39bce1949bf28188f2267b80761489bca01b85162b488e26b088ba02b89be0499f9a0b38915238cd3a33a859a02a96391b3d9ee01d83fa08c86ce93282ce0498ad202680ae34e9ac27c1812e3f446cf40783ff7e39f6a2b48d3a1a9844e13583fd137c2362548cf6024852219f84de71b849a68744df08d895202485221379a021269c4d137ccf6193823625484de1ab849a67f46af2bb806e33a9f7a38088e1185c2160899a11137caee01b8236252895233a80921488df267e9c5e712821a7de84de26f88e108dccf602480b208d806601b8ee2185852212686cd185c52218599f908dccf6024852202c823634e89c608d8d3a33d80b22b486ae02c80921488cf608d8a7a34e8ad20278d2e33a9bc26fb847e6f48b3a48e8e5a6f84b3b4538ffe03d82d63b84a7b34b8d3a33a8b3a2b48bce6b09bc26fb81fa030a07a2818a326f889ca48e914a45092124648d723e98a792f3cd3a1abc49611b9bfe19f86ae7064b3b34e89c76f286166fe86ce11c867e71386ae71b423733d809214880b227182362ce9bca1859bfa1b3847219f9c4e71b8f223c5835e6e04b3b271823633d8cea1458bce11b8b3a6b18d6e022813207e920605e913e6414bcf02c89c608d8cea0248dc26b09bc207e80c211f9bd281e8bce236914a4848f2635b4bcf2819ac233a89ca6f88d6a28c92026fb91c638949c72718cf633a88b602483fa02c812e7c18fc64809206484913e3fe88de23689be2f38ad202780f639d8252323846e3b8c35e6dd4c8f0d79b792f3c09214880b26f29bfa0378476073a22667e4b3b125846e6ff8f2219f9c192b4cad267c846e67b4ad3120849a6f049c733aa1e908dc23629f8cf633a809214880b214586ce185849a12b88ba6f489be236835e44e91464529b767da902a48484521138d6e00286fa09646176f284a219f9c4e0d79c6e1859b8108dccf633a809237085220fe80b214584da166859e08d86ce35a920644f88da26f89ca22e80de0869c5d22ec49a6b0807608581111b3d9ee67e8496680867e0d79a1e67986173c886cd08dccea22d80a23f1920248192127da8c8e39d913e3fea2162b4923a50088de03d80f20a786163b889c62de82520799002403917608d8a1a2f388ba2ce4fc733a8d6933dccea024852214b80b237c85167169c520228496126849e11b9c866819ca6700806625480a234e8a7e1669ad604c81fa05e89be500913a452914e7da92123ffa21635b86fa03d4a7f34e895233aa1ea7bd46cf01b8cea0b98a7e4528c864848d611abcf2233a80661118e0223642e701b90dd024c09224d80b26f186ae70982e667d84aa126847670e9c1e6fd8cd634e853a35a9c2a480867e1939f6a7e39c467088e8e7cc42e71ab9c2602c9bc602489360b99c461a1867e1969b7e70a9c2201782d614e8232707846e6fd80a23f146af02c9bc61258662707853a70a42e702c9bc602489360b99bf611b847a7079c3a14e8f2270a8d7219e92064849b7e4088ffa01782d671a42e733980b26f1809224d80a20b99b7e01782d603d8fea3ff91ca1899c221939c2a14e9c1e1279c3a3c89235189c23213c42e733980b26f1809224d867a1959c2a708853a1a99c1e1279c3a3c88d3a33da0b9024c0b26f186ae67d8626127846e1259c3a6fd9c261b39c320249c460b9867a3df9c290b9c09634880927118f222409f5e30e9fbe6df82e60b5902657f40930258d222408aea024865a6df9c2201782d608ca57e13c901d1b3c62602c9bc61279c3a11b9bf61ab99f60288cd61259c2601989521b39c2a3df9c461a1865a6df9c220b582323f1c0f613c8fe91b3d9f6254806619e867e) (ReplayFast.packedGroup 6 0x1c2ca5e29a973e8099731046c07a0298fde3e9864e307828258d96ce2e1800e04681925c0a16e0cb81c647687090a0c00e0d9883e17f81430ed88a9029c1420298fae17f800d029c2823b380a51dac03e01482ca8ce40a701e81423eb800e0d980a50a0c1423eb800e0d9807a3ba8782029c0a621841430d988d2050936e4d9926d050d36e4d9814231d807a5648282532a59e3ba94065bf83664d9936e81983e65ca80ea3028bee1fd8eae35e8f3e2d08b9e5d08c261da85d21f0897258c884a5b8829e315c6f22c7d12e7f54973214836e3c1884d1dad742564800e029883e58c8296320824e84d43e73ba8bb23618f3d0a0c2823298c9235e8e3a18089710a0d36e4d981433b29f2a68ea06501ec14201e936e4d991f1050c64e00383d2193800e0d985fe218411b064827620c9e9a1da8e22390881e42e973d01ec1423e989160d98fae00388fe01e96365b3811a0a081c64768b1e5c088327a683e639094ce299973d2c7cc563e98fae0038c1e0d9870a8b894cd218c7ea22b470b6668a6644587090f9c3e68e44283245836623f807a58da3523239701046c11a3e98fae0038142245836623f807a58d96ce307a31a2188ace52c91da07182825cf81a685b970209d876a270c81e95a42830718e428db9702206831285aa1260de94ce267a4e5046cfa63eb800e05089160d988fe01e96363078c462708ed20a08ec2468a36e96697021fd883a3d283121daa0b641481c6476811a3168b1e2df91ba5cb899e1d791365cc89a25cf411b0a08a4e358973e38d973229c8a6a0464e3726a9f5238f9fe5358ca5e295972e1d79731270cfa63eb800e050891623f96ce21889c28d49701270cfa63eb800e0d9807a58d881a0c489c20dd94b20a891da5b981c620ea3a60de8e42069973d270cfa60d98fae003807a58d89c24148c8f85a94ba53396e60f9a48d270ca4e0c48f4a2db8ace8ed8eae3078c4635d91ba2be9756267824e23289c25cc8cf63439fe23234cf73108a01323e3b63b58caa3a5a52e3e4973e3888a5e959811b5cb811a53341433eb800e0d9814247c827a1faa349050cfae0038eea05083663cd8bba241a2b28b9930a4cf937a0a490e20c493563b3935e0dd8a4e297a29a4d64b3b7539b261669d7d29ec8ce3ee49c705f819206994ca5ce8e428e29fb6300a46125cc16a3878e71245d3663e9937123fd36e3e99375218d49e5d047e70c6a10e02183691dad6e63e996e11c2d72e5cc94b65cf46973ea973d19ecfaa58d43671cd87460d9867a1d087160038faa1a546af3128a6203a87e51a5c00e1bb96e6565829e30d9fca53385d27f7972e03a9fd640d9042071900e2b596360eea5c60c68c722d2839a2939a6d19ec746003864f3eb8faa5d2461703a9fd6174819a8f344f32fba0650ffcc1a316436731d8fae3e9800e1d396cd0d1c09e25480f25bb8d71097ccde2528e36236423724b81c102cc9ee25c409302c809209782366f786166f485226f28df271685161939be20d1821607e99ee6b0809e073835e05a9b760b5805e03b835e6dd805e0b58fee3ff9022472a4ca6f386526fc98ce6f98f222558d710d1c0b2024825e08d9bde1859bd21489bca37c9c5a14583fe19398e60d983460d787ea1378f266f98d061a5865213c8e566fb44f313c86791a5cf1e6fc467b3c286963a58ed67c3a22113cc59e24543ff09780b21458df271680921489bca1859bd208d9bde1939be222f98e619e9bce13c9be633583660d1835e1fa87e21379b761ab9bee34b83fe25582d60178d62897a4c91abcf8a6f688621da97fa4ef95610ffcd2e0ff44f302c8092185825e37c9c5a6f485226f2867a6f3835e13c84b667b44f36dd82321489bca0b5805e13c467b19489c5193c08e639822627b897205e9be60d9835e1f8804204f81327a09b762ce9ac224d897667b82d6017809e03d8fee3fd902243f82669328aea6f395823a99bf27e4863d097c2361ab825e19f8f6a72f425f1ab8616024852202c809619e867e193870a7139c6e6e09c4a3398e8e08c88fe7178a7a71884aa11e99fa6fe82d601786260288fea40780f609789362baa4ad29ec2323a38ce63c88a7a67e84766fe8d3a1a98d661889f3a4814a7b3c8823225582d60178d72481902209648ff02589ee25c9f5e7f3a1d60379c6224d8aea67e81ce3c88eb60b580fa3fe923d1c2cd22193867e19e849a127846e29e88fe7309c8e71e9cc668b9b9270386a63c882d608c870923fc9ee23f4a7b11b849e126864e19f867a29e9b967339c7e6859c9270482d6017823218986a6407870a3ac825d29ec46e126864e19f867a29e8f6a7064a7b3358d3a29e9a026799a1e67f8f220ffc3fe40b4a7b34e8956028a19e48092127da9f8e3fe9ef611584d629e86a66e29cba7264a7b71c86ce6e146af1858236024852214b85167279c52721849a127846e6819ca67008d3a02886ae728895686792024849f6a3fe84561a99c761959b8e1b3c2d601780f51abc08a))) (q (q (ReplayFast.packedGroup 6 0x817928e046804a00f912e4a4883e0ed81be0e8512f4b28eea2e190e24a892b289281a62438a5e86650df28483da1fa873e7fd4a1301e92ae05a829201e94164fd8c1a04690324fc8a5e81792ee3128f4a437931a0c4a0b247681c6284a05238887f696750df01e829250593f6306811a40c93f2297875a32e804a32b803e36483b24e1851211a90de380816600350df4fd890e22f8b16807921670c859e702502747683fd269c2ae012803e40942935b4807a0a4909697293190a4c07a046829242589a5433ca5245849a70c492ee3d28c2a1d29a9a4ab474b0a5a3fd0a4c07a40d90964fd407b44b8baa1d290de01e811a46782920e0ceea1da42930c48802269829240d90ce4bd92f24b789a22438a520698a167d68381467d6d244b516330a8ace2338b72849916646689ce455cf6a2bc512f01e8fae81792fd1d2cfae01e874a97292fd437cfae4cb807a5b492d1410c2ae8b9407b3eb9042972807a2c5945d3bcc1be7b2407b04690429728ef24ed86f20a7a5ca3ba8cba4e7875a01285121f0861601e9435185c746438407b22f86164b283b205a944a2339c9e70c87f21358079185ca6218550cf2ad9579410cfae410932e3ba82ce2ea89c61da50433eb811a4339042293957a50d8a6229492ca05a9449410cfae04690ce6a5905a4039182415903e41483123d282ce214804a00f90de512816a06e92ca0fb81964109ae22a99435437cc4a2688c2a46e8b2e28581a64e750cf6a5905a403905640f90520c48f4a3128baa30da09249c8a4e43789a203f90cd437d0de41090367f79421437d0364ad50cf2cc8b161f443ff29583fd410c296065999140dcbaa7ec50332af957933dc8be2318cf53bcc84a012803e0b08d9206fa4d5318cc360c98da5269cef240c411b04693fe2698fae51549a704693fe2698faa51649a7269805200f8baa3baa33a97189c60b249a740d811a3eb93fd1c4c332369411b046945a1c48fa651547131c4893f0f88c611c4c11a5168fa651587120f293251cec7ea22f8cc21ce9d8a09e89a51c4c11a51688be8bc94523ac8cc230d83e21c493b20a88c4e1fa8ede014863e5b492fa43386fa50a893e093873626947131c494560468fa6516471320e871140dd6d251550332eaa339409c1be58f411b046902540bd7a2716411b1fa873e40b811a4c9502f1d6909651587ea1cf94725148cc201483123ba902e4ec863e20590320f494c622b50334ec82a20db876a2ec837650aa2aa29d816a4ae502f425945651c94523058b6e1fa873e20e88a20f692ba2f2943e6669395409c9064f3501f293a2a28aa4b672fe8b653fdcdd67b64fdf86c8c59005ce160054fc722788ae0808f370e3a3d13cbcb4a13a4f0719c8f2d3b8c1328f6a0793b3c90e23389a2926a0362854e8f36b8e710fdc3f634f91fd361c4be53084d131dcc0e2788eb9271cef21cb89c5319cef236b872e3cf47130f887ea1c44c6330da0ad045c3ce0454bd71d184cd287c1b293749c72eaa5510acc7ea0ac46970ab963d19ec0ea2e282960628f26061436750991522f5a149063c07a0639fca3b3418f3f1807a27183660038f067f78c520638c767ba86960668e225cb890e2988a1e46290165b4a06a3cd418f2718366003807a7ba86963c19fde0638c723198b462eb8f363a38ece3f1972e29880ea0ee867a06581864118876902418f01e83660038f062938ac22aa8ece3b88fde3188faa063495f212a3a5063c9c601e8d862718366003807a7ba86967f7972e2438b8e03a895e23288ce5d18b12093818e9718679257c0ea2e389c60d9800e01e9eea1a5890e257915645da1320ee86793f7c9c60d9800e01e9eea1a58aaa3b889a22b08ece2938f067f7922e7fb8c6e2d18b4a2da94063cd8fc65d1972e5c088ce24380ea2cc895e19e91567b2917605fa4153f1c3664584f370d9800e2718faa5654f0730d80793b8c36600389c63b4cfaa5cc4ecf0d9800e2718faa5334eb746c919a91241870658a6224382960619fd53a3dfca01e4e372e984e90d9c5fe01e83e20d98861361d6d25654d633c99ae5323dd5a6d2859a7664c83101840213049c701e8baa0d98eea95449736c989170e381c123fdf8680648ab065a56295795c9220ceee35e8f3d1ddc6061c2c3da22b464f4a6a1690b7d21e0fc42833069815050c06650040a738c8ded01ec0a6193800e17f8079046c83e467407b029811a0d9807a58c864e003883e050407b0468c76029864e003807a3f7836627182960a096fe3d2881a0c48382414905644291ce40f90ee0b787ea8da42df5bf881a3f782965d283665b88ede1be86ba1ad843a182870a24682de035824e13386923568eae85e470b0c4881a1ef877615b9de22209c4d0a0c0a6193800e0d987da0be411b029864e0038fa604694ce0a0971e5c0428301e80a619388fe2458fa604694ce5b38c1e3f7828258d870a0cb478320ea3a638e93491c2ca4e00386061c2972e36c8b226bf8e8238c8d1227e8e1d) (ReplayFast.packedGroup 6 0xfa40ff388811a2418eea83787f642e80fd1b7c6de1c4e1ca4c446df307a1ca0faca664f28eea41191da9458fae44592e64f093c636a8ec50b4c0e20b4807a6dc83e91accbb226443eb3eb93c10efc07a4a98906094cfae4ab419f0658ef1062c0e2060816a01e92a600b803e06293c63eb93c206792e604980ea09482d30ed91d1094c07a4a9811a012803e06e93120658bca672419f046807a4a98a6622f804a00f87522699d8a0f481ba4c493d206588aa305a28e6b4a5561ac93a9062caa655e40ff3eb9319038c0e205a80fd060cf562318ade0c9a145038c0e251380fe01e93e2046818a51aa2ce50e8a5206092c24cc418303f83ea046807a4f893a6060804a00f836e0728ac26b8418b046807a4f880fe03893a6060944e22f804a00f901e4b081ca76283ce5189ade233818a50e418305f81a60ef9331038d44e046807a4f880fe1b7946a038943a06083da8ba41834c0a2ea0468a5601e93e2060818b4cc80fe046804a00f93a607281a62af9ae1060c82e7e09af205f818a3889ed5038c0e2518a312243944e1b7946a29593022e183b20ff93324768296071917647e81a64e940e3243944e1b7946a2958c1a4c08b86268928631288b22b388ce1c483b25c183fe0609332095825247691de47880e20b481c645d916a35d915e45491fa84089ce5d5895a3a28d320678dbe339a0bd1c4d44e23388be32e8c9e059937638797511b7d44e22f8cba32781660f79ed22e59376387943a5d8946103fc0fe01e93e20dccf5631840ff4b3811a03f819a4e940ff012803e06f80fd062cc1e82c91da45d837103fc18a4cc92ce03f930251a811a299807a4f88c1e82c91da45d82b238883735b7944e3108f561c442b30cc8f5621192d9062c0fe046807a4f8946a4b393020c98a663d58da6304a0b247692e29578e2290c93ba20793a503fd2ce01e93e204688be03f933206596d251a8a66762946252c91da07192e206293ba929a352507418b388a43103fc07a4f882ae0cc804a00f88461da407b03f818a01e82b248593310acc0fe01e86de51a818a04688be0c483724c09d8a48d82b251893ba20582a20dd437301e80fe1b7946a307811a2e183724ee94ba07191da31683fe299a2950dcc29603f807a1b7946a046818a0db804a00f883a93693a60728e2220681a60dc9ada0f692cd1b7d6d203f807a4c0818a0f88c3603f807a046904e7f29fde55f86de50e52372998a5e4b3a2ce50e51d3012803e48d40ff06280fe0f89fca55f802e01291d248fc5fa05e51d30f88b2f1fa8a171cd88ad1cecc360f88c6e2d18c723e78e5a5b140ff3e98f4a1ce92fe48f8312062875a0468c4a8a1a052414905a418910a460926e51289a203f8c2a517874a2f8a2f64b28b2e2e683da1819436294a1024748a1549bc176063970a4e7473b062807a1d68cc201482b218f87390acc83a0ac525b0249ae948fd23e49696d2490525b48f818a01e925a3e9932e0f8957e4c892924b488be00b8cc2327803e2848b964c781264ca8ed623380ea3ac9aa1496dfca490cfa64cb523f0629217012803e0ed9216181923706f921f20f83a1485c7ea46ec3b683a51b776b9d8614c9ce9413c3ca0624ef3066930d062d21606246172ed904d062c07a46d96b6185807a046804a00f91ba4879fca3bc81ba5b492362e5a2d200b803e5b4812622f8faa4b393321b78a6203a82960658aaa55d81893bcc04a00f83ba9718b4a3bc46df243944e4b3933229486dd48dcfaa4c0521f01e943a485cfaa18551ff0a3a085474ccba01285124e785aa1649c1d46ec07a46d807a1858fb296251b78ba9469185c6164ab807a8ba9fca505519f2f786868b6516321297fd2e5cb968bd4a1322f88c245846171858a1250551632e98ab69414a1301e941e04696d230d92ee7f793f22988a124fd957e0ee867a4c64a130468c367f793f2298890e5b492ee3d281ce00b804a00f8c2a28486de4c6a5c60ee8b4a06f83991b7c3121b74a130c3874a4c546df0a5a31d185c07a8ba4293212a03e0b0a57501ec75a046802e32e804a00f807a8178a120738eea0a48a661b792ee307a0b247b90164e1851206f819a0cb931a45881ea1718616039884a04999d1185d2ee4588cae00f93ae11a8615458c0ea4588bb24fc461736b92ee0a7a0b247b9016073802e00f877e07a86ee1718616953516322f88c203580ea96093f11b7e05e284a18645881ce00b803e0498cae1b7846a82346df1d38eea20e86de496865223451633ba873e2d2a5510dccb86299831293142933ba829201e9416860829228481ce3ba807a505811a817837220f96ae30291624ed92fe00b804a00f812650d80ea06f939e06688126775163012803e0b0876b06f83a90dcceea073802e32b803e0dc8e2293691610dcd32e4bf82960c481960dc905a460876a7d2930650d476b4bf932e0a583124ed876a2058bb24d89435458c46a1da8bb2049a08d44be55a4e350df40c942d284ca121cf8a124378292)) (q (ReplayFast.packedGroup 6 0x317526f16098be33c838e63b455f10e8bfe2fe8be66518d3a82ea21602680aa62798be04c8c5e07c81be130855e916a45d304cc1263b52433409c89304c7be483897a64f807241c90fe4199f6a21b87020d298d230482d66278c5e62f80aa84ba0ba112994e651858248ece5664b497b41e91ca41d8ffa2b6808e48e994625ea596627893601880a21da91e148ecada0238d3a35a8d6624d8f224d39951483d20e2b6921733e8cee64f9f9e652520f108806a478d8d2449c34a63b4f872d49491317c0762b78ae604ca481187c4b66518ce234e90a241e91ca1874c131bba34928bca0e645852e6424a0f14f852665249b763682d662a484363582d6628482701882d68918421193c1d62728a0d189e4aa38b42d31898fe9082c38e22382d208291267fe884e5018b523d5920e28a832693a46172b6a3750b4c8420e3888e082920e4498a9a2a38a920b4a33e0fb8f0a3e98faa20991f90d6c4327ca42d3483912628b838e0829ffa26d888e0b48f92501884e2a68bfa0fba04a185835a193982d0d6cfae5e991e217c97490b4d20e4498a2a0e3820a293888e1fd817e2d18b622d48eda3baa0423c08f860c98c0e0d68c5e310834e30f83ee0b487b618292163048fae5e9955e5f8a4a60a8905641690ee40386b6678a4750b4c38e223820a4498c5e0fb920e28a85c61fd817e3bc83021bb92160b48c1360f98525e1952a6158c125f242d33eb82d1304cb6e0a042d33048c5e48598965f8988a929905244d8d7647482d248dcb727fc521759f86c73eb96a91b0c6c21b18b65209d7f6549967a5e0a16a209a33660e9026613464f615967e5e1952a5fe8c1e19351fb60a91e73e9982d474cfae61c512f2d68f8e28e5127082838e223920e47483ee4498c023e2912d478d6aa606893e55751271d0827a3908f922d18b6244951d37ba920d457c13291951278f5830126dc38e082920e39a8e56457a33e47489b617c8179226ca7222681e50b4c2d24788f6e44951e33ac9855449c87a449912a0718d7692997ce40997e1474c38e0828e6a395912e48351932fb8f91457c9aa44bc13224b511760f8fa660e50df900884d42ec3f21c49e49413c79a8af4a0f3bb894e45091922835033407939e40c8fa64e941b70148eb62a788c6230804a00f81b63908a4940cc0523ad8a9e407939e23188c2012803e3908a4a96781b620f8fae4e150273aca449407deea01448df25488dd3f0c13207f8a3203081bd3cdcb1a539437b30a83793bcc1463cd40a73d480a522aca6222a49473c089453bbccea48e4ec706590b91b7c5221b74cf307ca3d50b9ccf20b9414b2fd8149054c1529084e9f0548e9d3ade29a0144e8b8a78051369c5d2173800d339cf569254c632faa425316cde28fb4c2f007a3c51b4c53e1b44bc70cea3552e5cb868084b2b30b8bc52c4c28e8d34a136b3893a70749c713082f213140cb11a80ca7e149a73bb8d46878495b329846924fc31285a88b320696c9226d00240381c64798b2920bc8663f047db338806a7cd84151dac2d603d47573108c3e7e247530239f9e27ea14e84e471333b9e791b7c57604ba2350fadd123c69d150e7cc0e2d5839d0f1c40a008804a05197350efccee877437b2969f410dcc372705857a6fd4373161856e71042d35a88eb25aa418359d8eb259f411b7f08b627b540ff069880e0de40e3109970d014c052060407b2dd8ace312890e3ad40530148fa60b4807a1f6832603f836e014811a2318ade012803e3d5883209d971e303876203893b606e92ca4e78c3e1928196207945e3ac9b6d060c1820148f0a96282d30dc8079060c0523c2a2e901ec05201e81823e993d9060dfca28480fe014807a04696d24f192a6298867a4b940ff014807a0b480fe3ea93c103fc0fe01e81820b483ca4f642d303f82d20ed9fc50b4c2d206080523c2a5890b4c0fe5b082d10e0cb6283942d303f8846567419f3b7829e46c418b6a986862c441833e9805103fc05249080fe4c68faa01440ff01e893e4c44053062807a01481824c4405303f837201440e332e804a227a4fa1ec405301480e203f807a42593c1014c0fe03889c603f807a01483724ea4053014807a060937d014c03e32b846a012818a072880a21480e203f8baa0468cc201481a6060863e2139b366c386a66cf87560e041830dc80ff06280fe038807a04693da06788424e7932e4ed82a20698f563ba818251289a280a8a4e294957a50d419f03f807a4f696da038418b03f80e201e818a97293d9062db7203840ff03880fe0629b7201e8fae4f0883e0f1874e8e4418b03f818a038807a0678712046807a038818a03f819e87290324f293c62df83fe47691768bb81a64df419f40ca2aa01e811a388819e0b49322226931d0b4d0320b494222dfa2aa0468eea3d5912d0b4d0328aa811a2c582d245d91da0ff94b22df90dd0b4ce2240ca1029249389067d3ca4f18b7e840917640940ff06280e201e811a0ef82d206786de03f93ca4c48c1a) (ReplayFast.packedGroup 5 0x3e841212e9935112df9a29b82e503ec0fa64b841264d84b2627994617699466278062105907a4728ce2112994212da202653444b6278062105907a47280fa64b844a1049936158994a86785e912dc0fa12d45eb11f991903ed89e018841264d8416419907a7da91ca1f3994203e994e0a6991a1239946338895688040fb62787ce65081de018841641a90c641e91ca41d91963fe844a145989a2b28902651895603e8d723ec85e9240d89e1f39942077806210590763fe8ada350890249b840600a991a02880f224d894e965993d240d89e1f39942018841641d914a1128ada2d38b3e6528eee64f8d06023890205da3291f3d89e28385da1f34a0f6278a0e1f3d946394994662787ce6534a0f018841641d8ffa1de98be41e91ca3388a0d288cd3a35a4a0f35a8d3a34b991a3f0994d1f3c06210590667da841264d829a12399190a6c58688640fb077806233889561de8d6a35c8a8203c80fa2a18d2e34d8d322e489a20a6915245f8a21105c44a1458415176cada1f3444b2fe85da112897b2d4870f3938f91176c18e283844e64e444b64b844e64e85320634413104844a6468406113993a25e992e21a85324468d46483907241a90fe431870e1768c1262f8592653921649bcae22b78cfe8584c1364e992e21a854a1a884921c08c12627470f63b992e49b98be030993a21a870d49bc1d2124989d1c3cd4611a84921a8989e1c082d61c3511b25e992e113993a14c8412446921715a818d446d8ee2b69f9e446989e651993e112991a02d897a64b844e64e8532338841a41c90fe01d82120d298d24858936049923b0b3855d485c97a64b844e64e8532338841a41d914a112991a1018ae22b7a2060b9994e6548d4a859511b25e86ee10480d6134497b25e994e113993a3938a0e3e1c5f20634c130b591e125ece22209cbfa90447cf24d8952255993e91e99411dec09e07480f11c3c34a634461f1fc818d157cf2621d870d113c35263b444b2b692163e1844e112820a63b444b483844a1a999323e18ae21a88ae618f877a64e875a41c911a157444f4838f8611286a664c8ae21a88ae618f877a64e875a41c911a113855f64b886a14c87cd113c44e483897a64f8072187444f483897a64f807262fa12e65380aa627844e07581d265084b7396992d113c826478444b48390667e39f6a3e1843a1bb8412304993a157844a627a21634f994e48e85c612f444b12d992e49b844e1128c8600280aa18898be64c840e))))) (q (q (ReplayFast.packedGroup 4 0xb482d617695d9000c06a6428002196995212dcf6e64e40036349932000873664d885203e992e01a990a10082d66278c5e11d84aa62f991a65186a61f3908a43f8f261c14003634993208c873664d885212d991a1a9870243d90fa7da9f8e40886229328c86000845512dd932634873664d80fa64b806a642847611e989e651805e9328fd6440855d105c42606344132d58b3e0c083070d283050b4cada2d38b3e264899627b925103ec0fa627806a64284121a198d2017846e125849e646993665180a234e82d264f89521da8fea7da84561a9865a64c42d3028806a6428686634805e2b69f5624d865a1da82d264c441303e806a6428ada2d38b3e654841211b8496127991a64d99463368f2210592527d589ee26544176518d3a62780a201a990a64f895235b92027da84561a9865664c441301a990a104849664d441303e989e634805e01a990a2b682d611b849e64699460288d3a3368f223c5993e7d5893635740fb01a849a642406b47880fa104993612b841264d80fa15898be01a84b6651992e10590667da85ea1f3cd3a83b456301a84b665180fa104993607c98ee0bc841641e91ca01d8c5e83c840624d856264645eb1229919158cce228844b7) (ReplayFast.packedGroup 3 0x109800e14e87c66529f9e64f84b619186721ed99522bb97f112dd93a000806a642842600387c66348bfe2fe8b562cf9936157994612a989e0c082d612d856256f455f64d8ada03e992e64e800201a990a109800e14e994a7e7993e1008cde1578c5e11d98be6468d3a1f390924728bce03e992e01a990a1008c5e62f847664687ce42290fe420913e2b6993a0008426003853a6529f9e64f85da252994208689f248ea039176cada03e992e64e800201a990a109800e14e994a7e7993e1f198d22ff8bfa5f982e6158c7b61969951157cd5a64d98d201a990a2d58b3e6278302)) (q (ReplayFast.packedGroup 1 0x6428bfe2fe8ada634800221a87ca1f0993619186721ed99523df994a1599f9e5be8aee64f400300098d264e80fa64b806a6428bfe2fe8ada) (ReplayFast.packedGroup 0 0xfb3df98a9000c44e000406b93b8d69000d12664e80fa64b806a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,7317582353863300647),(3,25814925356),(4,30655221957),(5,8530935482505890),(6,5857004023020260356),(20,105667),(22,14317711826952),(26,22347949590600),(30,1118157802722487996950),(32,4187376536704610480),(36,22859012653),(41,31737091242),(44,31327619716),(50,8671190059674791),(54,141381939357200257403511378953),(55,7189729393057837),(56,4475783382858554004),(57,65376951),(62,7436840056707592),(63,10068167992557082),(65,7085412149961353),(68,14041896525444),(69,78481),(70,31992922271),(74,16730702321836),(80,22279223282185),(82,32131618447),(84,27702433451),(96,4475043132611002398),(97,2784589441151505),(98,15147331848357),(99,88108),(103,3811435706829984263705),(104,14388451425937),(106,7085412153373329),(107,41755271),(109,99998),(112,27690344591),(113,211743),(130,25682068111),(141,4294759097229713034),(143,17144229513944),(144,16655125669525),(146,12252775786643),(148,13426105565712),(151,2165429200485386756),(154,6836921314907270),(156,3843905591751811718),(157,95927),(160,1750498178957590033),(162,55939717),(164,48053902),(166,20218437193225),(172,31992921742),(174,93843),(175,13357122403989),(177,6838367111687812),(180,15971291318920),(182,7223873141223953),(183,49007581221),(185,22280832846357),(189,21515020424),(190,13288141058224),(193,7612489329617544),(194,15146515781258),(200,26746802457646),(202,23932512403),(203,1750639123141246489),(205,6838640511356036),(209,2165426924002480644),(214,17279509678754),(217,1018473647945519507741355025),(220,8385585190298159),(221,1750392832935080982),(222,22825489685009),(223,19662106279438),(224,49102487),(231,4511354096107732634),(232,25543392910),(233,26088916127),(239,20080728492553),(240,11724795279358012),(241,13079693835915),(242,59081375),(249,8848415572717730),(250,4403688677065388068),(252,39209687077),(253,7335878853892539431),(255,24202298039885),(260,28368253576),(261,84524),(262,39217813541),(263,24603868826),(264,39217809924),(273,43652272712),(274,11407787625294353),(276,20217228447238),(277,20217230544390),(278,219929),(282,30917873286),(311,4511354646806213776),(312,16933632420999),(313,65633463),(314,59093185),(315,20142469962796),(316,65395933),(317,25166254465575),(318,5357938585176137),(320,25009673866),(321,31455795371),(322,31452124810),(323,16105367230090),(324,31455794826),(338,31320526479),(340,17142337859763),(348,15903245291158),(354,156453),(355,62223531),(366,8811239545853579),(389,33610372250),(390,16448427742887),(391,96812),(393,10387031881980974),(394,62740651),(395,29712793759),(396,33618519735),(399,16655125669522),(403,2003438906652758532),(409,8050397425685),(411,205858009077178610454368774),(414,2182562408059122193),(421,41759374),(427,1118156606040701152273),(428,8776878598490248),(432,8846147426546359),(433,8741138678710814),(435,9293629689696774),(436,2161662320496036829733),(439,20493046666767),(441,4258024827678390317),(450,13288140267665),(451,33619040945),(452,20080728492548),(454,14868010840724),(457,15968868846728),(458,14868009003144),(460,33468270233),(462,59081406),(466,1126911498020117295633),(468,8354667072948872),(469,30659676804),(471,28642218644),(472,25550747314),(475,11052161512006698),(476,4041639283470139961),(477,25953398929),(478,9293628614382084),(479,1750639122732821512),(480,15694129622690),(481,65383096),(483,729819441732654226975),(484,219935),(488,64072393),(489,13081982624938),(490,1804823127164985353),(499,20217631886863),(500,28491950096),(502,3701378131184149),(505,2032823411907204295824),(520,17143691576482),(521,122067),(523,20905635635756),(528,3807240723739467801),(533,64586427),(536,25952346272),(544,33480880312),(550,1750110119128736270),(554,3418322745441809),(556,10101975558667802),(558,7009926146103710212),(564,65398968),(566,11406618723912196),(567,5840366359381545476),(568,3701240691969551),(571,29045396104),(572,15766344014484),(573,16315023724741),(574,14595962014340),(575,4439156316495236758),(577,65372859),(578,21918982287),(581,14181890072719),(582,19257708261896),(583,156459),(584,8178677567555720),(585,53310635),(587,4294759446736347274),(588,15833181032070),(590,25009673871),(591,4060769173009),(592,15421656855129),(593,48060587),(598,31588961926),(599,62484127),(600,8175441567347242),(601,31595798214),(604,974572552440638625308686),(606,33616668337),(611,15970888681608),(614,31854777994),(617,17142202322585),(619,8282786502117537),(621,3807662936205324825),(622,16108059989642),(624,19664387989023),(625,8174891275731609),(628,11687544483519044),(629,22825623914541),(631,17209452237973),(639,17211733940890),(644,3356882413488722958),(645,25953394848),(646,11759150178276366),(647,27824827537),(648,24753130737703),(651,8318034482592301),(653,1182874106806778579205786),(670,1660426739395105288),(671,3842321375841801),(677,33479309519),(683,30252810385),(686,30251761809),(692,2003299475244469769),(693,19661164658193),(700,11970670340647492),(701,23376050819604),(702,11970670340647444),(703,8316453904472613),(707,32805067465),(708,28641948325),(709,127701),(710,12806291751487),(711,345333391439504313953297),(712,52791441),(714,15490524221588),(715,50684064),(716,2784865534361105),(718,1737170469836129591343),(729,17281662946454),(736,4401152509595623945),(741,9858297498448404),(751,1989234463802587969233416),(752,28360124552),(753,7755018500404875),(754,7262089777528337),(756,1356409523169436475604502),(757,17142334442632),(759,30254925972),(760,7786519121491432474),(779,4185826495343698055),(789,345333391439435594476561),(790,8812546560193707),(791,28362481289),(792,1940626285419966854810),(793,65384631),(797,2309813579989415174276),(798,31858448555),(800,31186837667),(802,2092913038010362900),(803,2143142954645827121199),(825,8672153738770082),(828,41492105),(829,31730014915),(856,8173788531552782),(860,48349893192),(861,213845),(865,6486455074492550),(866,8777570231616674),(867,8530729728574626),(868,48053905),(869,14251960393890),(871,6597182617747481127),(872,33484294840),(873,13217237851665),(887,16451657373322),(909,59085505),(911,31058927306),(925,7009925527627107332),(930,99985),(931,33482725552),(935,53303467),(936,17006375028884),(938,17212950832818),(941,106691),(942,4511354647745732740),(945,3876957338484241),(947,813190783305485917192),(948,8739766156689964),(952,14183637786767),(956,6731987746365065),(958,24744125599),(961,8777844836627109),(963,31998180494),(964,8776878597959816),(971,59081367),(972,33484296376),(973,6768205732806190),(974,11757088458445326),(976,215893),(983,8847113526539938),(993,90668),(1006,1660426326808758280),(1007,3029438581263),(1008,32132910735),(1009,3483406242326320265),(1010,12806297308811),(1011,17075374246100),(1012,5316572067735800836),(1014,7498148007314492438),(1015,1750639675715887630),(1016,219983),(1017,221977),(1020,203529),(1021,31854777999),(1022,207625),(1026,144145),(1027,217873),(1028,219921),(1029,221969),(1030,7732335187937758230),(1031,115395),(1032,201493),(1033,23380884757065),(1034,204565),(1035,8316453934678061),(1036,99886),(1037,65389261),(1038,31998188174),(1039,215833),(1040,33471413913),(1041,14548061422108177),(1042,12530075127439),(1043,7755020111804075),(1047,213885),(1048,221983),(1050,201509),(1051,65389216),(1055,14662523499673),(1057,203559),(1061,65389249),(1062,3772200457488108676),(1064,39219120644),(1066,213805),(1067,217901),(1070,2697482941874087938564),(1075,1534008740051973663),(1077,20493313791503),(1078,16174089332391),(1079,8812474077639838),(1080,33484804792),(1081,211767),(1083,215863),(1089,211771),(1090,213819),(1092,222011),(1093,8741144871606336),(1095,65389209),(1096,208751),(1099,17001682408639),(1101,54367433),(1103,201541),(1104,203589),(1106,207685),(1107,208709),(1108,7588219999861902358),(1109,11970189304310340),(1110,65634975),(1111,22455853199),(1112,31991873166),(1114,213837),(1115,217933),(1116,219981),(1117,211791),(1120,217935),(1121,2033040360812197000342),(1123,32126883466),(1124,64609501),(1127,30254925989),(1128,16662251275426),(1130,219989),(1132,7444104811786046486),(1133,1921854294739407362602),(1134,25953394847),(1135,785430559880025483278),(1136,539329297475363698656260),(1137,199535),(1138,208745),(1139,215929),(1140,8741144315859009),(1141,25166254494254),(1145,8739493968646208),(1146,17207702680721),(1148,33471153305),(1149,8810551680010906),(1150,8741144334733376),(1151,64072388),(1154,8813030554043554),(1158,32805857940),(1159,25946046094),(1160,605607847986775398770361498),(1162,24268725297672),(1163,59091616),(1164,15971963998916),(1165,11970670339856969),(1167,7190898559489156),(1168,17075377132181),(1169,6836922120737924),(1172,28507736741),(1173,16040145817797),(1174,8315215636093454),(1175,4088820295309897),(1176,29167271566),(1177,27836125838),(1183,16863704746628),(1189,25953925304),(1199,17142477325474),(1205,50691260),(1229,7755018634352811),(1230,65663695),(1232,2143431678293348262020),(1233,61429931),(1235,16864778488452),(1236,31730012848),(1242,32123213450),(1271,33470904480),(1278,16449637537418),(1281,64609467),(1321,8600954972960825),(1323,2208356487588320457866),(1326,38401764895),(1327,7047339142091398),(1341,2291005908499087788608),(1346,22825623917613),(1352,16174089332370),(1357,17205419656858),(1360,27691655311),(1362,24202297252425),(1365,8777295615591586),(1368,17137237848226),(1371,3716535675418321423),(1375,59087520),(1376,32939022533),(1377,121515),(1378,30256766624),(1379,4263160936438345),(1383,30248877718),(1386,1718831175732067594806),(1389,39220172837),(1395,59085471),(1405,3091958432413905595406),(1411,1089476767167578647566),(1414,4229353629568518),(1415,7442766772962079761),(1416,1071859813390835029012),(1417,8741145934869076),(1418,11970669802986004),(1419,7444104398663094806),(1422,2165429203027643910),(1427,2143215012239865051183),(1451,33619018399),(1452,25953923248),(1453,115401),(1454,25282040991),(1455,17139119787144),(1460,115353),(1461,8353081678959748),(1462,65371323),(1463,11759150178277902),(1466,7984500744212),(1467,185097),(1469,970295055904879676420),(1474,11052161374640666),(1475,4475783382858549396),(1476,13696692466830),(1477,32939020485),(1478,16998448837268),(1480,25682597543),(1481,15143559839380),(1497,12531010440324),(1506,31991879306),(1579,8777776389260450),(1658,151333),(1667,3608518558708175368),(1679,9575588389724680),(1682,8811239537989274),(1684,17144228196409),(1690,17209454057099),(1693,13353360106118),(1701,19662509981209),(1706,9861050579038742),(1707,4293630999377502255),(1708,4186426006743361672),(1723,8385997507206191),(1724,13081841319566),(1728,2180108500249846241806),(1735,52773017),(1754,14112767688340),(1756,65369759),(1774,6909078241572869),(1826,17075377129621),(1829,4257882987718301721),(1837,4229353912158741),(1838,21043878585877),(1855,1755833598076016681005),(1857,4185967233640484909),(1872,2254760801407108962349),(1890,55937177),(1891,2180108711771348426797),(1909,33749828770),(1945,3807524265697766960),(1947,2254760801820231104557),(1951,3970782161138690180),(1953,4903334301642531342),(1954,17004902058137),(1955,13081841319574),(1956,14112633700895),(1957,16247378778820),(1958,62487739),(1959,31186830984),(1960,16383070510219),(1961,181077),(1962,13353362459780),(1963,7084723748284552),(1964,16455553885338),(1965,59085472),(1967,8354456611145864),(1968,1088250721305268557792410),(1969,33733826186),(1970,21516594318),(1971,33479309472),(1972,59085457),(1975,17209454072986),(1976,17280587112134),(1977,16936989728454),(1978,115407),(1979,31858448015),(1980,8811239533256331),(1981,20217631100425),(1982,3753622214583288328),(1983,10103418794548232),(1984,33737496747),(1986,24202298038801),(1987,30254932128),(1988,2198555448270330287631),(1989,203625),(1990,27295045803),(1991,203557),(1992,8601441397204130),(1994,17279518606498),(1995,1108699751952572242988),(2001,199467),(2002,11759150042456590),(2003,20280848440364),(2004,54368966),(2005,28506688165),(2006,171807),(2007,27432946341),(2008,9575587851280910),(2009,16318114931866),(2010,199463),(2011,1750639122740687368),(2012,31193145008),(2013,25953123993),(2015,30790475941),(2019,199475),(2021,33481133752),(2023,62236869),(2024,31192879792),(2027,8283473964521114),(2028,59093197),(2029,16383070511758),(2030,1107159247597303021520026),(2032,25140739734),(2034,115345),(2036,31455794831),(2037,9856648229432337),(2038,30256767177),(2039,59095241),(2040,17005177570466),(2042,33619040977),(2043,30256742553),(2046,16452047937679),(2047,29039083673),(2048,48054431),(2049,45665790484),(2050,15212555105970),(2051,4439156316898143369),(2052,13081841052814),(2053,65663678),(2057,14252497264802),(2058,2310277371435572538382),(2059,171793),(2060,13764334260870),(2062,7191378926837897),(2063,65629855),(2065,13699912116360),(2066,33481125529),(2067,14818675486108680),(2069,127732),(2070,13353363514513),(2071,127641),(2073,65663726),(2075,8315629299851309),(2076,4402949244878872597),(2077,161567),(2078,27686674054),(2079,5588619561984085017),(2080,17144231342281),(2082,59091664),(2084,65389264),(2085,7568867561991580686),(2086,17273863615636),(2087,65392856),(2088,33481142456),(2089,65376952),(2090,8389991567293602),(2092,24202299088921),(2096,33481134776),(2097,32125832838),(2098,17140191686818),(2099,30254901317),(2100,14536653850295825),(2101,11758256690334734),(2102,1803695023931531268),(2103,64584891),(2104,59089056),(2105,64583327),(2107,20217229233679),(2108,7047339143139972),(2109,32125832847),(2110,59093200),(2111,65399961),(2113,28507738309),(2114,3811453721503374023194),(2116,65642183),(2117,31998188233),(2118,15143835629228),(2119,16864779538629),(2120,2310277371435035669518),(2122,2092772303757417028),(2123,3912342493732356),(2124,11757019470249489),(2127,8385584355892751),(2128,2032932133820016195226),(2132,16314218419850),(2133,7614279932783750),(2134,7261744984563337),(2135,14871377054856),(2139,19661701529102),(2140,8671741699261602),(2141,10066997341336081),(2142,13237654558633497),(2146,31192866961),(2147,31184733832),(2148,2004973011832383542404),(2149,16385888058530),(2152,3428728063104145951),(2154,32126884011),(2157,25953925296),(2158,4404040798633553060),(2159,4259576243158081680),(2160,31326309001),(2161,61437099),(2162,65395899),(2163,65621655),(2164,11758256689549838),(2166,10316525698324524),(2171,32126883471),(2172,14177456430726),(2173,20218436406790),(2174,15968868846756),(2175,39489129999),(2176,24753937369160),(2178,7895482424924689),(2179,12944004434081),(2180,27690343953),(2182,20218436406793),(2183,3826102565609973824),(2184,33344815150),(2185,9293624185197060),(2186,8742593090368149),(2187,3717731396601003535),(2188,4510297602476296858),(2190,1958964517782580133918),(2191,1299467442984063494),(2192,142089),(2194,19661701529113),(2197,26747192501778),(2198,48847019),(2200,4295746193206367394),(2201,33603810979),(2202,6836920775150724),(2203,32123213455),(2204,2069644981265318058560),(2205,27425579143),(2207,4530145099213014178),(2208,25953923232),(2210,8668436978551967),(2211,33471426201),(2212,29046966420),(2217,17209452237983),(2219,1811173830294194124847),(2221,4259644135578884772),(2222,4088820294521361),(2224,19661703626254),(2225,50690208),(2226,64078549),(2229,13287601298080),(2231,2254868888900379158674),(2236,59091652),(2239,15146922623130),(2240,4475607460998105236),(2241,17210521779362),(2242,15143559574164),(2243,64087739),(2244,55932576),(2245,29033050774),(2246,64072345),(2248,3393263881845549202),(2251,2254040225876890908720),(2252,25143891615),(2253,14664681468548),(2255,21244223109),(2257,8178604548120740),(2258,25281250964),(2262,8812271682297498),(2264,13288140271264),(2265,13288141058208),(2266,13288140271280),(2267,62489275),(2268,4264742155754057),(2270,21043475932693),(2271,17075377134292),(2272,1750392831999753745),(2273,16796194261652),(2275,7587161848887650312),(2277,14041903603844),(2278,8177645701632135),(2279,4041780017593866776),(2281,62487735),(2282,10068163423646225),(2283,14042574692484),(2284,6019629290723229201),(2285,33350342356),(2286,14937676148402),(2287,25953393312),(2288,25550747306),(2290,21244223110),(2292,10877042234505),(2295,14041900195983),(2296,6486455074496136),(2297,7297070828166278),(2298,64852625),(2301,4475924120346904724),(2302,2649308844859672271386),(2304,65658039),(2305,28323174425102),(2307,9575450418356744),(2310,2310277970189191233038),(2311,11687544348772369),(2314,7258430177813007),(2315,8813023832140958),(2317,14041767813252),(2318,29045396121),(2319,28641955993),(2320,27687461007),(2321,11971017158466116),(2323,16248987803793),(2324,16386830994574),(2325,2310156205478112212106),(2326,17209451453082),(2327,27425588880),(2330,4511847916963993803),(2331,29577003156),(2337,5174429134292276250),(2338,33618242231),(2343,25550747299),(2344,16930540701334),(2346,188199),(2350,16315023723140),(2351,27836124305),(2352,27431622800),(2354,18973426985476),(2355,13245351814262297),(2358,62489271),(2360,27686674057),(2362,17208107942554),(2364,16387099433670),(2365,13288141058221),(2367,99006),(2368,98999),(2371,27017948308),(2372,28368792755),(2373,24202295128593),(2375,16245760019081),(2376,8812544541685409),(2377,1903624281370101055505),(2378,9575655502258702),(2379,8248979204441250),(2380,8176611681716369),(2381,1774244517161117179423),(2382,10068167992557078),(2383,27425327760),(2384,27029222036),(2385,19662099984910),(2386,17135891990664),(2395,8738247345995295),(2396,8739896604500495),(2397,17274131786894),(2401,2069753352429886537745),(2403,33344816832),(2405,16040144767620),(2407,65395902),(2408,2001853407806115343),(2409,33482459832),(2410,4367839246761165986),(2411,33484296417),(2412,59076255),(2415,17143154705570),(2417,59093151),(2418,65389215)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31032,get4 s31032 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31032 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d693b221488ae227972220a846a00f8cce0d28e864ed93ba4f1c1d283653bb776a37a6ec53b76cca37a6af53b310293ae2a680523338ae282a8c361b653af2b1a58e94b53ab1c093a704e978a152483720d889d4e7cde24d1406b01a81412b4c9562b4534715193454e5e1ee09da0f5472c066337877a5bba201001c56e34e8d6a4728005367c29a92a8d9d188c1d2188401334480114e3c3e228552df145817948fd54e2949539487ce424b7462f0c6921e18b883e0da88a6021813248f537351d81a6523534b4d2a22e06481a6547534b528967206696414c2d6964c296a54d0d81a4d297a515ac56a8ad89272499fad326e23a59b4ba30249ca90bcc0764d0412b32681290bacba20ba82f223b9e7d4c4c59675f52f706690914bcdcae1679c294b0c2c22128f024bc4e2b10985f21314d0710a93012f4cb8a2f449c72329e891f7cdc60288d3e16786f7114866392a8e2910fc42627142a710f82a61ae43331bd95a9081cf5683992d24b08276211833234187de3bd8e3283d92a208186614bcd2f64bc40ff03f81a63d6d3724164d9f34f8d9d2facbf62fa4c633018c613bcc6024c4464f019864d237ccde23747bb3d587b934ccf5a34c42030808ef102cc08e02c538b38e8e32390805233347e70ed87e53f1c93668341470518fc54e1d0fa555537f160a5a12facbea52b4c632fd8c61067cb92067537b294958d4ddc75e1a08b0d4dcd182424536f57d90914d9cef690b536395c964a066969d4d7d0924d6e02e7d8532f26ca52d424c9a24cb466354d866236690914d5c8c2231911d4d2c4d65d2533f7879d9616a9b394ccc0522a790f94cbca523ce532b62ba055488cf5e4884a3f28f80514c9ce1a0634ecf2dc8a523b35323312a1092edcbb690e51bf2438a5246f457315c84c14c7ceae815531736a8bb248c531336ca44d4c3cfae606530b23396894c1c14e70a53033248d9a8d147ff1ff97b2201976d4bfcfae55752fb4be85d217596cd4bed4ee17294cd4a8c5f24a847ff1ff87fa5d752f719086e94bccf02212a2894b9c58270052e33d49fd14b7cd363e447df1f796b94b6db267c49d7d4b4c8467a652cf3e78f9a2d8a5754b0e0e62118b6280447bb21183321ee52bb08889894add2b67214aff15a8afd1ccc7328a391f14adc87671452b33eb92fd097cd2e097402b00e840600a84027a784c218081254abe1c61c052a77caa0652cdc9a2069a1222cda0294a8ce163668e8107ac0ea29881e93aad05a40381e1280ce823aa8a012a1ca868c1529b7c0a0654a4c75a063814e4a3c4d63c552872128a8680f5273382a5a9447ca4a014466313384c6198a23138de3325ae4a833eb8a8123fc8fe62092725a4911e60d8e3660289063e9988538dce366219286580944651091f14a1d2725a4911e60d8e366218eea23f98823079446510873e83290e25e58b42616832e2978a4e61d8e427b952734a3983651194420e94e3723f8fa662043830e09fc128dcf5628d4bbf30d83ba31c48ff23f96922ef83ca60d4bbf23f92865a448ff49c88fe7f287d123fc8fe7ba987523fc8fe60d8bbe38d98592efc1960a58c4e2e380ea298890e82592926218bbe0d9529323f909660d467b298867928dc332211a0e628d9e994a3d11e5a48fae620928730d83ba7b38faa621511f23f8fae62048ff51194423ea98862ea911e3ba9fca82487d24af9a5223f511f3ea911e62152735b4960123fd6027ba9876061985a2ada0911b6c15241346d71b586da23f526f0f8957d48ec02a00e8bba2ec812548ddd961669b3946dd1b66c8859a75251b715b85766c141b339083b206c8a9e2909fb63019711449c51a76f511b46d91261499119449d12674852171cd8709483c0620288d3a5bd4cdb3368f1a26551e32d08b4635551a376e85926c6434701983453cdc8c63cd51970f684a622b512746d851e740511b76b851a77e510343f9102149853270751036f2851e6f150ff6f59c2a1469c5143ec8c22318a3a0144aff06386e71b98afe43e851e14e9cf143edd0a14b9cd92bfc6e62bf853e76350f712888ad424cd82333508b30892353f5c0723f4ccfa84b4d4339e8d423a04f372308f360144fcf1609d453cdca9e28f4f170249c3d053c50224e814e0e64eef0c4a48652e4eab023a59535bcc923f342ff0bf82aa8c84d5f1a2a3220da80365d94d373008f8a2924d3318e8ea9341cf568c1433b1428e9e141833a3034b1b2c68f3634188122079659341e5365944c137688f1a7664a372d48a3528ccbb23baa081081c0ae28c820605181bd2f3c1fa81e491f14881d215d86de24785e1250d6262508b6e2de96152b7c8125914acb72a8f6a72c4a873d38f52468a0a92a0cfa66144a0f2d68f9d032c572032499702a8d3a1609639240cd1e7ca486b3ea97e11dac59a16a9d711c1cd167af470315a86e6063462316485e117ac0aa3f445db63799c22bb99a9158cf7e66f455f1028ae22b78dd63458ccd12dd9ea83b444f10d818d) (ReplayFast.packedGroup 6 0x11586a6776865a1e286568e180e224e48670f78aad20bcf563d49f2a82a8462213482b53b8fa653a42730c6884d062ce7a09c8a8e014806239c8c4227b89e212981891c4cf922d48621062c4023428dae2a19dd63e4a4022d18b622d48b5a3bd9fe206291868ed83260c783428b745932d08b46161cd5685c457b2c4925113bc0ea29e427339c827212a806109cce7213b8062342840211e8e7a08881fe36b93327758f922d88b5a3bd80d209c8ed62b244ef0188e72342808a90d8402360a26239e80b236b8db213b84a608088764d581be15e8a9a4e3977a5dd97725e1937a467977d15ecdae3608db28888ac622b833e0d59dd68d6a52d15ac38e0fb44f7669998a2bb98d913bc08a04c842605e43f70749a050efcfaa4bf432354a82df3e99525096c3267b0420369e9b3a786891e76541bf468857a15d9b6101cddb26a29e5e2479b59018c70204e806201c995e69981be145858a01d87028e5821271441bf39e806201c9a667809e0636f9cfa08081be6c98e7202c849277d84f6753420333b89be27b8e060b79df506fc06201c9a6602b821a01d9cfa4269df60fc907a2c180720189a6601d821a02b87024269df622d9cfa7808cee7818dbe39c83be2608d02753a0f236b83f68cd8e863b5407301c8e79051cf26787407301c870204e814614581be644858906fc51636741473f4807301881be74b882a6a480726d88e7202c84927939d720fc858241a90c6177887612e9e1d01cc06206f9a9202b821a1c0813a01d882a74b840a39c80b22609e4e83c8d8236b8d9a12e80720fc82ce5b4814641c902a0808cba015826a08b825a6ef420310293ad06fc06206f82220869a0506fc0621c081be063a39601d9a2a14d9a8d06fc06214581be74a9a2a0809afa16484ee7498cd60c89d0e1229cd64df8faa26544ef1249cd64df887612e9d0d080c06206f9a2a74a8dbe05b85161c08e720ef8982735a0f212e8d3e16196d27438ac621d8a061778e2e44890d106fc51601881be0808e710c8cd2e3c988767cb420302c820213b83226d79e4a13de1fe67a83f10c8c58634f80b20c883f21c49bba0d29c9d13bda367589b0a0fc859241a90c6177887612e9d55080c0b21249a8267683f2164906a43185de21d848e69e41bf06f80626a385161c08e720ef80b275b9e4a12e85860fc84ee78641bf018870239c83be08081bd0c8cdbe0c89065080c0b236f851630f83626ee90ba41991c613d9a3612e8dae03841bf02c816e1c0813a10281be6a09d628f4898202b858683c903209aa30906fcdbe14583f2419906a47190c620b84f6648816e1c0813a1029a36757a3d226080ae080831a83c81be0da958a15a8dae7dda58e09a43bf4e98e71018c06221989be73e9e027818dbe0ef85166578cf93f4c17606348673f499121c0806205d88653f4c06205d818e367c5366678cfb1c0886704e858b310830915fc8c244743bf33ba1da0ef438725491c9018ce720188e790bac1de0749b55018c2ea01883866578cfa1c040630ba80b215f858a018482b79a853674b458b02c857e1c081fe04e858a2818ee1198c622714462734f862688646230d5833e30340631889b5e79a9d2a79280623f446230638536198458b06387021629e6a3678dba142458b14d9d2e36f8d9d0e1c0a202c8702145857e73e995e781806242e90667daa1fe87d9b2616c9df20e19c5115fc51620a857e1889b6274b85824ea806216290b9188c29a4209f6a41a90c20ef86226be482b79a9d2a0a6806267a90b915fc57e198dd2e36f8d3e0a68586198457f145870201890ba419906a7da90c60a699a215f9e3e0e19cad15fc86615f85dd108c2d693242eb0ba842273580b2747806674b9cfa1c0904a1239afa743809e074859221d882a17944230ba818e4ec818e02c8702123904a4ed84226578cfb04e9c520d58309108c06206381d214d9e1a79a9e4a21d859233e85e64329f1e10853b76c985366d753b3753853675b504b04e978a41253ab07485e13fcc13a5e24b077808a2b3da9e090e1c1fe2458a2a0d5833e41385690bac51603587023608db236b8d9a0e19d4e7359d6e75c84be0ef906a3da90c675d862220b9b0a7579c0207f840a245838e2228a9a8cf83564eb83ee0baa3b50e1cd9a36b8db2360851602c848e4ea838673e9d1e74b9d0e6be81d20198622027882b4328ff203b82d66e7834a6f54387145882a0e181ce0889ad64ed9c5120ac0627929e0e77d9b5233b88764f1438701885161c08cfa20a8386214889e5c893b24f1870213f9e026578f6a2c19e094ecc70213f98c66d78f6a6d98b078ed868a0d08b0615a43871c08de613f8cba14583f241a90c641d8ffa018840a4ec809e2a190de0e180ee4ed9dde0b59c520d29bb14edc3f241a90c633e8062188a0da21d9e1d0e1c70213f81d26579c520e1835615a53b31c08de637a84fe1459b266d89b5e20b8f6a6d39b666b590de8ed8386185482b0fc90667e38cfa0188702102a1c6)) (q (ReplayFast.packedGroup 6 0x22788ae3e28c8510ace32192842a14187360be4663390805238c995e7808d3e3668e5236c9dd64e287827f89dfa45688562c18d023a684a611e84aa7769dde1c29d4e69986a60708e066c98c420758c5a2ce94d1096d95e1c08d0204e862a0c981762fa825a1e6a1b5096c6228ef41a3001995e34f806238c8e4238ea58e25c8e821988dbe7828d1e1969fe27ca8a86389a44e106825a0228156068821a90b867213382ba86486d5389cd3e9638e3a25c866236f9e0a3479f2a38c8e826578e2638b81762788b2a0634e2f31084260ce4e270ef8e4225c866236f9e0a77fa22234fa1be3898e2e7778f2638d819a28a9b2538dd84a3eb989138bc47228a8b39389cd1e38c8a0630f925271484261a1a5421418e360fb4dbf3da9e01198ce426578702340862a3d58176054866125ce58e3908e327808d3e3668e5236c9fe22a19dfa2c18dbe12a9a66381816a0ef81d625c9c51381df5e77d89ca2538dc36178fa66184dbf8889e021c08d0218aa0e605b816605d81c249f83be6c99df6064819a272968d367c21a1314d3f100840a1c04d031c08de24ab4cfb0698a5690649971458505001c062001899605d818e18a8cfa1b94cdb0fb8ba12cac6222e84aaf3eb9495265c062001899636b8e81265ce420148e3a38c8b2a1008cda2ca841a3948e420148e3a38c8aae96b899533ec402390805238e8e324ca4997265a1bd2cace420148e3a38c87021028b2a336d8ae28c4b2b38c8e4218a81661028e520148e3a86f98ae96b4aaf10098ad265c1660888ba2063454f4919ec9106c54e18a40730bca04a24740070188006390805238e8e3205d816a063862a1b9840201c926e2658e8234284aa7f89f2a11e96ae07082ea106499705d818e18a8aae390807206286e5106cb1220a418b1cd816a31088ae2278f8a062407305d818e1b9816a01c8aaa3a08bbe12984aa070847a2ca40730ef85ce888400701c9216018841a0018071192ce420148e321009fe22158995001ce420228cda001842a3478ee205e803204f92d61cd883a3e288ae831864a18840074e38cda86f8936390805238e8e32100938a7f89f2a2b896ae07083f6056800637784a233bc62222b43f70228eba1cd835622b400794f938e145815a377862222b84722c480060fd8829336ce420148e321008d0a1299dd64e288ae2b88c870d58ced01cc06201c841918cc166063435b18ca42d080c64619c9f2101cc35a01c821a94740730d69fca888816606385ca18a8ef27d78c862c4a2ae2bb847a11c807208089523c9982d321c16618a818e07d8ba1281ce420148e3a28143bf0ef8321281d38a7ca8a862b88a05186c9461864a071b68c590d6ce4294f835a11da4e22c4a22230d96d27f78a050d6e53e3218e3a38c8e4228a8072336820211c8b128888c367f784b619c835a1f494e253794da4de94ed0d6c77a94f8b128888c360148402192835a33be46a1884cdb014840221d8f2654a97866128da60669ad610a815a63183560cf9f2a9154a2b3908a29321ce4239484aa129847a94f8a2a2cac2ea0808b1221d94d52c4cb126c6856e6c240076d69b1a6d79b0a3708cd60014b1315d8fcd2bbd9da15d9a452abd99e148800128ac4263b84a07109a039265c42686a441b0188702378813a1068e4218aa2b637788322158f560c988a62d4a4e90bac2ea6a181da676491f1308d4a8d1477b0fd9ad512dd22e115c34a2ca441b1068c367f79fca1c0813a378840a3908e3a18aa2b60148dde1458f560c98a3611586167b78c0e7ee81c28418c6e644834a631998a366891e6ee999641d84b63fe848a62a89521de44b7644999664898c642e8d3a12d491f0fc95b6792464b66599226318cda66942f30bc84d1106c70204e8de2390862a8ad8dde3d5841a667862272a441b1c08de218aa2b604e8e42377875a0598516888a58e1028456247a1be24d89961d0867619282060fb9bd67299b8e71d8cee10687da08c9066321a255265c702378862a8ad840a1d0a58e08183ee2b2491f0c9862a0598e3a3908de21028d9a1238a867ee88460d581c24b99ad5115c32609d8e3a04e8de210293022a19fba4fe83621a2418b02281760cf8c75018ce8e39e891e115806239c818a12988ae2a3805265784022789dd6188491f11580620629e0226583e224788ad265c0620629e0639e8e721159e0236f84a636c84aa11e88ae1c29a6675383b62b18a06189859e16d9d7e6c9a33e90d445739c8e7a0629e027818dbe01884562a38ab20148c423429e06657840212a847a6999d4e0288a8677586f61f78f9216d9d7e2d18b622d69fe26c98dea070831a46144570188e7206284a6115491f19c8a29115c4567f28e7212a847a6999e06753808a90d87de75f445739c8e7a78084aa699847a75380a236c8d0a7818dbe100a58e2a19dd61f78f9275f8b5a7f88dea1158ac61bd85b66c9820e71446f734f86f5115de0611e9d4e12a9a661f79d7e34f80a27778a062928e264899086) (ReplayFast.packedGroup 6 0xac8f0a3cca0a20758b9e0d1934e029459706280060188e5a33d939e3958176063816a1c084021258e4238c8e3a4caa2220519d667949dae7848596135859a3c99e366d58f8e070a0e64c397f91c0c18a00180623968cf64e78e5605d818e05a85063908e3238e8146817870212b8f3200a98ad1c0c16a1c081470ef810b0428a762988e363ea9845042ccda6088a6660a406300180622a98db239b40630018176063815e31089be0628cd239b89ee018846e11f84822f3876a15180a63168952050914a4848d6a35c8d2e05140630018cd239b8a8e05781763108062042876b2098309042c1760628496014818e05a806a888866216981c20e38ba1026da461da9a9101ac40224040630018cd239b8a8e0148176063815e05a8172310809a01aa4e20428062102850a8969eaa0158c963298cb62b99221018c2b2151806219880aa31f409b0018cd239b8a8e05d818e057816a05c806a049a15a02688261628546018866231fcc5a31f406b0018cd239b89ee05d818e0578c4226f8bce01aa25a1bd88264cd406b15180620298c5a34e895201a4d0347e8cdb3ea91d1334c00605d818e0578c42062849e1218dae88888260c285a6198820a40b4bcf62a858a2fa464b4359af916bc0c22f340a71929e49001c00617f80a5168c5a279189566a045a3252894e6a240a716b800611b85ae001855a029939e100849618085a22348d1e2c1cebe4e246d348d9d55168c08a05e8132063a22238c8e4216845af00185fe16b40e7018854631682b228a80e516bc0060298e564e785f2180818e89d854616b8d4a11f846a38c8e4209d86d23c98ee20ac8292336934a81786c695c83bd16bce564e785f2063854631686020188e323908ee20ac80aa31f85a316885ae2c18f8a3218ba131fe2223c29619316ccd63389d29151c5467974a2b01882b25938a2a1668ce269181d6255920d16bc002631859a64845a31689b0a1659b19168c5ae1689d452fada2a6a3852a6914b076d39d5e1669da528adce2735859a6be45071419e551b4dd0e1b49e19281dda6746852a78e497319885b3169820a16c40a700185fe029808a001855a1278e6e089817a04ca4c28eb8006127840211b8496198a222240ceea8198f327e58d56240488387292e281947ab3e494067c046f77a69f023e646d78729299018c06275b4547749852a76c40a700185fe02943e70da971a46442b31ca9b5d029c0061b58e6e08987aa89da45e930818e15180a60aca05e819a59e336884a1bd84ae0f9a0391bdceea967a0663c28e6e2818ac6438847e25c86621ca806222080aa31f8cd61bd9e61281cc0234da3e624a9f2a334888225cde6a76d9a8e1f79d6d220c6621ca806202a961a7989a8a1f79db10fac88211a42b31b58e6e089a27604ca3ca05e831a021a06625ca59d0a2c20a0da40a71ea8546001a22228180a679a9db616a9b5d029c54600187aa281a2221b58e6e0898662120847e0efa276063872a0668ba20d280a60238a2a2b18e360a29ab233691620ac846a3298d6e52986d20fa4a2b3c38306257a402336a04634d43078f9846a3008d4e3e440a71ea818e15180061b58e6e08983be281a22219884822e8819a064847e209a27605e813e029830638d8c8628a934a3ec969928acf564588fca883472b6be852a6c6430704f9ea28f98b422d7895e33683061ca4a0788886d639b822689da45e930818e04ca3ca05e831a257808628185a60828ba1281c46a3248d4e8658f9225cc20a82647ab17c80051e6da466a485aa676476b1679a3516cd2f270045a716c85a675c859676e45b37699e3e1679d5d169c5b21699d451acca4a1ac8ac5151c0061b58e6e4d18226151a2768eb808601d879a023876a1c08ca611f846a3c48c662b18b42914479b896832604e9ec63a79e9a185878a8ed86991dac546896822689d92d28f247031d184c91b5c6021b59e6a1c085fe76d848636b9d6e167a2211c0e3ae021854604e9ec61c046d71b5876a1e685fa0638f9a2238ba11e6c76a1b58e6a43e85f2063a45e1418dae3668db236083be10a8f923e6932e44b47837599a360759b091dae3ae02186d61c0c5468968e9e0c984b236b86165c346631989d7275185aa6c246d71b585f291746d739a90fa7754663198876a1679b61198ddba16d9b19192dd1e14a9da9141ddae14a9d2110ae20a370825b29d8a6261e4063735852a7514007018818a10a8e822a68aaa0018e3a38c80526579e0234f8c361418f6a7828d1e09645071c08d020c986da850442b06280060188e42394a08a3149fca30d8bbe7f781c26c98e523ad9dfa6579e0234f9dd6366842a7d584aa77d9a6633a89ca07587a910ace3234f87020ce8176281418b018818a390805238e8e3234f9329039c0aa586407301c80e6247425b7ca8c8671441a30759b25062c00601881a21988e82062921610a418b096995e062442b1988e820969e0277f8cd63908e32657a1be24d842a75f8a2a6c988e27538472))) (q (q (ReplayFast.packedGroup 6 0x1847a33f8e5e08a85861328dd6387458733f8e0a16d44cb063800628a8cfe0118d461018e1e7ca8dd218844c71698a6a295982108fc166011823e0fcc492269423f0018e0e38581663cd8046101856616d84d1080d0ca4309f1e7d182020fc9e4e6d490d676a420374b864a73841673cd804610180063728d4a3918e4a08f8472122822a5618166063911a0f682023448b22168932a34042030018dca08042eb1789b26699809e1de42b301988dd08fc006391804608f84d2059818e18684c908fc0063728d16109820305a8e1d05ddb5a15d9db1026e5a64a9407f2d08b5a08f40470118e4201f8a16080800501fc0060118e4e561818a16c82ea3928e4637284c605d818e28a911a0ac84be01f8e12888a05e026407f39085863928eb638e8e4e3729f2a38789fe0cf807d161d29e4e68a664e442b300185b216141770118006393958606282ea3928eb638e8e423728e1638682b212f81760059f2a2b88c8601f42b3001804639385b239184c2561818a1d382b24e88fa64e642b30118006393885238585163918e4a3ad8a8622282b116cc04600195863928eb638e8e423938dca1008d16159938a7ca8e1e080932a2b889ea28584a20628cee888442b2968a7261142eb01180063939586080821216c80060118e4e561820207c818a0ba8e4a3ad8e3a37284024caa221080ce4a3ad8e4639384c61c1a18e08084cd0bac0460018e4639382ea131821207c80060118e4e39182ea561885225c84290bac2ea1c94a1707ca4e126dc3ee01fdca201f9c51266d5ea1be97c525cc5160ac483f7949a862549e410acdca66b59c520ac9c01161c0463938e4687e457f23088c628f44cb08490fd02eccfe16d4047001804615580b90fdc3f6220a58d0fdcdd61029fe25019eed02ec006011813a266407f0769ad501ac03252f406300f80ba161404701184ca018800634584023ba806a4cca5be0fd406b8198c0201f84aa128a05e01aa0c283c857d1f7c56604c96d5132c4ca0188bd601880060118d161008e5e35e90fa4a944cb01880460018d161008eea3988e6643e83f71648f0601a42eb08490f5018c4ca0ba80620fd89a5018c06213287260fdc2ea01884ca46580450bac4ca0188826001804634585660ba84aa39f89f23878dce0fd42eb001804610084ca01892d620f81b61cd856634584ce39785b60ba8e0a8f7406325c806213281f607c87de0dca2211f7c7de753497301884ca00180463458402022856604ca58e05e8e0a27c85b639f406313280611e0ca3a44b892a85c44cb17f8972888404713280461e08dae3678e7d1e0c0461e083da1328a161e049a70868e7d1e0c046132806218bc1f616cc16610a45a760a8a52611442b43f818d018c18a888404713280622ce84ca018800610a8e0a3848e1a27a89f20638e7e43e911a16d803a01191ba8f2892e062939220a8a664e6442b132806210aa1f9161dfe2161442b18b84ca018800636c8e5e12ea1c24a585a620f882a33c85b210a8a422918c02844462f132806200184c61c18e5e43e82ea04c8b1238385b624283b618b42eb062882a1e082ea1f7dd7e78187de699406313280060188dae819a05e39f84c627c8076269a0f27e8a4e1269cc023ba8826001818a4d58aee2698bb280349a70498ac602e8a4912fd4d63eb94e9026e03a3878d0e28c4063132800688883be06284be01884ba01da4e202b9fa226d406326984c60268e5e077806126dc74204945b77f885b5169c5a62ca818912fc4ca26985a612f89b633c4b3b36b874e1304b2b20f8cf212f4b1305e80761cd84bd132c60213246637aa9f6516cdd667489e5a6d58fd679043032d58301132c00639990fa39884ca19885fe16ca221198c00639990fa39885fe198a222132c7463ba84ca9698f3e48e85912bbceea2d28b5e08f8d5605d9f2928ad912657851a00049b70e38371269dd4e75f859e78148ef07d88ed240c1be4b648ef030838e8f2477b73e9a6677d877a88f43476999b267779df677f8f260d1477b77d895277f476b2bb9a65068c2ea0689a651c0e04a26984691b4db5e1489b1916dddd63e4459703a9a05068c1a277e44471de9c510b4c952111814102accd602a8f2616d96190acc5827d387cd062cb122ce41774e08fae4e640c704984c9029c9b665f40637599dae1679e59001c18a17f800605d818e057816a06280623958e5a4e780a6031848211b847e1418bce03983be39081d616b82b1031c0a6001818a0188e5a33d939e395817606380c61008e3a126898e0b489e623a9f2a2ca40e77e596bd031c0a606280624e78e5a395800605d818e05a80e62ec80c612ba0a1039c00605d818a05a8062390939e0638e5615180a639683be88880e612ba4e20ac86d20668f2638d40e705d818e1418cf605a898e28a88ea070954240b838e2a140c72ec8f0a14196be03988ee031a079029c0060628062396939e3958176063815e05a8172165846e120847e14185462f38e4216b8146) (ReplayFast.packedGroup 6 0xd4a0e22938c367b3922e7f79eea1f887ea5b485b6097818216a8491060c1824979675059cc2a30d9ece48b9fde7ba96d207c836e3138faa05985ae1f485a254441f330a8c367f79eea3ea8c3631b8b6a7b3922e5b485b24c2968a55c969e07c8fb916ccc3631b8b4a16c45b730d835231b8b4a7ba87f20e785b33b89ec90f0cf4a26883c116bc5d616b95d62cc960916bc3ea40081c645d9a9684c9811059d53e059982d16acfaa380867a8dc9841097cc2a54597e65768f4a09745a3554949a2b383123d2a3fa6a5449356f95e212495e511fe1aa1bd43e70e783521fa87f21f8a0e20f98ac230d9ece7ad847e54685aa607447f3ea85a255143e730d9ece1fa839e0f9847e5a58faa59b43e730d8c6e2d29ece7ad87e21fc87ea5b4839e48b88fe1ef83e6546981e577800e5fa966e60f80ea800801e0538eb25ee97761be84d6690866a69743e730d9ece5b485ae0f9818e3ea95465a59606175a0020ba97d50f9deb65b4952e5a0818e57c83e661845af5b4980e597950657196f20f9c6fe0f945ab5b485a2577983e19e9eea60c45a31688faa603893e5e645a33b4800d161e11e4958f3115fc9a22438a5246c91662734423017842105dcb7205d4577065a0d2400a529152d1768ec43c330a83c2273425f5f998220979669067cc4a067449326890cd121c3ba11fe5c62d29eca07f8bbd0fdcdb248c43eb03aa40d0f9c5d697183e62d2900e56791321fd88790f9cbbe97183ba2938b4a7b2817e07943672438b8a31382a23b78366825419f243819d0e7c35255f439320b85910e1c2962028c550c7caaa2ef42eb1bc829e1fe8b1d039d2a24a140af60f837a612406b30980e5007c01e00fa031007e03201a801e00e80ae153426b0649acd097c3121d2422b0c497e5080c7f200341f789b9af107cd68a03a94a9075cede81f41cb3ea9499052c31a3d58846046839e05283a105dcc2229e41675a298066188b3261a40e730a88fd020cc360ee926231a407354a982e29b983d011c09268640070018082393807201180c218085f28f2895e11a8c9235480cb3998e4e16ba4f22598e1d020c04601c80c21018082039849212280ca07c807604c8a1633ca58e7e88e42015a0f20c783ae09a83e5039c08201180720308406001817603981328f2a07a9638e42809895e152846a39f8c923298d4e8658e1e7fa88ee0e48bee05ba26a0da40e705d80e60118072030816505dc0e601c8046001817618b8ff638593960fd417707f81f622b848e1c8a0f639f41678f2873620da3e1039c04601c80c2001847a02280e61f79f7281e40e704c80c207f81f639fa0f68008e42072408301180720308dae020847612287020598bb207c82f1020c74636b807200184d205d80e60208e7d039c1762348dae134804601c80c2059865a1c080e60018dca83d84ca8eea3ca310856a1a1972505dcdae23480069698072011840607f8b0639f416731983e9042c5a220f40e701180721d380cb22788ee22b408302287dd01cc046032848201c80e6020a2222409586001408301180ca124807239f848a11d80b6020800621488ae56189f2240a36a8d183064c08ca634a8ac6387893625d8516080834a1779bb277f87da73e40e70328046122847612480823ba83f101cc0ca011848a11d849202080062478e4a01c81660efa222390829256189b6048810a0399df9059c046032849211d848a8da891d039ddae15d9b5501cc046032849211d848a0208071033cc920ba40cb02080461018006032848611f81764d580e617c8e6617fa2220ef80ce20995861e6933e3c9822a89d83861e6898e0598952336982d039c1764d58046032847e11b848602084060018f0a9699f9617c8e6617f80e6026a0668288ca6302882e2d28e1e0e689be1d4834a1619bba16881d60338d72481906a4289d2e0979d1d075d53a3eb951505dc0ca3938005033db5a6a281d679440cb020804600195860338902032882a88881a29368e5e27c87361348566132a27625640cb001958603389024d5808201184063baa06696794062098c023738f4e3628e7e27c84ca134874e1cb84be21384460e280ca2d08bb200486b1033c00656180820118d4a15f8e4639281a20ef882a1da817616a872211a80ce1d4898e8ab895254e8fa654f45ab3918dca101889e22b84d23e28d16132938a27a85a515fc04635280063728406392857e4ca45a72b8862105dc17677f45877909a860b49e51132cd161598e1d0fce0fe43882f10e1cd1202387561988e1d0d1c1a661242eb3298e1d020c602020422b26f89fa0b481677939b5216a9da9020c006561804605980821238e7e088822a063847243f423f53d911508ac16601180821238e7e2af8ab2122847207380061458556004890208082e9020c16601183f20019586001816608f822a1348e7e2ac8abe08881ce34580820d192b624085e643091c63878dba1329cae6b59ca60e19a05132de4e4759e4508ac23e0598f360118406)) (q (ReplayFast.packedGroup 6 0x1187161548ef906ac07a08040e7053816606a8dae0118276053816601e941a57b941e5fe800e3079dd636c9786039a40260b967e390832e2978e35011c7ea011814e059985650394161d18eea08f8f323cf8ebe3b282560a4d38a0e4a065095c166011814e615874608fa0c260a8eea3cf8f3219f8eca3af8eae7e595ea1e1984e2de8c262b397c60a7941650387be83997f65e08f4a20487f206384d64e28fb681986d64a985924a08f5234a9f1e7c5829237c8e1e3e09f5249a927a611910646a962e1db8afa1aa825673790a2766429339c8602120952603a9a5a6958dfe359423f059804605381ab36b9855011c7ea05187463ba804606a8dae81590e28288ebe3b2802a4e2940681993c20e441ab01181461d187863baa0e65fc95be4ef93c23058dae81590e28328ebe3b28682194867e5f9938a0ca92a6164846606a85c6180950229d80ea48aa0b1011c1461d18eea1d680468158ebe3b28dae438802a4e2884e3e740471fc818e05187463ba87be01192ee4ba8dae81590e2558a0ca7e58ebe3b28682194867e576959a1fd938a0ca84d64a9859210e846606a85c6180948229d84425779f52578819a16f90b642f910a3f8970a2f6a1d1011c7f205187463baa0563af8eca1a0865219f832a36b90e200a938a01180c700f8cae00b8e8a11a80c5011e0663d48c021b58dae3ba90e200aa0a206392a6164846606a860212080463998e1e38f815e05c835281e854d011ceea438804613583523c5404705984be5dc80ea0d4804506ac02a69d82f1039d2c2039895e3f08291053cf0a051c07a18741171fc87e25bf40af3068fdd01ec16601e80ae1f8930e06a81160d181aa1f8835202b807a1fa816614592fa0ab814e09e8fae4d09b1e1d0a3165c68b4205141b33389cb5051e2224a49c1e3998e4e70d8f927b8814506ac1aa02b87e20d1835201e85161fa81663eba2220e79342172860270741ab0d1835280087e202b807a1fa851605987be3eb83be0e797e258585d64d087fe02486f221e912a42a854102bc34601e87ea506941e02b81b20ab81aa05a8696287983e05f984a380823d06cc1661fa807a61595ee2e183460d487e25fe80ae5e185160e781b205a984a0fa911508fc16644589a26158a561f897fa3d28c1e1ef982e424917a45a905e273823e3e043eb2688a56135928e0ff9c364768abe3998e4a45d982e707a13e3ce40af145807a1fa834602b87e21a5893a05f835205983ea61544431358e0215090a642c910645c970a2f695090fac51654a978636997fa135928e2848e666c79c3629d982d02bc1661fa807a615952a57b87e25fe83460c6941e506835214580ae31097860e784d636985ae4a39c1e6128e662999c350d1c4423eb87ea1f8807a5fe8f4a59f84423078c460d487be0fa952a0d197ca2058eee13597850d1cf4a0c485165e1894613583e6206970a63a95ee44391122f89ffe1e4899e2d0a16e92f83450fac7ea01e83e9110c16601e96aa05987ea01e87e260698562008f4a0d485161ef84425f893423bb4443059981a61585164d097a625185ca24f9c1e18083bd02bc7e201e87ea5fe8f4a05998561ef911629ca516477916a41789d602b844208fc8ca08f8eae47f98510fac93e5e140af615911602b8a7244d899e542439f86a814e2d887a90a9c84a928928501ec7ea059a58e0e781163e98faa05995ea07387e25fd940e502941214587be0fa967a36481b25f1899a5e0984613582a6613807a05a98390a9c1ae0ec87e20a39a76896832a1909c2501ecc2a204829e3b78f4a2b38eb201e8c8a110926a49e90e64c8845a0a9831619b89190fac16657a83e65e0439f05987ea0ef8fa63ea87e25fd85160e783ea13b967a0eb82ae1a5814e05f97824a384d63699c46284866a398896113bc1663ea8fa613b44433808c2a3e043eb3ab8eb28c6984d0e7c1661fa83be3e98faa1f897f6503a58e14595ea168831a0fa983a310978236985ae611819a0e7984e30984410e7c166503828e4dd839e60a928603a81ea5f1900a24644431458faa0598fa65e08da657a940a1ef85aa5f1899a11045af1458e42097903a7d4a45a24e856a24a8f4e49c928d110c29e3ac8c8a09588123b78ace1358b9231285ae42a910a35d85421db8af237f8dfa18485b24708912110901a43c81d516cc29e3b786ad16bc19a312900642d8fda0798a0a17045ab0d4a0010fac1661f897f63d285161ef8e0230a97821358da615090b242b901249d83ea3e0982a3ab8eb21e8984d168cfaa3e987ea05983be1f897f659e84ef24f9781124ce42097912e5014183205831206481825c243e70c488b289243c33e994990e7cc3a23c425f3908a0e7d441f32cf830a7c09a69060e0768b041677f287f20638c360f9835231b8b6a7b3922e7f79eea1f887f21fa96d20e78c2a0598182614984a60b95ee13b9529060ce020d4a0e2293922e30d9fde7ba87e21fa87be06087d254595025478eb223383c1060ce02) (ReplayFast.packedGroup 6 0x45c51604542a70a9818d046c51604641f314581f111fc51611f46f714586f520fc51689d458b145858910fc43e063483738a818d081c206063482f14593050cec5160ce482b145a259005c01606348231458c75137c51613747e714587e5202c5162514807145a331200c5167c047ff14589391fec5163a747f3145a45d1fbc51684647eb1459a491f8c51631e47df145a3951f6c51686a47d714593691efc51680e462b14586291eec5167c647ab1459ec5159c566063455b156818d155c556063416f05b818d13fc4fe063450314585011e8ce0e063479b1458e1d143c516143450b14585091e4ce16063430b14583091e3c7ca15447830ec83811dec0021de851e14699111ded95e149990d1dcc7c657543630d889dd109c42672a9bd614d9c5100bc02e81641ab00b81a915dc02e15d404700b80450a9c02e0a940bb00b80b9026c02e026476f00b87811dac02e20b476300ba195153c02e153475700b92a51d4c02e4ca474f00b9221081c02e081472f00b9f211c9c02e49c472300b92851c6c02e2a1401700b8015041c02e041470700b92451c0c02e96f46ff00b92bd0e9c02e0e946eb00ba52d1b5c02e33946b300b92091abc02e36546ab00ba1910afc02e0af469f00b9dd51a6c02e89f433700b83351a4c02e363468f00b95611a2c02e47c468300ba0c919bc02e62b466b00b8821198c02e7f8465300b9f29192c02e7aa464300b8f5d18bc02e7b0461f00b8ccd015c02e015461b1f18551139c4e674f852677344e714f852e73b40bf00b8b5602f83367bc80550dcd96281c98d50b0c00e4f742530039db1091cf02101840e21282c21ba417b3d5a265020c1fa0898081056c15a06340530658eaa8ea404b0a5a546091905621da04d00fcc3605983ba5c9402f407803e96380e2014802e23188c2012a4be7d4817906dc7f61398b1900fce8a0dc862e094861a1879416190943606d802e00f81260148cc23328c9e4ce938a3d5935696793da15a87c20038595187c61e0144373094805218792c9094cc1e31481b600f864218b861a3308cca32b8c9e3ad938a2939356967817e22087f615a825282c91da47b81c6405a5463eb931a4fca0027a1903211a8371190c05222f931518bc1b618692ee01492b2187cc362a5461b038802e012861a05e45431508ba1186cc4222f861a7a58051186c0e20148cba2308c9e7d48e1d17ec87200145f71499c2d06dd04206d45f37609d521669b2917bdd8a30f8ada0c98f5641f83ce13745e73d583261d893361ed45e330f800e8bf45df815a1ca170c32e2c145bf05983ba2118119039ca8e039427f09fa30916bc52e6bd454381b851e3c544938969d05109c42614c853e71944276f2853a6fa42fb7829d328969125038c0e217d87361fb87090b1d1b66c542477bfa54506ac16e0b140e31fb80e21cd8541038c0e2241873682981aa1fb873617ba3be10982460d2839d091c036009812636141ab1fb87360f48bba09ea2d615681a9038c7361fb80e217085fa0be828e10982920e78036009824636185be04940e31cd87ee17b84268ef85ae124a3460d280e1170c3d21fba3bd16fcada36c8b9a1308c2e8554513249851116dc10e8e645af1f585ad168c5a259885a25da881e5eb45af1cda4f516ac16622845a316896562069759168c8162b74593065836515ddfe283745530038005150c5fa8da44ef5529ea642242af10384020ab44bf0dc9aad124ccaa35b83e9120ca9226342a70b082763c082a610dc00e07dcc9610d8e168ad40af29c80ad046c11a07d96b9110ca5a15d43f31dc89990fac00e86e439f003a321075c6fa0754393335a2010d1c00e3a8430700386990bfc00e1a442eb003869d0abc00e1a342930038689004c9fa004423f003a34906ce46e35741ab1c682fd038c00e038414f003a3f5051c00e8c04117251884e11f40cb29a9515031ca6660c400f0518292003885203187e203281661f893da4f591f2574823e5eb86f20a7976a20181161728eea1ef87468158dae0cb90e28328ebe1a08652600938a0ca92a6164846669d8b1e54341170598115031c1460038852031875a032e05e06d82ad031c1660038292051823e1d687f206aa05e3ba814e1d1a05636b832e438a0a27e58ebe1a0865219f802a031938a2a192a62d285920ca8d2a1199a7606c95a256485ca0d49eca135928e0329c1d06cceea4388dae1d681aa059818e0d181b25d694fa5f384d603a82ea0e3801e67d42eb5d683065f6819a67384826c441b305987be1bc81b213594ea0ba978d0d1cdae17183f10cbc7463b28da10abceea1d18dae01190e200a404747c8eea1d180468158dae90b8eca8288a863e283910a4cfae00341b37669ba606c9cdd08fc71e3be8652815407b1bc878d011cdae08f400f1fa80461fc800e8178079095cb6e8874203103840a1ee93bd06ae1aa1b540e726a8491011c7ea01180e606a820208fc7163c0a056438802a8288ebe3b281b60a4420306a80e6)))) (q (q (q (ReplayFast.packedGroup 6 0x78845bb1fe880216e85011acc00e8b146ab01080264b746134c49df1183c53273945b316c852e1499d3516cdce614f9dc1165c1528548afd067c36a02187dd01fd33a3008e424e18a3a01f819d164c86e001457f3318975106c40625641f73e181f50e1cf8621c436729885910d6e42a4dc431f8718afd0c5c2461c8427f30f827d0b8cc4a15f42bb1018769081cf8608141b300381b1011c5de011419f1db8761052c1a6036cf5a95140734d8955252a81a653b406b328840232f879a1b9401f00780da3ea8071007c01a0ee8c36573958a03680727b383ba48b8c367fb8c6e2d29eca05f814a0078c722938b6a2d1803e093816601a819e618953e61a89a20ae900607985d25e442bb45a8d76276962a37c8eae3df8ac9067c19e55191be554419f067960616587c2839980d067caf64669176424960a03a8fc5052c7d2584986e23f935e62340db30d801a05980e23cb87e501ccc360ee9ece036807248b985101ccc360ee9ece00680da60f8c2a573982e01c803e0938af623391a645b89d25629849036c03e093831e0d6a0064668ace573801a036981e7ba96d296c9832577819e5ee40db573831e0d68eb2036814a8ae88ce573801a00f80860c7835a2ba88fa0ee81667ba96d20ae801e3dd9a81052deea60840db00f824e0d6a00635d924e46b8fe646690e63ac8c262dd8ace57383ba30d801a296937a268a12a4fb93e64fa9622235814a5b4a5b20af8df65f995da5ed87f63d286fa0a78ede1ada17a4c882e222086121838316036435b0ee922e00f824e573801a23f98267ba96d296c8b8a610977e57997c24bd80ea1be829e8e3917d0c7cc360ee9ece54a95ce545831e48b87d10c7c01a546937a7ba951d0aed82203a95e105cc00201ec07a147852e65a407b6578522667401b0068faa7ba8aaa219831e00682ba40d9362070816630c9fde3f481721f2899a6d59b1a01e979e298979101ec5d6135835a61a968a601827601e97d10d6ca62604969e09d83865f742bb55f83ba05c801a2199eea40d8fd20ae85c60d994ee55494aa0f987ca544827601e94fd0aecaaa7ec8b4655f8c327f7a08a3f48b3e40d85b23e48e320ce880a7df816640d8c327ec8aaa822801a214957e7f78fd216c8b3e2d18f9238c833a202815e0ae841a0d686b10aecb462cf865a179842e19ca42e0ae86a90d6c6d60d6480b40d957e2aaa08a10681667ec8b3e2bf833e284441b1038ca21008cc60d2841916ccc023d38a023848ed6283840e100834a0c1417300688667ec8bae40d81ca05c83673ea80190b1d56e90a956505cc01a2199fb22eb8aaa30c9fde7ba9036059960a57f8a622ef8fd255c87ca06581c26d5401b2199fb22eb8b4640d801a05c95ee52680e221583ca575957224f95a505cc01a2199fb22d1903605c952a03888560f2951252a83e653b41730068c327f7903649b982e7ba984a2989fb22d18aaa2ef967e06590464009f61006c01a2199fb22eb8aaa30c9fde7ba926e2ef948257895da3f4956a0658a620d9892624f9599006c8662aaa08a30c9fde7ba8166006926e2ef8fd259a94a259d96722b389d64d28a626d585b21f18911006d57e0f8801a2aa8c327f7a08a55f9fb22199eea2028a0a2d28b4240d815e05c833e0d282c61038ca2136ccc6106ced60c142c73b786fa0a5836e070934a277881e951905640f90ee24686b607580d6182843a092822f0348055006caaa30c9fde822957e0db9fb22198fd27ba880a28286fa2d28b422cf89be1009f5605789ae05c833e0d282c611b849e4d1849612681c24d289de0348c8e6759b166d19b066d09aba015805e25583fa13680a222d8cde236822e00642c7100836e2848e7a3a0841a129847a070934a0b189dd284ce1227f8a0f1c6869e3e28e7d202dfb22eb886640d8c327f7880a3f44a0b5ed97be19e94f1202c36e7ba81662028276070934a26d9b1a27784d65fb950219e97e5277d77a535867a5dc42130848425275deea070495b910895926dc7ca1f197ee5fe965a54097e619e95bd14dc536643991614e991114dc53614c853e65a4537667853665749a728b8002667852a6444947649992a3df9921158cbfa2fd89461589995266c13a1628b3e7ec497719b8d3109ac5d209a49730a1826e015496325c89762589a2525dc53614e9a2925cda7268c85326a3496314f9a65256c13203080550cdc3361ed494766e8c0d0c0cb3e0c0411b211811924ed7fa3e997f524aca26377492756b827656f49135948276596490307191da41691820ff8b2683548f3463978923bc66250148df254894a69f40bb39180b9231ca6a2959531230c0c285540cb89c8a7203248bf526933a4dc48b344d8c024ce48833b98d3a1ae487b3358a21201c686196832917bdd7e0d49c1d145c8065ae412b1458129179c51617941ab14585ed063c1aa06345bf14585bd124c51612442fb14582f907dc1f60634873341818d038c0e206340cf14580cd044c516044443710d818d) (ReplayFast.packedGroup 6 0x971a0927b39fde03e803a32c804e24c80fe3968e6a8198f9e8288b661b082c903fc40a100804e00e8eea2bf834a7fa823e2d9871e0b240fb03f8baa425a09297180fa1bfa5ae3b2884e1c640ff0598f568998eea8728e3a38c866e15f866a96b40fb1c78681024c09203f80fa52040ff03f80923eba5ca52540ff024949a07294820f28fa652540fb4a283a5029c00e5ae8846046816e0f1409302480e252080a630d946e51d801a7ba9fde522948e0d6948642480fe4628312418947e27080f9029c0920388aae520409351d809217294821c894960f08722241861a51f4093029810652081424258091050c106520946e51d814221f889205c947e11fa1a105cd49624183c1050c10652080061f1947e0c98f568db88324e787b1041c00e1f280061f2946e0039eea0068faa0d681c2522949a380a0923999b5d029d46e51d80a651f881a13587c604194820038fae77c9d7e657949630d84e9041d47e1f180df1c88551029c0a6037948103ec27651e40df24180935268fa602440a73d5946e00387ca0728f0a001a0668249ffa22f9b25024c722525407b2dc8ace30a962e0b8919a4554003126807a0d48496104807a156849e02284022fe8b520d28092029852e000846e04e939e08b820a3e840a701e834a12780fa03784962b6800a7d599aa66099ba62c98de25482d657e409303784962b6800a7d5998a62a80a6665895257e407b15680fa041835e1a1865601e81da05c8091041c00e07f40df03780fb2fe8979037c0de195800e2b6800a7d580de19684f62fe80fa2d4855a14b80024e781721e28fa103ec0de2b6800a7d5865619685d9037c4022ff8bfa2f9808a037807a126800e1ed87ae11b813a0a2822d01ec55a127808a12584022ff8bfa2b98b4e2d5835e1a187b61eb846e04e939e015849a03481fa044820a26f81426408ada0029f5604180fa01e41432f98bfe15840fb03e8222254814245292120e499c63c89985088d8a63c898b503ec2d203e410765f998a66599a662a8f220b440df156817200081060d78686076852e0d780dd076d99e3db99c1041c172000849e1258ada0029f56126830207699aa66098de65e85da66e98b219f89520b581061d995c1076c55a003852e0414173156808a100846e04e87fe126822d041c49e1258ada0029f562d48b5665f998a65d9996126846e2f098aa02986e264889521a995b101bc8b601b82b222e9139002cdb200280962b692521008ae62cf815e27b85b6015400b002841503ec0fa62d40df0d298f901ecf7e66b400b2d38b3e076800a21b8b4e2cf8db226489860d2821a94f80dd002c00e21b8bfe2fe8b4e2d48b562cf800a196867201e82222649eae1058262041849e00087b605c995a655847a36d809a21087661b895d60cc95bd098c2222cf8b4e264807a003849e6574223002865a01e82221269956003995e19c8d1e1008bfe2d38b522d58b3e12a8476261991e1b89e66392996e355855e18b80021d9859e5d342230038416126810605c407b002865a00385c60888106000826201e84150b9c15a01542631008c5e0fe856614784aa11d98da662999665d98c6648806e22d823204b85ea1f342230418b3e2d3898a26485c60038416397817107fcbfe2f98369002c1fe0028106000997200399a6147856611384022d38b3e23581fe00299ae041800265c800e669851e15999c233a98e201b89361008c5e63286de427914223689ca66d898211d887107fcb4e2cf81db127849a264400b041886e24d81da0dc98d665882e601b913a451914e7da902a3ff822200281ce215811e07f98a288998c1002d8d6000808a04498c2099826200282326558646656884212a8476659991e34e859a1144223003995e1598f7e65a41db041800200381da2379989076c00e24d88e263684f60b9913a7d181da215822263e41db00384022b68b4e2cf87d2220898a6638c5e07698c5220cada1f48106003886e220817217585ce026977d220c00200384022d38b3e159844e66786de22098c63178991238c10600088df1478415041c00e21b84022ff8ae62d38be62cfa53e0da81064ae48d7264898a220ce5235fa26121cd9ae6708cea6328bfe2f98946238856121bcaa6215cb4e2cf898a12a89851c4c00e440409b1cd809a1328dd23738dca1c486b1026c0e204a809a00382ea0d2a3628d983e91e6cf1e774409b34380e21e6809a8ed8ada3738dd218886b1026cdca32f80e20338099214c7c6540480b1e68c3e7d947e764098e614f98f91f5dab66a2852e695479725588de789472b0249c950f1de8e0f18705053c27a053422f2d58b4e2b9822d16cc5b228145af6c0872a14f85ad141c5061e5852e14f9ce91e5ddca1499d391dbda2214b9a3116bc5ae6c0476b40b80e100fc2be00f47631bd847e3e587d62d48bc513ac7fa41385b907cc0e205983e230d84ea07c88a1151dd4214b853e73d44e7139854507cc19e1e581f11c8c3e2059a2c51b9d4a67858f1a)) (q (ReplayFast.packedGroup 6 0x7801a3ea8105176c00e1849d4d164c00e2bf80fe3fc45473b59c8a8a44517185a3b506fc6163b540730038006012cc367f796d20079eea0138722006804a01c81be54a95ee59f984a60b819603a8ece12d985106fc7227ba801e5b48c367f7804a037804e00680723da81be5479516145917e4d29091145c01a3d0908a12d87d106fc7227ba801e5b48c367f7804a037804e00680723da81be55a95e2576a13245e8d7642284b657941bf1c89eea00796d230d9fde01280de013801a01c8e023da81be0039822070934a6d9816e49f9b5223384b661041bf037801e7ba96d21c88c367f7804e012801a01c8e023da8f723d881be59a80ea003872259a80de5b4804e01c8e02070934a6d98ece05b967649fa2f106fc00e00687220139eea00796d230d9fde01c89a2296829619e81961d2830e0c497e63d581c25dca02a6318f868509b263e386da06f407360c951a60f966e607867a577404b3ea804a30d9fde5b4801e7ba804e006800e03781c201c810614599da16480ea56985465814593003979261885471748e02151451700385166c98e7221d84ba6ce45171ef8f85041c072041404b30d9fde5b4801e7ba804e00681c23ea80720128107024953e55194aa554851653b404b0038e2201295a658295fe1748a620418e5a6d5404b012968a5e4986261a82962688a5a2869f5a94e404b2e380ea164987e5e7969e29b880e01245934d69f49151cf866c9451720380d9037c00e145855200780de0139eea0708545037c00e145855200780de7ba81c24d29b5d151c66e6d7454327b8113023811103bc59e886908e3fe8dc602880f603b8a62189453301d8db2049451700385160f78005146c00e8228005145c00e72a450f0039fca00144e70038515124c00e3d5876111fc00e73f851e183442b00396ba328847e0d1868a10a447f0038afe1de8f560c98cfe86283c21c4442b00396ba2bf8d1234391fe0d1874205343470fb87110bec00e1b49b250afcf4e11f806a1398726003847e01a871a3458d0e0af9fca0be9cfe0038006216832e0c042fb003800614785323db9cf50afc00e11f806a1c68d1633f84923438bee0cb883e0af803e5b49fde7baa1f226d82fa3c680726c99b1a1469af90afc00e11f806a1c68d161aa8cfe343832e001a2220ef85ce73f885a445842a392a3a63e78b1a0af834510ac00e4468e7e390842901ac00e01a801a001a4fe076c7ca164416700381da0598f2614b8c1112ac13225c42170038541084c00e085863212a82110f5cde68ed83620ba43070c182ea3a983d512cc00e12c8afe04e853618644b312c813a1ea87fa20a939e20986f60d8878a0c144b300385461768a4e838834a0ba850e007a0561a98a4e006883e8f284b239b939e7ba86bd176c00e0068c367f784b6841883e007850e815a3ca1a388fe17685062a686bd176c00e04e87de0c2808613d8f76176468f0068c36143883e007a056380868e2a6a1f21a98e5a1af813a20983091afc00e19f85ad1a9c00e30d8afe14d84511a3c00e30d850666c845119fd34a19bcfaa01c450314089960109521143c00e19b813a17f8536143858a1f7450f00385fe14d866e02183060ba800e04e80261438412229466f0038722151c0063db800e15146572fc8bfe0c985b9109c00e109462f003902d143c6be1e2863e32d850d186c30a0d58425149dace1499ac917ac5124638825177c9e224a45773788575172c9ee02387dd16dce6682244e71c980990cbc00e96784e65b6832e16d8f8603f45b7100844e1c6432f13985b60cb871a347a05516dc4e6100800e0cb45ab1f18631139e0169678dda39384e5166ce121c6456f38e80150cbe59e5b687da01380065b685b2216856e164832e1c645931f193bd15bc73e228834a08f868d159c40a01a4563408a4c9157d8b214e98a9156c53a14b9ba114fdbae1479bb5149c56e6b143cf10a983908ec3ce08e44ef0ca802d139c74636b8e3a3208751136dde677a895269844773ea86c5114c13a0c244131ea87fa188420f08385690f5c71618f43cb100840a2bf43470c1834618f432354983220ef951a30794f24aa8b161a287d2024829e0f583ca54543d74c784ed0f2d2aa1a280923ba951a28c8bb236a88b24388ebe3b2958254786ee4e28a561d5877e03589210c8c5520c892aa0e885de54043a31f18fd10b7c902270423b54a83d60b740bf02f823a7f040bf3d588467f080be0e8428b00382890f1c08a04443c30d59f6627f8c850e4cbea1db853e1499a590d7d832065966d0d6d81e29698210d4c7ca612433319b8f310c7c35620843031f189390b8cc0238f86510b4c7ca08b88510b2c40e136428b0068005098c00e164422f961822329da525082c00e13941ff68a835267b41db1b9816614b879a30441cb02683e227ca0e105cc2c602441670599e323c69e2d059cf263c79e75050c3e216a41076cb8f766c940ff0c78de23728afd03ec21e2ae404f3ba8baa0599eea5b48c36) (ReplayFast.packedGroup 6 0xc6836a02180be5f9977200b981e3f4815e1f184d61c187fd00bc002011831a08880a60da824e05484ea4fa8b1609b982600b80ca4c796e9029c002011822205484ea4fa8c3e3108256607822a0f684c60ff91da45d80a65f982f238896de5dc855206687c618c95150bcc00205484ea3e984f260b422b000815213a8bee3e9933a60b4223000822260b81523e984e9088c00205484ea01183ae57683b25459772307822a0f68222066a0b247b901636b874607985c617382f108ac00205493ea01183b20eb8e424cea59e1c08c0215a8a4a2d0a09d011c00205484ea4fa8fa6011982d054c04e0009eea0f6850a59a9fca5458196006835a5b495da60789a20a593ea30a822a80a8ef63bf8152587874a4598f665428016012415300096d2576982e006981e142966a0a59eea0f689a27f29516065835a30a822a80a8f025ed86fa3b68b5230d830e0c48c0e5f987da054855a1fd860a583422b0009eea0f6801a607850a59a96d25768f463d5822a1d2450b121801d0bcc4160bc444f1138d2513dcfae13ac00213a8cda60a44eb13a980213d9b725a144f700094320db804513ac00206798290b9c16e0b943e33ea968a3eb804e5a143db00098220f68faa61a43db0f6804e61943db0008fae60843d788288c6882923d0f3c622169894e1df412b04a8d0e202a37d031c0020f38a7203142eb000804507ce1ca1708a31072c78e18c419f1f0855105fc2d617f834a1c741431c7880208c865a1b640f31c985a6027817e03c84460d2871e20086ce19c83a5042c2967f540e34b4884615d87f1026c5fa17c4007213800300083da1ac40031c8800600080e220c862a7a64003026810a00080e21c9889618b410b04281420018832206410b05080e2042813a1ea82e9042c0e2000809a050850a1fe810a4d1819e2f98c3e0f5419f000809a0508006142888e0c980e213d819d050c3e202680021af81f2026800230c81ca05080e222384ea2cf8c6d072c0e25ac853613a409b072809a13dc00631084f50bae2820d280060c986de00096b204280e20ba93461fe8515142c13a0388536104886113dc0e220c87e9059c1661b94003000872220c8005124c7ce124853d000c4f610080e21ce874e04e8326310873614280025ac474f20684f51cec0e213d808a1f78819000cc963298cb6000874d13dc73a00143730dc853a13d410b2418005003c00e042455f003855d159c00e15943cb00383c903fc00e03f453700385351f9c00e1f9483b00389a51f5c00e1f543930038391165c00e16541a300381a120bc00e25845070038505067c00e067433700383351dec00e1de45fb00385f905ec00e05e45e700385e506ac00e06a427f003827d206c00e8f041f700381f51b9c00e1b9411b0038119111c00e1114803003a32d13dc00e13d47ff003882d062c00e06247f300396b91fbc00e79b47eb00387ed1f8c00e92747db0038c6116bc00e16b47cf003a0091efc00e7be47bb00399951edc00e75a47b30039b511ebc00e78347a70039a811e6c00e76a477f0039df51ddc00e758477300399891dbc00e793476b0039e051d9c00e6a447630039e611d4c00e74b473f0039d1d1c9c00e2bf471f0039bb11c2c00e65746ff003998d1bdc00e63e46e300398a90dac00e0da46df00387b11b6c00e77646d30039a891b1c00e77f46c30039e151a3c00e78246770039d4d188c00e77e461b0039d21181c00e68d45ff0039c5116cc00e68145a70039a65168c00e6d6459b0039af9156c00e1ed453f00387a5147c00e76e45030039dad10cc00e76444230039d450f4c00e69143b700399d90e9c00e777434f0039a7901ac00e20a902d001c5fe003a1b6001806a2cb8d16100809a27c89ea38280ba39f938a3e285a501ac00617f834e0e980e20268712222806a16643a7003834e17f80e2001809a27a89fa1de861a218889e0d289ae188823e3e280ba39f434f03887e2001c5fe001418300381820379baa1489bb10b6c00e76585227774183156853d001c00e1cd88ae227870a0f2818200188d23b2851d001c00e00183b60f480e220e8fa61f187725db95120d396662e182da0a0980d0d3cfa65ec42c3108a2421b3418317f800e46e800e94082c210080e21cd877622b83d210c851e06083a61f6850220086561b088261fa834e0bf43a700380068e786da1be83a5147e0563af938a3a343a71a3852e1479ded060d7e2557981a5aa81825e942c3003a50203882c21b18afe181889622184b216c86761689b6a1fc83a51b1c82a03842c394080e21b1882a1b482c11b6c7c65eb46c700380e294086c640b86d30038afe038888e0ed85a216c46c700380e21dd84b21b0c7ba200899619585151afc00e1da468f75e853a767466f3589ad1189c00e728461b00389f22bf41071c88105184cf4e4d9460f8df8e963a4a42d041cc367f796d2024801e0069eea0138106546951e528951619f94d6036881a207950209d94f1041c04e7ba8c367f796d2))) (q (q (ReplayFast.packedGroup 6 0x310800a04c83090b6c50e02181a204c80de18886fe18985220ee411314380860688132037802e04485220b686fe18983bb10485010b6c0de14381121488086068813207786e2099858a0f4411302181a20f3807204442d7037837606082d60b643b77b485510ddc5a614883d105fc17e0e943231e6894e14042cf1b8877225487b90b0c3de15442af21985510a2c71e1b682c20e94267037882e148a53e0f4425317581ce003825215487a60069eea2ad801e20f802e87c84460ed84560d786e62338196131425307485d6073800e0a2883e1549eea2ad96d2007802e12da1f203a87021ec88ce0eb41f316981f21b1419f09489521e641731548172006819e003851a23e419f023800d05cd6b615441632e9a0f902ac5527f29eea5b48c360079fde00b80aa012801a16d88f502ac1c202181fa00381623998e5a037819e02a80ea05c85a225487b102ac6d202a83b507ec5523989fca01241f3254877d06bc6761daa1f6420902293282661b6865a200419f1d9876e2548761058c6061dd89521ed400f263800e00b415763c86f614e9901020c15602086320468152154415718c811a20a8156058854e07e87120558632046816215381fa20a816a06784ca085419f06b815618c8486046897213b816215381fa20a831a1078c963298e32436875612f8655041c7c60b44093254802d015c05610b839d021c7220218106013819e3eb950d021c7223ba817a0c9940617080920b3808607c85e28b283ed024c3ba02442970c98c427a4836907cc1063eb87223ba804e067950e4b185528c381f250186d61f28fd219aa10615b844d041c1060ef804e0a5808613c85f20c882761a282ae14580920f98fd10a5c5f213d82962938376159804e1418a5601f84010ddcfa60dd42970a587210ddc10614142971a8853e1cc808613c827614583122c587d2013850602482960dd87f61d246a301386a1021c73a04180861a8c6a20c8473b0418fae1ce884605e803e1d240871c8a5ca021853e3eb94f91d3c746952474b0cb83bd0eee05e1c8408780083ba02183bd1cec19e5434737243802d1cadfda00b472304183bd1c3c79678a470313d80ea0ce420f5ad802d000c002083467f000867d184c002184460f000860d10ac00210a4347000834508ec00208e435f000835d08bc00208b435300083510c8c0020c84303000830106dc00206d42030008201045c00204543f300083f11bec00244542bb00082b90efc0020ef46e70008c991b7c0022a046bf0008b191acc0024374657000a22118bc00247a45f300092a9174c00250645bf000940d0fbc0020fb45bb000983115dc00259b456b000983d159c00254a453f00094f1145c0025404507000952513dc00254644f300094a113ac00261244c7000984112cc0025de449300095e1114c0025fb44430009671100c00254743ff00097bd0f8c00261143db00097f10ebc002579435b000984d0cec002577433700095ed0c3c00257a42ff00097f90bdc0025ea42f300097e90b4c00256f42cb00097f50abc0025354273000967d09bc00259e425f0009675095c002596423f000956908dc0025f2422b0009855087c0025f141db18e8335043cf864d4407301c810e00685520c9815101cc1da0438c0a01c8d1238286621c340730878236390800204381da3028c062ff8bf2180a2a607083420cf822a01c85ae1f2934908ac1c208a4237087810e04d89ee0768c0a3018bfe2fc86028a983420cf823624b862e08ac49612682f61ca8172496421f195810d076c1da27e83c9076c10e3028c062ff8bf20768e0a38c8dee16e81da3828e320438c0a3018dee2ff8bf21e7904e12441db0438c0a2ff8bf20768e12348833a1c941db000810e3028662076871a3e4938a08789ee27e8e821c98db27d5a48a09c421f0c9810d076cc0a2ff8bf20ce415300081d9043c16a054840204389fa27b821e1a78e81087c152348810e27e89ee1278e6e38e8402194415304389fa12c8d1a3a581522c097162ec8ed5054c00227e84b20438bfa27989ee27d801a11485060548b0a239815e0da85523d582d20978e42290838e24b415327e84b25c58db20438d1a3a5a09e3b5410f27e89e627b808e27d9ede0548b4e2b98ada088883a087840a04e84b20159716043a15d087c15208782232b6800a7d5421f27e853608787e5054c9e647d40cb3a58ea60bf40bf32884020b240a703f8e46247402b3288cc600a82ae08fa05e88a40173e184160058725021c84a0cb402f00b808614284f5021c0860f8802d021c02e13d9fca013808600b80a63ea9805029c1067ba83da013801a00b8b323ea9861021c02e13d801a021802e7ba804e7f2827616f83da04183e200b8faa618a56e110408700b84f6029804e02140a73ea802d021c632041801a021802e5a298627ba82760f693625e4a56e29685d2834a405021c84600b87e200f84f5020c16a020856618c4047203a17500bc00205484ea4798002029822201193ea) (ReplayFast.packedGroup 6 0x2e409b0878002195826e20781a60df8002195821e20782a23128ede1548f6e3de83263d586ee414905635d90ee1ad860a15686321fe86161d089420d68af22b388ca4548b221cd40830878836933830d01fc602390a18a18b8a9e39e8cfe0b8403b1c58039015c6fa3eb8faa622403b00e860208680560848e81015c03a086807e38e8e3201d86021549586026810200a8056020409b00e800e15484a216386021af800611f863101fc60212e8e7d01ac0020278229018c5523ea8fae1f0981900ec6ee12e84ae128848a1c5874201a83ee01f80aa0cf834a01d8086000809a2098e7e27c803a0c7812a1aa830500ec9f20cf83562099f660fb807605687920288a92049803a01840a32098a162b189ba4b3896a25f838a461409b01f858e0cf834a03580023908a160268f8a0f08ada2b8877a02f856d026ce3a3908002195807e163833e15483aa2d583c23d382be15b8fd2028885a02640a300085be031809d01fc3563d592d228d8846948406b000855201a83821958cf26bb8e4219f85265618f766ba406b01f80aa15580a2000865633c86be001806a149858270140ab03f8e71028c07e00085564c980a217e9bca6fe9c1e3ef865614984be3908a15028c08603580021be809229c809f1548f7a3e982367db8335024c07616f815a1538a161aba0f101fc1de01f858e1c4407f04695860d1406b6b39aee390867d016cfa609b40031d18001015c3263d5863218a842a191855900ac17a0548631000c056817855200a8dae00087ca3f440030278e3a819868247884663ba90e23cc8eca0ae800e80c8b4209885fa024802e1e1832e161805a136807e4878f8611b8e660008069016c08600b8ac601683d6096405b1c387bd00acdae3ba90e200a40573ba90e20158dae00a405736b809e38e868247884660cb86822d08eea0ba8b4a0278e3a478a0662fb8c0a028838e487834a0038f323b2831602490e20158042056815e0e78ac6033846e35040570278e3a8198bee1a08b4a0ba800e3028eea438a05e80c8f323b2831647880860cb8b42028838e487822e0d28b3e024802e15485120158026201832a1d38f8604192de03a805a27c8391028c39a0da80c212a409f3cc8eca0cc8e321d5409305ea1ca38e8eea38c857e19a8331023c7c60b240831878642076406f6ad894e79c405f255894a6a7852e693401f49983e1004d4060018f9d003c3b2020400b002801e004849e003846e125855202a8ab60d387ae02486c1012c13e177401f002801e395800a0078012396800d007c04a0078012003813a1548c362ad830a0b3802d012c1fa002401f017801e004800a037839214a85520128322058802d012c55201280672ad802d012ce6a067401f004800a07f873e1d4805e01280de39a861a193894e154859a00b80fa007404b004873e01781fe003820a2548065004c55201b8012012406f023806e0ed82ae23e406f00282260b09f0e154405f0028e663988171004df9e00285b6154400b002806e004805e0ed809d017c00a01b805e004406f143806e027c0860688552007c1320069eea007883e06e406f0028e5e021825207c806700b805f2ad8551002c50e03b81de002805e11e80a202c81f200b806e019811294f406f02881de002805e11e80b207c802e03b850e04483c5019c0a217b82fa04b85a6027850e02184460fe80b2077800a017847a0d2818203280a2169809e17b80b21df8066077800a017847a07c86c603c80f601b817e08c86461b640cb169877e01988b61b18fea3fb8e7644f81420ac40b302885a607780ee143808615089ee17284460be9f5e494857a0d2809e24d896e486865a0a240a3077800a017847a03b850e021825215089ee17282fa0748265002c1de14380860378b3e2b68ae21c2855e0028222175825200b8156342834a03a8bc20eb8dae1518371017c2da08582da077808a03b850e0d283560cf88220a6805e02889ee15e84cd028c6c619d80de0dd81de03b850e1df81f229f802e06285da0f18a8a245405f03783760a6867602885ee060805e07780ee0f280b21298d0a0b580ca1a6876a16781ad0a6c0de0dd818201781de03b850e02183ca14881d210882fa15083c61e6825226f84a634282d6032869a199851e1fb829a196908215884310b6c1de143813a162a53d077c72604e85361048425044caa215440ef143808606881320b683be0d580ee14d830a1c940ef14380860b683be0cf83560d2811224d80de0f2800a0ee837606081de01785ee0f384a611e83a60b5867602880ee0a286ce1da865a3fb9eb21a3913e1a4844a03284de1df43cf14380860b683be0d581a20f183ba037837607785ee0d28182044800a0cf89360f2800e23a84de0f39eb20f4847235280ca18743d31b18676133887a19c8646480868e1b69f6a7e39cba1359ef50f3c0de14380860b6808a06883c60ee837607786c633585ee044a1161da8ad210686750efc5b207785fd0eec112143808606883c6)) (q (ReplayFast.packedGroup 6 0x9805a00a8002195800e3f48632056816e01580860648a72001827623c81f603784061178462457871a063864a0b9865262e9ae21b2824a900804a0d84007007802600a863200086560018386025817a00e86361c6878a18e82e60378466005403b3d5832615684fe000805a0038fd2015817a23b803a1988e424e28ec21b78b6e00d8cfa13a40373e9800d009c02a001806a0098efa00d8f4e3bd808e3e4403700180263be802a01a80020e184160a49c8a0fa402700a806a00080061038072212a512020824218f803601080260ad863210d831a10581463618c3e09f8512049801614c8b9a15c408f10580a5020cf4e3bd8f92001802a01a807221280a600a841501cc40e10d871900ac01e000800e154802a13980cd00ac55201c801e0008656003802a05a805601880a2033807f01681a6003800209d8fa60b78235018c07e09d809d00ac55201c802a018407305e8151018c01e016800e021800219585ce06485520709ace3e983022f284ea09d80562408ad608d402b007805a00380860008656173819239086ae00b8b7e02b805626a8a8e057892d007cfae003c0020078062007855201c80023e1843600a82a616f831a0018416029800e1308d821a78f923bd86620fa801637a81bd003c552007807200084160b2802a3e182a60878656204822a3b78f6e001843a00386960fc80c22e4829e07590f2439845a4928f2a3569aaa134400f007800615480723e1802a00082a610580a620985be10d871a0c683960e3a3e223085e200380920bb814501cc7ca023402b007855200a82ca1f18f86007802a0b2807200085521f18006020809705b861210583ea02581b230f83860514097184828e490860e02a4083007802a0b2805a01c821e20580021548f6e1f1822a52e9056473903e43b808208e80c285e891a0758d5a035843a20d4083007802a0b28072087805a52e905235d800202080561548f6e1f1800607383ee09e84160e782aa943802e90f908a0d6408300a801e15483a20b24073007802a15482ca1f1807218c808501cc02a16f801e15482ca1f1800201c84361958f020168312001841616487a24c980ba01584c211886ea19483e20318b3501cc01e00a82ca15487c63e1402b0008062007c01e000802a11d806b05e806900ac01e09d800616f805a1398386038401f000865609d8f56001836e00a881e0a88072180809a16f822a0278ede00789c20208e2238e8bd200b816a36c811e3bc8b228faa532133809692ea1ce1388469026c1ca01cc5523dd836e00086560018086064807217e82621f284163e19c4e6c89dee0fb81c24c9814e2eda43d01cc00209d802a19580862b5905245a81920a885523de8f760db8f56001822a02681c2007836600b8db219b83ee048807201580c6268a02a27189cd026c00208a85be09d802a19580862b5905235d85523db836e39080e600480562d1809a0d682763908f56001832618589b28c488ee0fb81aa0e1409b409a44600b88ca0fd40830008656069836e09d80128fa802e2e280b205a805500ac86a087401f02683e1001c002001865609d802a02186ee0078fae3e9808208d8ad641581c640f91da1d080c29458b96015824e0a5401f0018002154801e02084763ea87ca5198205020c0061d6805a080806b139820500ecf56156872e13f88ed007c0060078faa00a808600e806a01cc27608780e60f8836600b8db22a9898e01c9326043406b0018f5609d801e3ea821e0a886ee00086562078ede00a80862b5905643b86b6182832615680561d0801e00182763ea821e3b782a21bb8002195881e00a80862b5905643b86ba10e903e473905245a85523db803a0308082042837a1fe802e44d83e1007c36e1548f760008006195802a021803a08a946617e87ca1d08f860fb961667e826a719a3123f4816e03a81c21e8a4ba02e848200b400702f80061548f6e000806a1d080c216f82ca1f18716087829e1058f8605b815a1c18fd2015831a08a8f7a3dd802a021803a1bb865607d88121c680f20e6835617a87261e880ba20d843a07590ea43c916a1169fd600b801e1ab80c6276401f26789a200740f33e1816e0c685be021838e178835a8ae802e36c86ae106883501ac0021548f7a3dd80063e980ca1d0800200a80861bb80c22e18fd20158a727c291de45a89da26789a213a8e4244d895e00b80ea01a405b000805903bcfa60bf405b0168271001c02a1c580061d083ed001c0061af8002195802a021803a68280ee71585ce0749ada24281f61c640ef00186be15484966f68f8600186be04585f5037c4be39081c219f8525030c0020c38fa60cd402b1c5855200a80c203785aa0b240df18c80c2154802a00080cf3e980cb1f182fd030c02a02fc002018409b3ea989100ac1ca000855200a8782027865602680a23e9823609c89c205a81a6240805502cc90e4db40a33e984e9026c002154802a1e0809e08a809a0f8409f1808e428628a9e0048e7a2d68966) (ReplayFast.packedGroup 5 0x1429eea009804e5829572581a1322cc8196462802a41895ba95b837d001c01e0009eea002800630d815a31b8b3e1058596004803e0068c0d004c006105800a05b800230d815a31b8b3e41b922e838805a5b480260188012005814639783420198725004c00610580027ba850a009a212002816e30d815a31b8b4a2d18b422cfa0e21c580221c98e4a0044023102805e010806639c864a12e848e034401713484c202d8055002cf86001c01e0008c3631b8b3e838805a5b4850a7ba802600c800a0018e660058022022830a00e401700780025b4906e48b8c3600b804a04d813a0da803a1a1801500cc01e00d4007007800230d805a41b8c6e2cf96d20098f6e1f1803e0da8286012803204c8056001812a1a186a501ac81e0df40671d68511018c75a10d405f1d6858d010c75a463401b3d5801900fc326006402b09d8019005c49a002849612785c605980164d88352079900245d909200a856900ec05a7baa21216b82c603a839200dc0760158032012402700e8001006c002013801a3ea8002009850a5994027006802600d97b21bc80027ba9812083818600e403700f976e000803600f9666006880e009801e6039eea083814a604403f3ea801900dc84a091803e000401b0bf801a000a5b2095803a0099eea083867a114401b0bd82fe3b780260a7805e000850a0069eea09582f2114867a00d804282283d9017c20e000403b010803a838405b0198729009c02600082d20138faa575405707384f9012c1ce4b740432b0808500ec3de0214037233807900bc93623e402b1f28009009d6d2000401f0068001005c49e126800a01787d601b894e14b9dc5003c19684c8186036918a217901607a40076878b8271b40031548002003865600d8fae00584ea007805a00180ca00e8fd201540070038fae007805a0018602021800200d801613a8a66195819a09d82362078ad68e088aa24086de00b80562b68c3e2c3875e3f4865e179401f001801e1398f85007c006003800200d8fae15480ca3e14017390800e3eb80360008006195860202185c61548f8603292d27a680e601687f6015819222640070078002195800e00a80260168fa61748042021819200182763f4823601582822b58b7e240802e1ab84e9001c006009801e000805a0038fa617480420fb808600a81f6005871a3e2869e0ae843d010c05a0008656003816a01880a2015807e00ec1a6240a16e03b401707d81b61c686b23888e423b180a1001c01e))))) (q (ReplayFast.packedGroup 3 0x14890e4008bda1524013009800230d805a00280ea0058a6e0039eea12c81920789002071806a892802a0ff400f00780260008c360168faa0028b8e03a80060d2850a7ba804e00396965a78c2a05d8fba83396a5003c01e000804e00980ea7ba800e61f8a62014890e0068bda8ec400f000804e00980ea7ba8a6e0038022415905a40f900e004402300980465e7401b03a917e462903e4058013042887607b400b001834a0008c3601696d21429eea009800a004401784ca02e68f4013007833a08f849230aa13245e916a90788ca2338bde0eb400b0078faa0008c3601696d2) (ReplayFast.packedGroup 2 0x1e001834a0008c36016850a7ba802600280ea2e3800e004844215d817630a825e8338fb9004c01e003800230d805a009800a03a850a7ba80120d785ba7d88a62)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  intro h16 h62 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u126 := (R u62 (m.sepC 61 (by decide)) 62)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31032 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 7 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,41] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1575,(zp true [28,35,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z173 84),(zb 27 4 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1089 u87 87),(zp true [7,28,31] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1781,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z384,(zb 51 0 (by decide)),Z384,Z384⟩,⟨(R u120 (R u84 Z1246 84) 120),(zp true [11,37,41] [] 0 0 (by decide)),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z1990,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨(R u62 Z2754 62),(zp false [23,29,53] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z615,(zp true [11,59] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [21,28,59] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2195,(zp false [6,17,53] [] 0 0 (by decide)),Z2195,Z2195⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z954,(zp true [37,41] [16] 1 0 (by decide)),Z954,Z954⟩,⟨(R u127 Z1611 127),(zp true [31,38,41] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 33 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1119 u6 6),(zp true [7,37,41] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1841,(zp false [20,39] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1334 90),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2046 u111 111),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u120 Z2821 120) 127),(zp false [29,33,39] [] 0 0 (by decide)),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [21,31] [16] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [21,41,47] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,27,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1021 84),(zp true [7,11,31] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,(zp true [37,41,47] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z302,(zb 38 3 (by decide)),Z302,Z302⟩,⟨Z1154,(zp true [11,21,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1882,(zp false [27,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 (R u84 Z2661 84) 120),(zp false [20,23,30] [] 0 0 (by decide)),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u90 Z501 90),(zb 63 2 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1352 90),(zp true [14,35,37] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2074 u56 56),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R (R u120 (zl 55 1 [53,51,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨Z750,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z750,Z750⟩,⟨Z1497,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1497,Z1497⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 23 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1037 84),(zp true [7,21,38] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zb 42 4 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1172,(zp true [11,28,35] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1944,(zp false [53,57] [40] 1 0 (by decide)),Z1944,Z1944⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1392,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1392,Z1392⟩,⟨(R u120 Z2095 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨Z809,(zp true [28,31] [32] 0 1 (by decide)),Z809,Z809⟩,⟨(R u62 Z1523 62),(zp true [26,31,41] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 7 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z883,(zp true [31,47] [32] 0 0 (by decide)),Z883,Z883⟩,⟨Z1583,(zp true [28,38,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2329,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z179 84),(zb 28 5 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1094 u87 87),(zp true [7,28,59] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk43.1.1.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z390 70),(zb 51 4 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1267,(zp true [11,41,59] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2017,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R u120 Z2772 120),(zp false [27,29,39] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u90 Z1440 90),(zp true [21,31,41] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,(zp false [6,20,23] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (zu 59 0 [58,63,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z959 u20 20),(zp true [38,41] [32] 0 1 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1625,(zp true [31,41,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2435,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 34 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1128,(zp true [7,38,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1853,(zp false [20,57] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z463,(zb 59 2 (by decide)),Z463,Z463⟩,⟨(R u90 Z1340 90),(zp true [14,26,31] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2050,(zp false [3,20,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2872 120),(zp false [29,39,51] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(zp true [21,35] [16] 1 0 (by decide)),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1458,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1458,Z1458⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1025 84),(zp true [7,11,41] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1665,(zp true [38,47,59] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z308,(zb 39 2 (by decide)),Z308,Z308⟩,⟨Z1158,(zp true [11,21,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1887,(zp false [29,51] [40] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2665 120),(zp false [20,24,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,(zp true [7,14] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u90 Z1356 90),(zp true [14,37,41] [] 0 0 (by decide)),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u120 Z2081 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z764,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),Z764,Z764⟩,⟨Z1505,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1505,Z1505⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z139,(zb 23 5 (by decide)),Z139,Z139⟩,⟨(R u84 Z1041 84),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1746,(zp false [9,20] [40] 1 0 (by decide)),Z1746,Z1746⟩,⟨Z2522,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z359,(zb 44 5 (by decide)),Z359,Z359⟩,⟨Z1209,(zp true [11,28,47] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R Z1965 u6 6),(zp false [3,6,23] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z567,(zp true [11,14] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1400,(zp true [21,26,28] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u78 Z815 78),(zp true [28,41] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u90 Z1546 90),(zp true [26,35,59] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 9 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z907 u20 20) u26 26),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1594 u63 63),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z187 84),(m.conC 5 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1099,(zp true [7,31,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z394 70),(zb 54 0 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1278 u26 26),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2022,(zp false [3,17,20] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2787,(zp false [27,29,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,37] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1444 84),(zp true [21,35,38] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z971 84),(zp true [41,59] [32] 0 1 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u64 Z1632 64),(zp true [35,37,59] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2479,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 35 3 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1137 70),(zp true [11,14,21] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,(zp false [23,33] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2649 u56 56),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(m.conC 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1344 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2056,(zp false [3,23,27] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2879 120),(zp false [29,51,54] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [21,47] [16] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1468,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (R u62 (zu 61 0 [60,63,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1029 84),(zp true [7,14,31] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1674 u128 128),(zp false [3,23] [40] 1 0 (by decide)),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z318,(zb 41 2 (by decide)),Z318,Z318⟩,⟨Z1162,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨bk45.1.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u84 Z2669 84),(zp false [20,27,57] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(zp true [14,41,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2086,(zp false [3,33,57] [] 0 0 (by decide)),Z2086,Z2086⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z774 u111 111),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1510,Z1510⟩,⟨bk107.2.1.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨Z150,(zb 24 3 (by decide)),Z150,Z150⟩,⟨Z1057,(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨Z1756,(zp false [9,57] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 47 2 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),(zp true [11,31,38] [] 0 0 (by decide)),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u70 Z1973 70),(zp false [3,6,39] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,27,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z589,(zp true [11,28] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1410,(zp true [21,26,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R u78 Z819 78),(zp true [28,59] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [26,47,59] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2312 45),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u90 (R u84 Z924 84) 90),(zp true [35,47] [16] 1 0 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u127 Z1602 127),(zp true [31,37,38] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 31 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1106,(zp true [7,35,38] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1833,(zp false [20,24] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.2.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 9 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1284 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2032,(zp false [3,17,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [27,53,57] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1449,(zp true [21,37,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.1.2.2.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1017 84),(zp true [7,11,21] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1640 64),(zp true [35,47,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 37 4 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1150,(zp true [11,14,59] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1875,(zp false [23,57] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [18,29,54] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 7 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1348 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2064,(zp false [3,23,53] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [33,51,53] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [21,59] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1488,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1488,Z1488⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u62 (zu 61 0 [63,53,45] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 21 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1033 84),(zp true [7,21,26] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1678,(zp false [3,53] [40] 1 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z335,(zb 42 0 (by decide)),Z335,Z335⟩,⟨Z1166,(zp true [11,26,35] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk109.1.1.2.2.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R u84 Z2673 84) 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1366,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1366,Z1366⟩,⟨(R u120 Z2091 120),(zp false [3,39,57] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨(R u78 Z805 78),(zp true [26,38] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1516,(zp true [26,28,59] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 26 4 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1065,(zp true [7,26,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1774,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z380 70),(zb 48 0 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u120 (R u84 Z1240 84) 120),(zp true [11,35,37] [] 0 0 (by decide)),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u70 Z1985 70),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2734,(zp false [23,29,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z608,(zp true [11,35] [32] 0 1 (by decide)),Z608,Z608⟩,⟨Z1419,(zp true [21,28,37] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2176,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),(zp true [28,31,41] [] 0 0 (by decide)),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 7 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1577,(zp true [28,35,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z174,(zb 28 0 (by decide)),Z174,Z174⟩,⟨(R Z1090 u87 87),(zp true [7,28,37] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1782,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z386,(zb 51 1 (by decide)),Z386,Z386⟩,⟨(R u120 Z1247 120),(zp true [11,37,59] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1996,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z616,(zp true [14,21] [16] 1 0 (by decide)),Z616,Z616⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [21,31,35] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2200,(zp false [6,18,27] [] 0 0 (by decide)),Z2200,Z2200⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z956,(zp true [37,41] [32] 0 1 (by decide)),Z956,Z956⟩,⟨(R u127 Z1614 127),(zp true [31,38,47] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u70 Z1124 70),(zp true [7,37,59] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,(zp false [20,51] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1335 90),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2867 120),(zp false [29,33,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [21,31] [16] 1 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp true [21,41,59] [] 0 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk107.2.1.1.1.1,(zp false [6,27,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 18 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1022 84),(zp true [7,11,35] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1656,(zp true [37,41,59] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z304,(zb 38 4 (by decide)),Z304,Z304⟩,⟨Z1155,(zp true [11,21,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1884,(zp false [27,54] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2662,(zp false [20,23,39] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [59] [16,32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),(zp true [14,35,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2075 u56 56),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z753,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z753,Z753⟩,⟨Z1498,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1498,Z1498⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 23 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1038 84),(zp true [7,21,41] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z351 u87 87),(zb 42 5 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1201,(zp true [11,28,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1949,(zp false [54,57] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1393,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1393,Z1393⟩,⟨Z2097,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2097,Z2097⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z811,(zp true [28,35] [32] 0 1 (by decide)),Z811,Z811⟩,⟨(R u62 Z1528 62),(zp true [26,31,47] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 7 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R (R Z904 u20 20) u26 26),(zp true [31,47] [32] 0 1 (by decide)),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1584,(zp true [28,41,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 29 2 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(zp true [7,31,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk43.1.2.1.1.1,(zp false [17,53] [40] 1 0 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 Z391 70),(zb 51 5 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1270,(zp true [11,47,59] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨Z2018,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨(R u120 Z2773 120),(zp false [27,29,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [21,31,47] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2204,(zp false [6,20,27] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 59 0 [58,51,27] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z960 u20 20),(zp true [38,47] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1626,(zp true [31,47,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u64 Z2452 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 35 0 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1131 70),(zp true [7,41,47] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,(zp false [23,24] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2626,(zp false [18,27,29] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z474,(m.conC 8 (by decide)),Z474,Z474⟩,⟨(R u90 Z1341 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2051,(zp false [3,20,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2873 120),(zp false [29,39,53] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [21,35] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u84 Z1459 84),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk107.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1026 84),(zp true [7,11,47] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1668,(zp true [41,47,59] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z309,(zb 39 4 (by decide)),Z309,Z309⟩,⟨Z1159,(zp true [11,21,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1888,(zp false [29,51] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2666 120),(zp false [20,27,29] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,21] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1357 90),(zp true [14,37,59] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2082,(zp false [3,30,39] [] 0 0 (by decide)),Z2082,Z2082⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z767,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),Z767,Z767⟩,⟨Z1506,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z141,(zb 24 0 (by decide)),Z141,Z141⟩,⟨Z1044,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1044,Z1044⟩,⟨Z1748,(zp false [9,23] [40] 1 0 (by decide)),Z1748,Z1748⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z360,(m.conC 4 (by decide)),Z360,Z360⟩,⟨Z1215,(zp true [11,28,59] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R Z1966 u6 6),(zp false [3,6,27] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z579,(zp true [11,21] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1403,(zp true [21,26,31] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R u78 Z816 78),(zp true [28,47] [16] 1 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1547,(zp true [26,37,59] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u90 (R u84 Z920 84) 90),(zp true [35,38] [16] 1 0 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1598 u63 63),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩⟩,⟨⟨Z189,(zb 31 0 (by decide)),Z189,Z189⟩,⟨Z1100,(zp true [7,31,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2574,(zp false [17,29,51] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u70 Z395 70),(zb 54 2 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1279 u26 26),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2025,(zp false [3,17,23] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R (R Z2808 u56 56) u63 63),(zp false [27,33,39] [] 0 0 (by decide)),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,38] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1446,(zp true [21,35,41] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,23,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z972 84),(zp true [47,59] [16] 1 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1634 64),(zp true [35,38,47] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 37 0 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1140 70),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,(zp false [23,51] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2650 u20 20) u56 56),(zp false [18,29,39] [] 0 0 (by decide)),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1345 90),(zp true [14,28,59] [] 0 0 (by decide)),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2058,(zp false [3,23,29] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 Z2882 120),(zp false [29,51,57] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1471,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,29,57] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 (R u62 (zu 61 0 [60,63,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 21 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u84 Z1030 84),(zp true [7,14,41] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1675 u128 128),(zp false [3,27] [40] 1 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z320,(zb 41 3 (by decide)),Z320,Z320⟩,⟨Z1163,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1163,Z1163⟩,⟨bk45.1.2.1.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u84 Z2670 84),(zp false [20,29,30] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1362,(zp true [14,41,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u120 Z2087 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z775 u111 111),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1513,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1513,Z1513⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z152,(zb 26 0 (by decide)),Z152,Z152⟩,⟨Z1058,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1058,Z1058⟩,⟨Z1768,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk49.1.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zb 47 3 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u70 Z1976 70),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,27,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,(zp true [21,26,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.1.2.2.1⟩,⟨⟨Z820,(zp true [31,35] [16] 0 0 (by decide)),Z820,Z820⟩,⟨(R u90 Z1556 90),(zp true [28,31,35] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u90 Z927 90),(zp true [35,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1604,(zp true [31,37,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 11 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1108,(zp true [7,35,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1837,(zp false [20,27] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z429,(zb 57 0 (by decide)),Z429,Z429⟩,⟨(R u90 Z1286 90),(zp true [14,21,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,(zp false [3,18,29] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2816 120),(zp false [29,30,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp true [21,38,41] [] 0 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,24,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 17 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1018 84),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1643 64),(zp true [37,38,41] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 38 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1151,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1151,Z1151⟩,⟨Z1876,(zp false [24,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R (R Z2654 u20 20) u56 56),(zp false [18,29,57] [] 0 0 (by decide)),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z496 78),(zb 61 3 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1349 90),(zp true [14,31,41] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2067,(zp false [3,24,39] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2889 120),(zp false [51,53,57] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [21,59] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z1490,Z1490⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 22 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z1034 84),(zp true [7,21,28] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,57] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z347 u87 87),(zb 42 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1167,(zp true [11,26,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u84 Z2674 84),(zp false [20,29,53] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,37] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1383,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨(R u120 Z2092 120),(zp false [3,51,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u78 Z806 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1517,(zp true [26,31,35] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (R (R (zl 63 0 [62,59,55,47,31] (by decide)) u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 27 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1067,(zp true [7,26,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1778,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 Z381 70),(zb 48 3 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1241,(zp true [11,35,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u70 Z1987 70),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u62 Z2742 62),(zp false [23,29,33] [] 0 0 (by decide)),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z612,(zp true [11,37] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1420,(zp true [21,28,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2177,(zp false [6,17,20] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1572,(zp true [28,31,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 7 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,47] [16] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1578,(zp true [28,37,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 28 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1091 u87 87),(zp true [7,28,41] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,(zp false [17,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z387,(zb 51 2 (by decide)),Z387,Z387⟩,⟨Z1254,(zp true [11,38,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2002,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2002,Z2002⟩,⟨(R u120 Z2763 120),(zp false [23,29,57] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z617,(zp true [14,21] [32] 0 1 (by decide)),Z617,Z617⟩,⟨(R (R Z1437 u20 20) u26 26),(zp true [21,31,37] [] 0 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2201,(zp false [6,18,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z957 u20 20),(zp true [37,47] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 Z1617 127),(zp true [31,38,59] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1126,(zp true [7,38,41] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1849,(zp false [20,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,23,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z455,(zb 59 0 (by decide)),Z455,Z455⟩,⟨(R u90 Z1337 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2048 u111 111),(zp false [3,20,30] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 Z2869 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [21,31] [32] 0 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u90 Z1455 90),(zp true [21,47,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 18 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1023 84),(zp true [7,11,37] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1657,(zp true [37,47,59] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z305,(zb 38 5 (by decide)),Z305,Z305⟩,⟨Z1156,(zp true [11,21,38] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1885,(zp false [29,33] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u84 Z2663 84),(zp false [20,23,51] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,11] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1354 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2076,(zp false [3,29,51] [] 0 0 (by decide)),Z2076,Z2076⟩,bk49.2.2.2.1.2.1⟩,⟨⟨Z756,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z756,Z756⟩,⟨Z1503,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1503,Z1503⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 23 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u84 Z1039 84),(zp true [7,21,47] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1731,(zp false [6,57] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z352 u87 87),(zb 44 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1203,(zp true [11,28,38] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1955,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨bk113.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z559,(zp true [7,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1397,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨Z2102,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2102,Z2102⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z813,(zp true [28,37] [32] 0 1 (by decide)),Z813,Z813⟩,⟨(R u62 Z1534 62),(zp true [26,31,59] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 8 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z905 u20 20) u26 26),(zp true [31,59] [16] 1 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1586,(zp true [28,47,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 29 3 (by decide)),Z185,Z185⟩,⟨Z1096,(zp true [7,31,37] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1807,(zp false [18,20] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.1.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u70 Z392 70),(zb 53 1 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1275 u26 26),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2020,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,⟨(R u120 Z2776 120),(zp false [27,29,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,31] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1442 90),(zp true [21,31,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2206,(zp false [6,20,29] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨Z35,(zb 14 3 (by decide)),Z35,Z35⟩,⟨Z962,(zp true [38,59] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u64 Z1629 64),(zp true [35,37,41] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 35 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1133 70),(zp true [7,41,59] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1858,(zp false [23,27] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2628,(zp false [18,27,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 59 4 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2053,(zp false [3,20,53] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u120 Z2876 120),(zp false [29,39,54] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u78 Z713 78),(zp true [21,38] [32] 0 1 (by decide)),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1466,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z88,(zb 20 1 (by decide)),Z88,Z88⟩,⟨(R u84 Z1027 84),(zp true [7,11,59] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1672,(zp false [20] [40,46] 1 0 (by decide)),Z1672,Z1672⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z310,(zb 41 0 (by decide)),Z310,Z310⟩,⟨Z1160,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨Z1889,(zp false [29,53] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 (R u84 Z2667 84) 120),(zp false [20,27,51] [] 0 0 (by decide)),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,21] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u90 Z1358 90),(zp true [14,38,47] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2083 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z772 u111 111),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1507,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z146,(zb 24 1 (by decide)),Z146,Z146⟩,⟨Z1045,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z1045,Z1045⟩,⟨Z1754,(zp false [9,29] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z363,(zb 47 0 (by decide)),Z363,Z363⟩,⟨(R Z1222 u20 20),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1967 u6 6),(zp false [3,6,29] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,21] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,(zp true [21,26,35] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u78 Z817 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u78 Z1548 78),(zp true [26,38,47] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z922 84),(zp true [35,38] [32] 0 1 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1599,(zp true [31,35,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨Z194,(zb 31 1 (by decide)),Z194,Z194⟩,⟨Z1102,(zp true [7,31,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(zp false [17,29,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z404,(m.conC 3 (by decide)),Z404,Z404⟩,⟨(R u90 Z1281 90),(zp true [14,21,38] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,(zp false [3,17,29] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [27,39,51] [] 0 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u84 Z1447 84),(zp true [21,35,47] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,23,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z988 u87 87),(zp true [47,59] [32] 0 1 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(zp true [35,38,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R Z2483 u111 111),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 37 1 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1143,(zp true [11,14,31] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1870,(zp false [23,53] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z486 78),(zb 61 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1346 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2060,(zp false [3,23,30] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2885 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u78 Z720 78),(zp true [21,47] [32] 0 0 (by decide)),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1477,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨Z2242,(zp false [6,30,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 21 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1031 84),(zp true [7,14,59] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1676 u128 128),(zp false [3,29] [40] 1 0 (by decide)),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z328,(zb 41 4 (by decide)),Z328,Z328⟩,⟨Z1164,(zp true [11,26,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2671 120),(zp false [20,29,33] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1364,(zp true [14,47,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨(R u120 Z2089 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [26,28] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1514,(zp true [26,28,31] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z159,(zb 26 1 (by decide)),Z159,Z159⟩,⟨Z1063,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1063,Z1063⟩,⟨Z1769,(R (zp false [15,20] [40] 0 0 (by decide)) u16 16),Z1769,Z1769⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 10 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),(zp true [11,31,47] [] 0 0 (by decide)),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u70 Z1979 70),(zp false [3,9,39] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z603,(zp true [11,31] [16] 1 0 (by decide)),Z603,Z603⟩,⟨Z1412,(zp true [21,28,31] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2155,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z821,(zp true [31,35] [16] 1 0 (by decide)),Z821,Z821⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp true [28,31,37] [] 0 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z936,(zp true [35,59] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u127 Z1605 127),(zp true [31,37,47] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 33 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1110,(zp true [7,35,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1838,(zp false [20,29] [40] 1 0 (by decide)),Z1838,Z1838⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1287 90),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u120 Z2818 120) 127),(zp false [29,30,53] [] 0 0 (by decide)),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 Z1451 90),(zp true [21,38,47] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2225 43),(zp false [6,27,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(zp true [7,11,26] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1646 u16 16),(zp true [37,38,47] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u70 Z296 70),(zb 38 1 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1152,(zp true [11,21,26] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1879,(zp false [24,53] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2659 120),(zp false [20,23,27] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 61 4 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1350 90),(zp true [14,31,47] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2070 u56 56),(zp false [3,27,29] [] 0 0 (by decide)),(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R (R u120 (zl 55 1 [54,53,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨(R Z748 u16 16),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1493,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1493,Z1493⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (R u62 (zu 61 0 [63,45,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 22 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z1035 84),(zp true [7,21,31] [] 0 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z348,(zb 42 2 (by decide)),Z348,Z348⟩,⟨Z1168,(zp true [11,26,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1939,(zp false [51,53] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2681,(zp false [20,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,38] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1385,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨Z2093,(zp false [6,9,27] [] 0 0 (by decide)),Z2093,Z2093⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u78 Z807 78),(zp true [26,59] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1518,(zp true [26,31,37] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.2.2.1.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 27 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1068,(zp true [7,26,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1779,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z382 70),(zb 48 4 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u120 Z1242 120),(zp true [11,35,41] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u70 Z1988 70),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u62 Z2743 62),(zp false [23,29,39] [] 0 0 (by decide)),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z613,(zp true [11,38] [32] 0 1 (by decide)),Z613,Z613⟩,⟨Z1423,(zp true [21,28,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2178,(zp false [6,17,29] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1573,(zp true [28,31,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 7 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,47] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1580,(zp true [28,37,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u84 Z177 84),(zb 28 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1093,(zp true [7,28,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z388,(zb 51 3 (by decide)),Z388,Z388⟩,⟨Z1266,(zp true [11,41,47] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2006,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R u120 Z2764 120),(zp false [27,29,33] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z618,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z618,Z618⟩,⟨(R (R Z1439 u20 20) u26 26),(zp true [21,31,38] [] 0 0 (by decide)),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2202,(zp false [6,18,30] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 14 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z958 u20 20),(zp true [37,59] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1619 u87 87),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u70 Z1127 70),(zp true [7,38,47] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,(zp false [20,54] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z459,(zb 59 1 (by decide)),Z459,Z459⟩,⟨(R u90 Z1338 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2049,(zp false [3,20,33] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2870 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [21,31] [32] 0 1 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u84 Z1457 84),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 18 4 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1024 84),(zp true [7,11,38] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1659,(zp true [38,41,59] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z307,(zb 39 1 (by decide)),Z307,Z307⟩,⟨Z1157,(zp true [11,21,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1886,(zp false [29,39] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u84 Z2664 84),(zp false [20,23,53] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,11] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1355 90),(zp true [14,37,38] [] 0 0 (by decide)),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u120 Z2078 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z758,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z758,Z758⟩,⟨Z1504,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1504,Z1504⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u84 Z1040 84),(zp true [7,21,59] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1742,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,(zb 44 1 (by decide)),Z353,Z353⟩,⟨Z1204,(zp true [11,28,41] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1964,(zp false [3,6,20] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z565,(zp true [7,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1398,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R u78 Z814 78),(zp true [28,38] [32] 0 1 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 9 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z906 u20 20),(zp true [31,59] [32] 0 1 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1589,(zp true [31,35,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩⟩,⟨⟨(R u84 Z186 84),(zb 30 0 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1097,(zp true [7,31,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,23] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z393 70),(zb 53 2 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1276 u26 26),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2021,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2021,Z2021⟩,⟨(R Z2785 u126 126),(zp false [27,29,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,35] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1443 90),(zp true [21,35,37] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.1.2.2.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z970 84),(zp true [41,47] [32] 0 1 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1630,(zp true [35,37,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2476,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 35 2 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1135 70),(zp true [7,47,59] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1859,(zp false [23,29] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2636,(zp false [18,29,30] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨(R Z483 u26 26),(zb 59 5 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1343 90),(zp true [14,28,37] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2054,(zp false [3,20,57] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2878 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [21,41] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1467,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1028 84),(zp true [7,14,21] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1673 u128 128),(zp false [3,20] [40] 1 0 (by decide)),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z315,(zb 41 1 (by decide)),Z315,Z315⟩,⟨Z1161,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1161,Z1161⟩,⟨Z1890,(zp false [29,53] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2668,(zp false [20,27,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1359 90),(zp true [14,38,59] [] 0 0 (by decide)),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u120 Z2085 120),(zp false [3,33,53] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R Z773 u111 111),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1509,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1509,Z1509⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z148,(zb 24 2 (by decide)),Z148,Z148⟩,⟨Z1051,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z1051,Z1051⟩,⟨Z1755,(zp false [9,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z372,(zb 47 1 (by decide)),Z372,Z372⟩,⟨(R (R Z1223 u20 20) u56 56),(zp true [11,31,37] [] 0 0 (by decide)),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1969 u6 6),(zp false [3,6,30] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,27,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(zp true [21,26,41] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u78 Z818 78),(zp true [28,59] [16] 1 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u90 Z1550 90),(zp true [26,38,59] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u90 (R u84 Z923 84) 90),(zp true [35,41] [32] 0 1 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1601,(zp true [31,35,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 31 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1104,(zp true [7,35,37] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 54 5 (by decide)),Z406,Z406⟩,⟨(R u90 Z1283 90),(zp true [14,21,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2029,(zp false [3,17,39] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2810 u56 56),(zp false [27,51,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u84 Z1448 84),(zp true [21,35,59] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1016 84),(zp true [7,11,14] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1638 64),(zp true [35,41,59] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 37 3 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1149,(zp true [11,14,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1874,(zp false [23,54] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨(R Z2652 u20 20),(zp false [18,29,53] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 61 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1347 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2062,(zp false [3,23,39] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [29,53,57] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z724,(zp true [21,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1487,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1487,Z1487⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 21 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1032 84),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1677 u128 128),(zp false [3,39] [40] 1 0 (by decide)),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 41 5 (by decide)),Z331,Z331⟩,⟨Z1165,(zp true [11,26,31] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 (R u84 Z2672 84) 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨Z2090,(zp false [3,39,54] [] 0 0 (by decide)),Z2090,Z2090⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u78 Z804 78),(zp true [26,31] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1515,(zp true [26,28,47] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 26 2 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1064,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1064,Z1064⟩,⟨Z1772,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zb 47 5 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u84 Z1238 84),(zp true [11,31,59] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u70 Z1982 70),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,(zp false [23,27,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z606,(zp true [11,31] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1413,(zp true [21,28,35] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2175,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z828,(zp true [31,35] [32] 0 0 (by decide)),Z828,Z828⟩,⟨(R u78 Z1559 78),(zp true [28,31,38] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z953,(zp true [37,38] [32] 0 1 (by decide)),Z953,Z953⟩,⟨(R u127 Z1608 127),(zp true [31,37,59] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 33 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1113,(zp true [7,35,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1840,(zp false [20,33] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1306,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨(R Z2044 u111 111),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2819 120),(zp false [29,30,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [21,28] [32] 0 1 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1452 90),(zp true [21,38,59] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1020 84),(zp true [7,11,28] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1653,(zp true [37,38,59] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z300,(zb 38 2 (by decide)),Z300,Z300⟩,⟨Z1153,(zp true [11,21,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1881,(zp false [27,29] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R u120 Z2660 120),(zp false [20,23,29] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 6 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1351 90),(zp true [14,31,59] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2072 u56 56),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (R u120 (zl 55 1 [54,51,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨(R Z749 u16 16),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1494,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1494,Z1494⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 22 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u84 Z1036 84),(zp true [7,21,35] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 42 3 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1169,(zp true [11,28,31] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z1943,(zp false [51,57] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,41] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1387,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1387,Z1387⟩,⟨(R u120 Z2094 120),(zp false [6,9,29] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨Z808,(zp true [28,31] [16] 1 0 (by decide)),Z808,Z808⟩,⟨Z1519,(zp true [26,31,38] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨Z2294,(zp false [9,29,54] [] 0 0 (by decide)),Z2294,Z2294⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 27 3 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1077,(zp true [7,26,59] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1780,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨bk113.1.2.2.1.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u70 Z383 70),(zb 48 5 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u120 (R u84 Z1245 84) 120),(zp true [11,35,59] [] 0 0 (by decide)),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u70 Z1989 70),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u62 Z2752 62),(zp false [23,29,51] [] 0 0 (by decide)),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z614,(zp true [11,47] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1432,(zp true [21,28,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2179,(zp false [6,17,30] [] 0 0 (by decide)),Z2179,Z2179⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1574,(zp true [28,35,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 3 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
