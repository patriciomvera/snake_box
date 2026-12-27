import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s26144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 900812289282998300) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638307647519) (lf 6051171644292049518604) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047028777) (lf 8781713126461723738162) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454313395251101828) (lf 116561319460892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 9371765731446508404766) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 8781587004781436207116) (lf 1646665) (lf 1646665)) (lf 16577880243)) (node (node (lf 3288473613) (lf 13825761358) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 9371873825534146887724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 7231916391796985692180) (lf 1728707) (lf 1728707)) (lf 2089087)) (node (node (lf 84122707067016) (lf 810731499300290584) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 139650460008506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867216195738) (lf 9445804912619148918820) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 8707529812508821061644) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040943787) (lf 1062977062656868408) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 139648580960286) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 6567779558648170446862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2023543)) (node (node (lf 3422724115) (lf 6346364587667236257808) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 9150449847353957941294) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680007) (lf 8781505944386189901844) (lf 680007) (lf 680007)) (lf 1148555360443678910)) (node (node (lf 15944730714125) (lf 92369177608216) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953443865) (lf 9372062995410194464846) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 8781505954281794551846) (lf 843877) (lf 843877)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 13825064988) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592313) (lf 7674593209172499939340) (lf 4362592313) (lf 4362592313)) (node (lf 7449731119) (lf 8707800059272789360708) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789811215) (lf 11677491246) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 7822239234749645635624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 801718802756026382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2039929)) (node (node (lf 117108257235077) (lf 6641584550441164013584) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412517) (lf 102266661453876) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 8560036937906308562980) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 2080579601) (lf 9371756720948718764056) (lf 2080579601) (lf 2080579601)) (node (lf 12819325099) (lf 6272559592575707807752) (lf 12819325099) (lf 12819325099)) (node (lf 1990851) (lf 8781451916583824146480) (lf 1990851) (lf 1990851)) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 6715398556030482104350) (lf 32438747504683) (lf 32438747504683)) (node (lf 6778593349) (lf 8781442889593360089100) (lf 6778593349) (lf 6778593349)) (lf 8657952817)) (node (node (lf 113810124955787) (lf 954870335869190202) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 9371900844932887904296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663631) (lf 9002749779680795328532) (lf 663631) (lf 663631)) (lf 1153058410315284712)) (node (node (lf 10268893319) (lf 6863008529720864587792) (lf 10268893319) (lf 10268893319)) (node (lf 1098977826827436180) (lf 105565330604086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 801730897383931940) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 29140078370853) (lf 113259898847256) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244535) (lf 7010555456314998652936) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 8707908134668730171440) (lf 15369543845) (lf 15369543845)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 819749693805658140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 96111964126363120197550110) (lf 639588116658765836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1117020816129425608) (lf 1062953972912341048) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 9371783745845017919518) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 9445795892225754628108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528306045013)) (node (node (lf 114908697059469) (lf 1144030866671910996) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524493969) (lf 139649520484396) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135043605) (lf 9002803822876323872788) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186097745982)) (node (node (lf 118757524684936) (lf 6641539518842936737816) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279136309) (lf 116561118134336) (lf 66524279136309) (lf 66524279136309)) (node (lf 761885) (lf 8560081975002093977638) (lf 761885) (lf 761885)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 837769590141796380) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866527) (lf 6272631652368769122316) (lf 140200551866527) (lf 140200551866527)) (node (lf 893035) (lf 1153055653616320568) (lf 893035) (lf 893035))) (node (node (lf 3020136461) (lf 837765199141748782) (lf 3020136461) (lf 3020136461)) (node (lf 26941189349415) (lf 6862972514117985091624) (lf 26941189349415) (lf 26941189349415)) (node (lf 647243) (lf 8707601871202370748430) (lf 647243) (lf 647243)) (lf 8523800679)) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 7822347324439237607470) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 9445615752638705991700) (lf 974871) (lf 974871)) (lf 8658083905)) (node (node (lf 2080563215) (lf 9150359763266782461976) (lf 2080563215) (lf 2080563215)) (node (lf 94298575369917379513745432) (lf 139654620758136) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1892581) (lf 792726996664057898) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 1144050653250650140) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575601) (lf 9445480640251838119948) (lf 12953575601) (lf 12953575601)) (node (lf 140203773452463) (lf 8781713136357328388164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863667727) (lf 878301994975412276) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 7822257249148155150376) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644899552838074382) (lf 8781505941087655018510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 66528306077753)) (node (node (lf 954846693886673028) (lf 6420241635954756255760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 6494019616045590200356) (lf 5973286937) (lf 5973286937)) (lf 3244301)) (node (node (lf 4362313753) (lf 7822239225953552613400) (lf 4362313753) (lf 4362313753)) (node (lf 12550758555) (lf 6125057697579801018376) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 936845484885475376) (lf 7852630117) (lf 7852630117)) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 878301993096364056) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218878664843) (lf 9150368773764572102686) (lf 96218878664843) (lf 96218878664843)) (node (lf 125908377182341) (lf 9445534683447366664204) (lf 125908377182341) (lf 125908377182341)) (lf 7315726385)) (node (node (lf 6420178585566483398790) (lf 1116998271643877440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719405) (lf 7600842279266732589100) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 7010510426915794632724) (lf 5436416017) (lf 5436416017)) (lf 1153058410180968664)) (node (node (lf 10671546503) (lf 9371783738148436525072) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 113261912113206) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007691) (lf 855774093315080228) (lf 1007691) (lf 1007691)) (lf 3490077)) (node (node (lf 88255274414891845003001860) (lf 9371900836136794882072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356211759) (lf 8781442887394336833544) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040927463) (lf 9445795912016963928112) (lf 16040927463) (lf 16040927463)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 954857684640038940) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117051) (lf 8781289767206029213708) (lf 140200686117051) (lf 140200686117051)) (node (lf 1117020815994978472) (lf 936856480001851448) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 9150485867354883948574) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 6124985643284297842702) (lf 128106595147913) (lf 128106595147913)) (lf 136905641320629)) (node (node (lf 114908697043081) (lf 16644595832) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 98967723868206) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 9002812830075578630164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304358985919)) (node (node (lf 3959660571) (lf 9150296712871999160344) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 116561655005256) (lf 31339772715033) (lf 31339772715033)) (node (lf 778271) (lf 801731996895559718) (lf 778271) (lf 778271)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 1144014369366392860) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551768223) (lf 7010501415318493364236) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906717868) (lf 8781532989073698357310) (lf 15906717868) (lf 15906717868))) (node (node (lf 774698310208405636) (lf 927837191689322542) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 9371729708147047514152) (lf 34637904994319) (lf 34637904994319)) (node (lf 5033730061) (lf 8781397854696597929998) (lf 5033730061) (lf 5033730061)) (lf 16712130791)) (node (node (lf 46731190542357) (lf 819734300642738192) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 136351119769646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777815) (lf 8781713109969049321492) (lf 1777815) (lf 1777815)) (lf 17249067201)) (node (node (lf 87421510402190) (lf 7084333434206809341976) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576115755) (lf 5239505895649074839560) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876131) (lf 936842186350592042) (lf 1876131) (lf 1876131)) (lf 3211577))) (node (node (node (lf 11208351879) (lf 878304191582781456) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 6715371534432717832222) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441922736) (lf 8707628891700623392780) (lf 140750441922736) (lf 140750441922736)) (node (lf 1076488969238724782) (lf 8781713142954398154832) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 113809185431691) (lf 13087703092) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105904783) (lf 7379562412976084877352) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 6125057704176870785044) (lf 131405532717199) (lf 131405532717199)) (lf 113643749955258445950943288)) (node (node (lf 1237015) (lf 9150359758868735950864) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 136351522422836) (lf 12148170917) (lf 12148170917)) (node (lf 16711885013) (lf 6567833613938326896676) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 303139) (lf 102264782405656) (lf 303139) (lf 303139)) (node (lf 12953542829) (lf 6567788562548890320904) (lf 12953542829) (lf 12953542829)) (node (lf 15906709733) (lf 1098975073886732336) (lf 15906709733) (lf 15906709733)) (lf 3375433))) (node (node (node (lf 110511187370117) (lf 10939990040) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 7379508364282998194206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 8707718963693170966540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13577380159482921549904)) (node (node (lf 7600842271574581174406) (lf 12885450816) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 9150422824656682041388) (lf 3288719377) (lf 3288719377)) (node (lf 114912858284177) (lf 9445480644649884631060) (lf 114912858284177) (lf 114912858284177)) (lf 8255332411)) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 1098968476816965668) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 125906229436549) (lf 774706000279355420) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823350956079) (lf 882780298319167496) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911047) (lf 855781789896474674) (lf 16040911047) (lf 16040911047)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 810743593928343580) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691307167) (lf 6493920523659648335884) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906726091) (lf 1044949469739221048) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 954855490918711336) (lf 13624270987) (lf 13624270987)) (node (lf 11879686309) (lf 116558836432926) (lf 11879686309) (lf 11879686309)) (node (lf 128107668971721) (lf 8559955861018387841038) (lf 128107668971721) (lf 128107668971721)) (lf 1117027414004498612)) (node (node (lf 936828446616682632) (lf 17047249022) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1062930883168108564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153061709118619886)) (node (node (lf 12550660251) (lf 6715371531134182948888) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (node (lf 14765719760) (lf 1062940778772758566) (lf 14765719760) (lf 14765719760)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 12885426204) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588751483038) (lf 6567788564747913576460) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449960527) (lf 8781713133058793504830) (lf 7449960527) (lf 7449960527))) (node (node (lf 94567463469188) (lf 1116988376039227438) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026049810471) (lf 9150395800859894513704) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124497688330010636) (lf 7010555459613533536270) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 17114783975)) (node (node (lf 99516071190675) (lf 6715326490739862650896) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 7084369478396991160372) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 9445804903823055896596) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 855771350710796430) (lf 6715425574329711493144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11585104751532957909034) (lf 8707493781512778776584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892515) (lf 801737494453698608) (lf 1892515) (lf 1892515)) (lf 3440955))) (node (node (node (lf 1122313) (lf 1116999919636250640) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 92369580261406) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 7231916387398939181068) (lf 1630403) (lf 1630403)) (node (lf 7449976937) (lf 9445804950002544263272) (lf 7449976937) (lf 7449976937))) (node (node (lf 96217938927759) (lf 13087719478) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 109962437656616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 738671706507608084) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 136905775554793)) (node (node (lf 3691241495) (lf 95667175669776) (lf 3691241495) (lf 3691241495)) (node (lf 12148056213) (lf 9150422830154240180278) (lf 12148056213) (lf 12148056213)) (node (lf 1777817) (lf 8707655926492527198244) (lf 1777817) (lf 1777817)) (lf 3277077)) (node (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 12886425772) (lf 9002758780282980319240) (lf 12886425772) (lf 12886425772)) (node (lf 16443613413) (lf 8560172052492199690288) (lf 16443613413) (lf 16443613413)) (lf 3375437))) (node (node (node (lf 110512261177481) (lf 107214597963804) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 7084369466302363254814) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 8707745985290935238668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852679219)) (node (node (lf 26939175854093) (lf 1117002671837872200) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 109962706092076) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 9002776801278559600660) (lf 696403) (lf 696403)) (lf 17114816699)) (node (node (lf 3825410057) (lf 9372062961325334003728) (lf 3825410057) (lf 3825410057)) (node (lf 1107989974220161190) (lf 113262180548666) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 9445588739837034741796) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 783718697226534940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 8781505937789120135176) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 8707718984583891894322) (lf 1908841) (lf 1908841)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1116985074618007580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 6124958620587021942796) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500509225) (lf 9445804920315730313266) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793297612932) (lf 1335324) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 8707908114877520871436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9224480056519836713138)) (node (node (lf 3288473609) (lf 13826023502) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 1990867) (lf 8560081965106489327636) (lf 1990867) (lf 1990867)) (lf 70927023726655)) (node (node (lf 972861642219094152) (lf 864774695634042904) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 109964048269376) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 6567833615037838524454) (lf 1810525) (lf 1810525)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 927840484519739420) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 8781316788803793485836) (lf 140200551866551) (lf 140200551866551)) (node (lf 16846250155) (lf 1071986461069115448) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 810743601377476654) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 9150359772062875484200) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769480) (lf 738668407972724750) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523817079)) (node (node (lf 3422740499) (lf 6420151563962208682000) (lf 3422740499) (lf 3422740499)) (node (lf 102816619602099) (lf 105564793733166) (lf 102816619602099) (lf 102816619602099)) (node (lf 974931) (lf 9002866873271107174420) (lf 974931) (lf 974931)) (lf 2105473)) (node (node (lf 1946329101) (lf 9371702677753190219800) (lf 1946329101) (lf 1946329101)) (node (lf 66524816023593) (lf 139651802185806) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 8781713119864653971494) (lf 942183) (lf 942183)) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061833) (lf 14227767324) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592305) (lf 8560036924712169029644) (lf 4362592305) (lf 4362592305)) (node (lf 69826438094895) (lf 8707908145663846449220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863553039) (lf 13087653934) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 9150404808059149271080) (lf 97318524510351) (lf 97318524510351)) (node (lf 100948774286038799349235726) (lf 8707664921597154050062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528440393785)) (node (node (lf 117110136316053) (lf 7379454313390888255504) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412501) (lf 9150449850652492824628) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 8707610890496253411364) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 4362330137) (lf 7084369463003828371480) (lf 4362330137) (lf 4362330137)) (node (lf 12819325083) (lf 6493920521460625080328) (lf 12819325083) (lf 12819325083)) (node (lf 1990819) (lf 9002812845468741419056) (lf 1990819) (lf 1990819)) (lf 3440961))) (node (node (node (lf 92918464454791) (lf 107212584484888) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 6862972508620426952734) (lf 32438747488267) (lf 32438747488267)) (node (lf 4899512325) (lf 9445525676248111906828) (lf 4899512325) (lf 4899512325)) (lf 7449747505)) (node (node (lf 96217938911367) (lf 12483584058) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 136350717116456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465225) (lf 9445471637450629873684) (lf 5436465225) (lf 5436465225)) (lf 1153058410315284696)) (node (node (lf 12282175639) (lf 100065222246416) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9371810780636921724982) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 8707664933691781955620) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 88253503491431971867082756) (lf 9371873814539030609944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356244527) (lf 7231916385199915925512) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041038983332) (lf 9003056039848619868208) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 837764092583575580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691405495) (lf 7010402336126691033100) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117020816129425576) (lf 1071961172301299768) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885804043) (lf 878307491057238046) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 9150449838557864919070) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9445804899425009385484) (lf 110514274869385) (lf 110514274869385)) (lf 66528305913909)) (node (node (lf 97316511015049) (lf 16643981347) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 6715425586424339398702) (lf 106114751783057) (lf 106114751783057)) (node (lf 102762974726248130400632900) (lf 9445525680646158417940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 115457138711701987074490430)) (node (node (lf 118757524668552) (lf 6715326495137909162008) (lf 118757524668552) (lf 118757524668552)) (node (lf 35737953558569) (lf 136352327729216) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 8707655927592038826022) (lf 1810645) (lf 1810645)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 954863182198259740) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015642808479) (lf 6493992581253686394892) (lf 105015642808479) (lf 105015642808479)) (node (lf 893029) (lf 7674728344649111994430) (lf 893029) (lf 893029))) (node (node (lf 80999653353768227677749252) (lf 878304193596047406) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 7600842277067709333544) (lf 34637904994343) (lf 34637904994343)) (node (lf 7181295691) (lf 9445471634152094990350) (lf 7181295691) (lf 7181295691)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 9371630615761105649680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 113261375242286) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 8707800032884510294036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8658034753)) (node (node (lf 4228112399) (lf 94568200896536) (lf 4228112399) (lf 4228112399)) (node (lf 94300641436780481776877608) (lf 74772361183240) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1925349) (lf 7010555475006696325162) (lf 1925349) (lf 1925349)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 17046683676) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559295) (lf 6494019602851450667020) (lf 17248559295) (lf 17248559295)) (node (lf 140203773255855) (lf 9445795923012080205892) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 81604190059559036492267526) (lf 1116991674574110772) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 9150422822457658785832) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 8781713106670514438158) (lf 131405666967751) (lf 131405666967751)) (lf 70926621024313)) (node (node (lf 954862087250813074) (lf 6641602564839673528336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987297813) (lf 9150512901047276126260) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 7010528450110397169700) (lf 8120901657) (lf 8120901657)) (lf 3260685)) (node (node (lf 4362313745) (lf 9150404799263056248856) (lf 4362313745) (lf 4362313745)) (node (lf 16845856939) (lf 6493992579054663139336) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 1044931877552980016) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 878304192119652376) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167055019) (lf 95668115193886) (lf 129205167055019) (lf 129205167055019)) (node (lf 1026937276696404162) (lf 855760899175546892) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8657936433)) (node (node (lf 7600770206283894702214) (lf 1116999922857476160) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 95669054717996) (lf 35737416622121) (lf 35737416622121)) (node (lf 663569) (lf 8560036929110215540756) (lf 663569) (lf 663569)) (lf 2056315)) (node (node (lf 12282224791) (lf 9150449830861283524624) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 116560447045686) (lf 34638307680295) (lf 34638307680295)) (node (lf 614427) (lf 1044925280483213348) (lf 614427) (lf 614427)) (lf 3522845)) (node (node (lf 88255274414894044026257412) (lf 136349643374616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356211743) (lf 9002803816279254106120) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577798375) (lf 9003083061446384140336) (lf 16577798375) (lf 16577798375)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 1116987273641295900) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372719) (lf 9445372553860781031436) (lf 106115691372719) (lf 106115691372719)) (node (lf 109412288176133265261412394) (lf 1044942872669356088) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 6493920524759159963662) (lf 128107132035269) (lf 128107132035269)) (lf 136905641074869)) (node (node (lf 114910844559501) (lf 1144050655733727352) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751733905) (lf 6863008546213539004462) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117540287063797563540) (lf 9445534687845413175316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304358953151)) (node (node (lf 3959676955) (lf 86871619387416) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 9371900862525073948744) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248788689) (lf 855775192826708006) (lf 17248788689) (lf 17248788689)) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 954865381221548060) (lf 57728185999399) (lf 57728185999399)) (node (lf 7084410014100092207262) (lf 8707601870102859120652) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307833233580) (lf 8707800055974254477374) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79174300680324) (lf 927848737299611694) (lf 79174300680324) (lf 79174300680324)) (node (lf 61027123601455) (lf 6715425583125804515368) (lf 61027123601455) (lf 61027123601455)) (node (lf 7315431437) (lf 9445480641351349747726) (lf 7315431437) (lf 7315431437)) (lf 16712130743)) (node (node (lf 46732801155093) (lf 1116971880478375952) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 9372062977818008420398) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023635) (lf 9003074038853966594068) (lf 2023635) (lf 2023635)) (lf 17249018049)) (node (node (lf 104464276209814) (lf 7822203197156533583896) (lf 104464276209814) (lf 104464276209814)) (node (lf 32439015923739) (lf 6493884492663606050824) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1062942977796014122) (lf 1925351) (lf 1925351)) (lf 3277113))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 6862945487022662680606) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 6567833600744187363340) (lf 565315) (lf 565315)) (node (lf 1144045712696787118) (lf 9003074071839315427408) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 87420906365063) (lf 954863187500105782) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746027) (lf 9150449844055423057960) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 6272631656766815633428) (lf 131405532684431) (lf 131405532684431)) (lf 113643749955258445950812216)) (node (node (lf 2080579607) (lf 94567664025616) (lf 2080579607) (lf 2080579607)) (node (lf 12148170901) (lf 9372062981116543303732) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 792723698129174564) (lf 14564368537) (lf 14564368537)) (lf 3260687)) (node (node (lf 319523) (lf 7600923333064909127704) (lf 319523) (lf 319523)) (node (lf 12550840493) (lf 747672308692598792) (lf 12550840493) (lf 12550840493)) (node (lf 16443580645) (lf 1153018270220484656) (lf 16443580645) (lf 16443580645)) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 13087473688) (lf 110512261111941) (lf 110512261111941)) (node (lf 8633913990596238000266) (lf 9150395795362336374814) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1026937276495052932) (lf 8781505939988143390732) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13577380159482921353264)) (node (node (lf 7600842271574514024582) (lf 13087801408) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941055115281) (lf 102266124582956) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448465) (lf 6494019607249497178132) (lf 14027448465) (lf 14027448465)) (lf 8255266875)) (node (node (lf 31337759301641) (lf 113259361976336) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1153011673150717988) (lf 1810635) (lf 1810635)) (lf 3277089)) (node (node (lf 6641602578041397330052) (lf 819741997224149020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956063) (lf 1044909887320424456) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911015) (lf 1062947375842525234) (lf 16040911015) (lf 16040911015)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1116988373152940060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117039) (lf 6567707499954620760076) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906726059) (lf 1062963868517138488) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 954870334661230632) (lf 11476885643) (lf 11476885643)) (node (lf 11879686285) (lf 9371900839435329765406) (lf 11879686285) (lf 11879686285)) (node (lf 128107132035209) (lf 9445399576558056931342) (lf 128107132035209) (lf 128107132035209)) (lf 1117027414004367540)) (node (node (lf 936845489248256140) (lf 684626310076760080) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 32439284441139) (lf 9150422825756193669166) (lf 32439284441139) (lf 32439284441139)) (node (lf 729159) (lf 1098959680723943444) (lf 729159) (lf 729159)) (lf 1153061709118619838)) (node (node (lf 12550627475) (lf 6862945483724127797272) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023605) (lf 116562057658446) (lf 66524816023605) (lf 66524816023605)) (node (lf 17181671640) (lf 1071947978161717286) (lf 17181671640) (lf 17181671640)) (lf 3260721))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1117002666804314140) (lf 57727649128485) (lf 57727649128485)) (node (lf 9371810785588483047582) (lf 747674507715854348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927759) (lf 9003074061943710777406) (lf 7449927759) (lf 7449927759))) (node (node (lf 94567664820356) (lf 1116999921649516590) (lf 94567664820356) (lf 94567664820356)) (node (lf 61027123585063) (lf 98967321215016) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802479628) (lf 8707655914397899292686) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 17114783927)) (node (node (lf 117108257235091) (lf 7379409277394614468624) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579221) (lf 7822239241346715402292) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 9445831925420820168724) (lf 2023575) (lf 2023575)) (lf 3293443)) (node (node (lf 2080612377) (lf 7084360455804573614104) (lf 2080612377) (lf 2080612377)) (node (lf 11585104751532957909018) (lf 6493893499862860808200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 7010564485504485965872) (lf 1990891) (lf 1990891)) (lf 3506491))) (node (node (node (lf 40133852209157) (lf 9663963152) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044931881915957384) (lf 9371702681051725103134) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663171) (lf 7674638245168773726220) (lf 1663171) (lf 1663171)) (node (lf 8657952877) (lf 9445831971600308535400) (lf 8657952877) (lf 8657952877))) (node (node (lf 113810124972175) (lf 1144021519950659638) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 7822347321140702724136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 7010501419716539875348) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303956283625)) (node (node (lf 3691175943) (lf 6715425569931664982032) (lf 3691175943) (lf 3691175943)) (node (lf 16443154597) (lf 102266795671606) (lf 16443154597) (lf 16443154597)) (node (lf 16711885001) (lf 8781442902787499622436) (lf 16711885001) (lf 16711885001)) (lf 3408153)) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 12483723436) (lf 765686707202113544) (lf 12483723436) (lf 12483723436)) (node (lf 15906676933) (lf 8707746005082144538672) (lf 15906676933) (lf 15906676933)) (lf 3391821))) (node (node (node (lf 110512261243017) (lf 107214866432028) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 7822239229252087496734) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 8781532961585907662860) (lf 13893181639) (lf 13893181639)) (lf 16577896691)) (node (node (lf 1140973577) (lf 13423108168) (lf 1140973577) (lf 1140973577)) (node (lf 4362477609) (lf 9371846803936382615596) (lf 4362477609) (lf 4362477609)) (node (lf 942163) (lf 6567833605142233874452) (lf 942163) (lf 942163)) (lf 16846315707)) (node (node (lf 84628054252196339615170568) (lf 139647641436176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161174) (lf 116560715481146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 8707908128071660404772) (lf 2056395) (lf 2056395)) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 810740295393411100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 8781713103371979554824) (lf 34638576082975) (lf 34638576082975)) (node (lf 8121032807) (lf 8781505960878864318514) (lf 8121032807) (lf 8121032807)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553314) (lf 11274616860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672799) (lf 6493893502061884063756) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904835899561) (lf 936853181466918968) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767399558) (lf 1597468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055082509) (lf 9150422816960100646942) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 8781713105571002810380) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2007157)) (node (node (lf 82209907429028706310520840) (lf 14228414548) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 97318524526737) (lf 9371900847131911159852) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728659) (lf 8707655917696434176020) (lf 1728659) (lf 1728659)) (lf 115457138711704186634747998)) (node (node (lf 118757524684948) (lf 10200776728) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772813353) (lf 113262583201856) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 792724797640802342) (lf 761941) (lf 761941)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 12080021532) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911243935) (lf 9445399575458545303564) (lf 105015911243935) (lf 105015911243935)) (node (lf 15772246187) (lf 1099009158747635768) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 878300895061114926) (lf 1946296333) (lf 1946296333)) (node (lf 8707655931444491223180) (lf 94569274638376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443753096) (lf 7010501416418004992014) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121147447)) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 9371810776238875213870) (lf 100617462112403) (lf 100617462112403)) (node (lf 974919) (lf 9445588731040941719572) (lf 974919) (lf 974919)) (lf 8658083961)) (node (node (lf 10478164980977407000588) (lf 6715389545532692463640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (node (lf 843843) (lf 9445795906519405789222) (lf 843843) (lf 843843)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 1144030862041055260) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 8707610877302113878028) (lf 4362543153) (lf 4362543153)) (node (lf 140203773485263) (lf 8781695121958818873412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794827) (lf 1144009973803499566) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403519221931) (lf 100066832859176) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465358) (lf 8781451897892126474254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926621122665)) (node (node (lf 117110136283269) (lf 92368640737296) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 8781397866791225835556) (lf 5973385241) (lf 5973385241)) (lf 3178765)) (node (node (lf 4362330129) (lf 7379517368183718068248) (lf 4362330129) (lf 4362330129)) (node (lf 16845889723) (lf 666607515399782408) (lf 16845889723) (lf 16845889723)) (node (lf 8929278100447367282850) (lf 855780690384846896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729))) (node (node (node (lf 92919001325703) (lf 878300893584719896) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 7379481342685233922078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 8707664920497642422284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8657936489)) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 9372062974519473537064) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 6494001592850987663380) (lf 5436465169) (lf 5436465169)) (lf 1121531563521933528)) (node (node (lf 10671546515) (lf 9371765723749927010320) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930803) (lf 109963377180726) (lf 34638441930803) (lf 34638441930803)) (node (lf 680011) (lf 9002812838871671652388) (lf 680011) (lf 680011)) (lf 3440925)) (node (node (lf 88255274414894044227608610) (lf 9150539907251877609496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356244511) (lf 8560081958509419560968) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449944167) (lf 8781713125362212110384) (lf 7449944167) (lf 7449944167)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 900814488306286620) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405487) (lf 8559928838321111941132) (lf 106115691405487) (lf 106115691405487)) (node (lf 1049465172316979368) (lf 1098982770468175928) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 105563719991326) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 128107132035271) (lf 9445831921022773657612) (lf 128107132035271) (lf 128107132035271)) (lf 112434528969722038816768052)) (node (node (lf 114908697059465) (lf 16644333688) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 6862999539014284247086) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762089264516544363790356) (lf 801722101290909716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 139650862661696) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 9002803832771928522790) (lf 778319) (lf 778319)) (lf 3506477))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 1116992771199516700) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833775) (lf 6567779557548658819084) (lf 140200551833775) (lf 140200551833775)) (node (lf 892973) (lf 8560172060188781084734) (lf 892973) (lf 892973))) (node (node (lf 95117487743115) (lf 900815593925050414) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 9150368779262130241576) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 747675607227482126) (lf 13893197963) (lf 13893197963)) (lf 16712130803)) (node (node (lf 1220629) (lf 774698303697944592) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 116559910174766) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777863) (lf 8781587009179482718228) (lf 1777863) (lf 1777863)) (lf 17249067257)) (node (node (lf 86441664369572064459407374) (lf 9371720692151699734552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641405253634983526424) (lf 90165523972132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990885) (lf 8707655929791062081578) (lf 1990885) (lf 1990885)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744817) (lf 765688906225369100) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144045712696983758) (lf 9445804930211334963268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87420906365067) (lf 1116999922052169780) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 102265856147496) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 9445804900524521013262) (lf 114912858267791) (lf 114912858267791)) (lf 70926620893241)) (node (node (lf 954862087049461892) (lf 6715389541134645952528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363446580124630417428) (lf 113261777895476) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777877) (lf 8707628904894762926116) (lf 1777877) (lf 1777877)) (lf 3293453)) (node (node (lf 4362280977) (lf 100065759117336) (lf 4362280977) (lf 4362280977)) (node (lf 9224227823600260169882) (lf 8560027915313891016712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1062946276330897456) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 110510650499205) (lf 878307490654584856) (lf 110510650499205) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 6715425577628246376478) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 954873085387358340) (lf 1062926485121597452) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315529777)) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719401) (lf 98967589650476) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 8707610881700160389140) (lf 5436416017) (lf 5436416017)) (lf 8523833451)) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 9371900852629469298742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007643) (lf 1062939679261130788) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 99517413531813) (lf 9372062965723380514840) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956087) (lf 9445525674049088651272) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257863) (lf 9445804919216218685488) (lf 15638257863) (lf 15638257863)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 11543085084) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691372703) (lf 6051198665889813790732) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040960235) (lf 1062957271447273528) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 13087522846) (lf 10403045515) (lf 10403045515)) (node (lf 11611234445) (lf 113260301500446) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 6567707501054132387854) (lf 114912455598217) (lf 114912455598217)) (lf 134705544077493)) (node (node (lf 114910844559497) (lf 1144050657881211000) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 7822239238048180518958) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 855765297222058004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304358887615)) (node (node (lf 10671579283) (lf 6420223625954293252120) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136281) (lf 136352864600136) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248755921) (lf 882796790993584166) (lf 17248755921) (lf 17248755921)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 12482723868) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588751548590) (lf 8781388846397831544844) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15906668716) (lf 8781587032269226901566) (lf 15906668716) (lf 15906668716))) (node (node (lf 774698310208405636) (lf 954858789453594670) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060943) (lf 7084360464600666636328) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802479684) (lf 6567833601843698991118) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 17114783987)) (node (node (lf 46732801187861) (lf 9663905808) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061901273685835922) (lf 139649654702126) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728663) (lf 9445795896623801139220) (lf 1728663) (lf 1728663)) (lf 141304291852480)) (node (node (lf 104464276209806) (lf 95667712540696) (lf 104464276209806) (lf 104464276209806)) (node (lf 67623924949035) (lf 630578718380752904) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 8707718980185845383210) (lf 1990887) (lf 1990887)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 792726454291169416) (lf 7084306415907579953182) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 581699) (lf 792710503989641228) (lf 581699) (lf 581699)) (node (lf 1144045712428351662) (lf 9445795929609149972560) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 96216999387271) (lf 954870335600754742) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971407) (lf 105564391079976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074416656582) (lf 6493992585651732906004) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 113643749955258445145505848)) (node (node (lf 3691192343) (lf 9371720687753653223440) (lf 3691192343) (lf 3691192343)) (node (lf 16443154611) (lf 139650057355316) (lf 16443154611) (lf 16443154611)) (node (lf 1777865) (lf 7010555471708161441828) (lf 1777865) (lf 1777865)) (lf 3375377)) (node (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 12953493677) (lf 7231871349203642138632) (lf 12953493677) (lf 12953493677)) (node (lf 15638241477) (lf 8707718983484380266544) (lf 15638241477) (lf 15638241477)) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 1144021517937393688) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913991695749628042) (lf 98966650126366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630279) (lf 7674728317161321299980) (lf 1630279) (lf 1630279)) (lf 13577380159482652917808)) (node (node (lf 1187857) (lf 1144021520621748288) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 105564659515436) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 765693304271880212) (lf 14027399313) (lf 14027399313)) (lf 17114816755)) (node (node (lf 1677893641) (lf 116557896908816) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 8707718976887310499876) (lf 2056413) (lf 2056413)) (lf 3178789)) (node (node (lf 8412526040113757855906) (lf 1116979577059786780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638576148527) (lf 1062924286098341896) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781927) (lf 1098976173398360114) (lf 16577781927) (lf 16577781927)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 11677319196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117023) (lf 7010429357724455305228) (lf 140200686117023) (lf 140200686117023)) (node (lf 16846282987) (lf 1071971067906097208) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 15906250925) (lf 136350046027806) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 6125057700878335901710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1103514964915290292)) (node (node (lf 936845489248256136) (lf 5829855753602429288464) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 32439150206995) (lf 102266258800686) (lf 32439150206995) (lf 32439150206995)) (node (lf 974937) (lf 1153002877057695764) (lf 974937) (lf 974937)) (lf 1153061709118554302)) (node (node (lf 12550627467) (lf 7084306412609045069848) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 9371900865823608832078) (lf 66524279119913) (lf 66524279119913)) (node (lf 17181671632) (lf 1098969576328593446) (lf 17181671632) (lf 17181671632)) (lf 3162419))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 13422362652) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371806279240076607646) (lf 7010510422517748121612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523735119) (lf 9445831948510564352062) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 6863008542915004121128) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285802430476) (lf 9002803819577788989454) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 86871082516496) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864371) (lf 9150404814656219037748) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004269683425430) (lf 6494001601647080685604) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3350935)) (node (node (lf 2080612369) (lf 9150395792063801491480) (lf 2080612369) (lf 2080612369)) (node (lf 11585104751532957843482) (lf 9445372551661757775880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 7231925414389403238448) (lf 1925315) (lf 1925315)) (lf 3277119))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881915941000) (lf 9150359766565317345310) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1613893) (lf 8560081960708442816524) (lf 1613893) (lf 1613893)) (node (lf 7449976881) (lf 9445804952201567518828) (lf 7449976881) (lf 7449976881))) (node (node (lf 113811198713999) (lf 878307492936286266) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 113260972589096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 8707601874500905631764) (lf 1712209) (lf 1712209)) (lf 136905641238745)) (node (node (lf 10268893331) (lf 9150395787665754980368) (lf 10268893331) (lf 10268893331)) (node (lf 16443154581) (lf 9371783759039157452854) (lf 16443154581) (lf 16443154581)) (node (lf 14564270233) (lf 9002803831672416895012) (lf 14564270233) (lf 14564270233)) (lf 3490073)) (node (node (lf 1400995) (lf 9371846792941266337816) (lf 1400995) (lf 1400995)) (node (lf 12886376620) (lf 6567833598545164107784) (lf 12886376620) (lf 12886376620)) (node (lf 16443547845) (lf 8781532981377116962864) (lf 16443547845) (lf 16443547845)) (lf 3440973))) (node (node (node (lf 6198790635083801870468) (lf 107215269134364) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 9150404802561591132190) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 9445615748240659480588) (lf 13490512007) (lf 13490512007)) (lf 16846332147)) (node (node (lf 3288473615) (lf 13423370312) (lf 3288473615) (lf 3288473615)) (node (lf 3288670225) (lf 9150512896649229615148) (lf 3288670225) (lf 3288670225)) (node (lf 679955) (lf 792714902036152340) (lf 679955) (lf 679955)) (lf 16846250171)) (node (node (lf 84122774184073) (lf 756688302966538264) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 9371900854828492554298) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1663131) (lf 8781713118765142343716) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 1368103) (lf 819747494782369820) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 9445831918823750402056) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121032777) (lf 9445588747533616136242) (lf 8121032777) (lf 8121032777)) (lf 3408215))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1144006672784883740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 6567680478356856487948) (lf 69823216607263) (lf 69823216607263)) (node (lf 136904835670185) (lf 1044939574134423608) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793767399556) (lf 139651063988252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 102265185058846) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 9003074034455920082956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528306159701)) (node (node (lf 79724190736521) (lf 14228676692) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783081) (lf 136350985551916) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 8781442893991406600212) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894)) (node (node (lf 972861642219094152) (lf 6346391613663047041048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 9371873836529263165504) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 7231916401692590342182) (lf 6241820701) (lf 6241820701)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1144013269854748700) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866543) (lf 6125057699778824273932) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941613) (lf 1153052355081388088) (lf 1941613) (lf 1941613))) (node (node (lf 3020038157) (lf 819750800632234030) (lf 3020038157) (lf 3020038157)) (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8560027918612425900046) (lf 1663051) (lf 1663051)) (lf 8523800691)) (node (node (lf 10403094675) (lf 6715299469142098378768) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 109962840309806) (lf 102816485367955) (lf 102816485367955)) (node (lf 581655) (lf 8781532965983954173972) (lf 581655) (lf 581655)) (lf 70927023808577)) (node (node (lf 1302559) (lf 7600833261072361553944) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 9445804913718660546598) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 16643981340) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806492703664705568816) (lf 8781397853597086302220) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140203773452495) (lf 9445777908613570691140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 1144021519413788718) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403519221927) (lf 9371765736944066543656) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 1071934784022183950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926621122617)) (node (node (lf 810731505810817156) (lf 9371702673355143708688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864357) (lf 9150485879449511854132) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901705) (lf 9445480653445977653284) (lf 8120901705) (lf 8120901705)) (lf 3195149)) (node (node (lf 1946361873) (lf 7600878297068635340824) (lf 1946361873) (lf 1946361873)) (node (lf 12550824107) (lf 8707529810309797806088) (lf 12550824107) (lf 12550824107)) (node (lf 7047258149) (lf 882802288551723056) (lf 7047258149) (lf 7047258149)) (lf 3506497))) (node (node (node (lf 110511187370119) (lf 819744752580083736) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816082665643) (lf 7822203200455068467230) (lf 102816082665643) (lf 102816082665643)) (node (lf 117111478853765) (lf 8781451896792614846476) (lf 117111478853765) (lf 117111478853765)) (lf 7315726417)) (node (node (lf 113811198828687) (lf 1144021520219095098) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365777) (lf 139649252048936) (lf 26941189365777) (lf 26941189365777)) (node (lf 663625) (lf 747678905762365460) (lf 663625) (lf 663625)) (lf 1153058410315186392)) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 9371846809433940754486) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007699) (lf 9445534696641506197540) (lf 1007699) (lf 1007699)) (lf 3473693)) (node (node (lf 88255274378863047984037892) (lf 116558433779736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 8707655911099364409352) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927719) (lf 9003074054247129382960) (lf 7449927719) (lf 7449927719)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 927836086473162780) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691405471) (lf 8707502790911056789516) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117020816129196200) (lf 1153025966801928248) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403029131) (lf 10603487262) (lf 10403029131) (lf 10403029131)) (node (lf 11879686315) (lf 7822320294045380313118) (lf 11879686315) (lf 11879686315)) (node (lf 114912455614601) (lf 6051198666989325418510) (lf 114912455614601) (lf 114912455614601)) (lf 136905641320661)) (node (node (lf 114910844559503) (lf 16643981379) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 9150395804158429397038) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632852) (lf 8707664924895688933396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358985967)) (node (node (lf 2080612379) (lf 7600770210677578252312) (lf 2080612379) (lf 2080612379)) (node (lf 66524816023607) (lf 113263120072776) (lf 66524816023607) (lf 66524816023607)) (node (lf 1040479) (lf 9445525690541763067942) (lf 1040479) (lf 1040479)) (lf 3359023))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 12214255644) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833759) (lf 738667308461096972) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906717924) (lf 8707746012778725933118) (lf 15906717924) (lf 15906717924))) (node (node (lf 95117487743109) (lf 900827139535339566) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 95668786282536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 8707610878401625505806) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17114800375)) (node (node (lf 29139004497941) (lf 810727101253779472) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273753084066) (lf 9371900848231422787630) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023641) (lf 8707908119275567382548) (lf 2023641) (lf 2023641)) (lf 141304358969537)) (node (node (lf 105014031999119) (lf 6715398552731947221016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1531963) (lf 1044939574134595646) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 9002803834970951778346) (lf 1876163) (lf 1876163)) (lf 3178809))) (node (node (node (lf 13355786375) (lf 107212047613968) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 6641584558137745408030) (lf 128104447402121) (lf 128104447402121)) (node (lf 17248559281) (lf 7674611223571009454092) (lf 17248559281) (lf 17248559281)) (node (lf 1144045712696983726) (lf 8707908152260916215888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387275) (lf 12080930868) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 9371783751342576058408) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 9445831922122285285390) (lf 131405666967695) (lf 131405666967695)) (lf 113643749955258445950943320)) (node (node (lf 954862087250813060) (lf 7600833256674315042832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11363716797751741530132) (lf 116560312827956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564368585) (lf 9002776810074652622884) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 10625612833327407104016) (lf 9371765728147973521432) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 12953542837) (lf 6494001586253917896712) (lf 12953542837) (lf 12953542837)) (node (lf 7852564517) (lf 1071953475719856176) (lf 7852564517) (lf 7852564517)) (lf 3293511))) (node (node (node (lf 92919001325701) (lf 954870333587488792) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913991695816810658) (lf 7084360459103108497438) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1026930679425286276) (lf 1071933684510556172) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047094321)) (node (node (lf 7600842271574581174410) (lf 12886237248) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362477615) (lf 100067101294636) (lf 4362477615) (lf 4362477615)) (node (lf 14027448521) (lf 8781397857995132813332) (lf 14027448521) (lf 14027448521)) (lf 8523833403)) (node (node (lf 6715326495144419672198) (lf 7600959357463881646096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 136351656640566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 1071946878650089508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473695)) (node (node (lf 99517145063557) (lf 139648178307096) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356146207) (lf 855758700152291336) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638257831) (lf 9445831940813982957616) (lf 15638257831) (lf 15638257831)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1144008871808172060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117047) (lf 6124985642184786214924) (lf 140200686117047) (lf 140200686117047)) (node (lf 16846266603) (lf 1153029265336860728) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 9150539910550412492830) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 666610813934665742) (lf 128106595131529) (lf 128106595131529)) (lf 1117027414004498644)) (node (node (lf 792713258540826760) (lf 17046986878) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912512144) (lf 9150404811357684154414) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9002984002601856041108) (lf 936830091722686484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204578824383)) (node (node (lf 10671579275) (lf 6641584554839210524696) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542185) (lf 9372062992111659581512) (lf 35737953542185) (lf 35737953542185)) (node (lf 140752254075088) (lf 1044926379994841126) (lf 140752254075088) (lf 140752254075088)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 954868679756480540) (lf 31339370061861) (lf 31339370061861)) (node (lf 9371810785588751548574) (lf 6494001588452941152268) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1957999) (lf 8707908142365311565886) (lf 1957999) (lf 1957999))) (node (node (lf 94567664820362) (lf 954870335063883822) (lf 94567664820362) (lf 94567664820362)) (node (lf 25841409253391) (lf 7822230227550390878248) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094292082700) (lf 792711603501269006) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 16577880247)) (node (node (lf 83417800140907063963435012) (lf 6198817656675055681552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 6863008549512073887796) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 9003083046053221351444) (lf 2023623) (lf 2023623)) (lf 3227907)) (node (node (lf 104464276177038) (lf 9371729699350954491928) (lf 104464276177038) (lf 104464276177038)) (node (lf 11584834533905444192282) (lf 7010393326728413020168) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892547) (lf 9003074050948594499626) (lf 1892547) (lf 1892547)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 1116982327450206224) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915957412) (lf 7822176178857304195102) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1614019) (lf 7010555458514021908492) (lf 1614019) (lf 1614019)) (node (lf 9372022478413690945710) (lf 9445795942803289505896) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746023) (lf 7822320299542938452008) (lf 131404458746023) (lf 131404458746023)) (node (lf 936862535504150670) (lf 6567779561946705330196) (lf 936862535504150670) (lf 936862535504150670)) (lf 113643749955257345633878072)) (node (node (lf 3691175955) (lf 9150368766067990708240) (lf 3691175955) (lf 3691175955)) (node (lf 134702322573461) (lf 7822257256844736544822) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040025) (lf 8560081973902582349860) (lf 2040025) (lf 2040025)) (lf 3457297)) (node (node (lf 417827) (lf 9150449835259330035736) (lf 417827) (lf 417827)) (node (lf 12886425780) (lf 8560036922513145774088) (lf 12886425780) (lf 12886425780)) (node (lf 15638241445) (lf 8781505959779352690736) (lf 15638241445) (lf 15638241445)) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 107214061027356) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 8560172032700990390284) (lf 5302198343) (lf 5302198343)) (lf 13577380158383141290032)) (node (node (lf 1140973581) (lf 954873085252239432) (lf 1140973581) (lf 1140973581)) (node (lf 4362477613) (lf 9150485875051465343020) (lf 4362477613) (lf 4362477613)) (node (lf 114912791167120) (lf 8707628896098669903892) (lf 114912791167120) (lf 114912791167120)) (lf 17114816747)) (node (node (lf 3825410069) (lf 136349106503696) (lf 3825410069) (lf 3825410069)) (node (lf 855784546461073558) (lf 7822347331036307374138) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 8781505953182282924068) (lf 1810587) (lf 1810587)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 10603446300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 1098953083654176776) (lf 34638576148511) (lf 34638576148511)) (node (lf 15503777959) (lf 1153019369732112434) (lf 15503777959) (lf 15503777959)) (lf 3490133)))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 819754091852234780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 7231790286609372577804) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040943819) (lf 1098992666072973368) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 9372062969021915398174) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 6493992582353198022670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117027413064843444)) (node (node (lf 936845489248239752) (lf 6198790635077291409424) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 7600923345159537033262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729111) (lf 8707718968091217477652) (lf 729111) (lf 729111)) (lf 1153061708850118846)) (node (node (lf 837756402512576650) (lf 9150341748868272947224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119897) (lf 136353267253326) (lf 66524279119897) (lf 66524279119897)) (node (lf 17181638864) (lf 8707718977986822127654) (lf 17181638864) (lf 17181638864)) (lf 3326259))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 1117005965339246620) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 7231871351402665394188) (lf 1581121) (lf 1581121)) (node (lf 8523735087) (lf 8560226106682844512324) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7084369471799921393704) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 9445525677347623534606) (lf 1695823) (lf 1695823)) (lf 9372063017957968363702)) (node (node (lf 99516071190661) (lf 6420223621556246741008) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 747687701855387684) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 4362330141) (lf 98966247473176) (lf 4362330141) (lf 4362330141)) (node (lf 12819325107) (lf 6124985639985762959368) (lf 12819325107) (lf 12819325107)) (node (lf 1925283) (lf 8707664940288851722288) (lf 1925283) (lf 1925283)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 9664225296) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 94568603549726) (lf 1400875) (lf 1400875)) (node (lf 5704851525) (lf 8707655913298387664908) (lf 5704851525) (lf 5704851525)) (lf 7449944113)) (node (node (lf 96217938911371) (lf 900827140340645946) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 116559507521576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465225) (lf 8781388850795878055956) (lf 5436465225) (lf 5436465225)) (lf 9445854497302812360920)) (node (node (lf 10671562903) (lf 98965710602256) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 9150449851752004452406) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711884953) (lf 9445525689442251440164) (lf 16711884953) (lf 16711884953)) (lf 3522841)) (node (node (lf 1466531) (lf 7822347312344609701912) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 792708304966385672) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8781587024572645507120) (lf 16443547813) (lf 16443547813)) (lf 3457357))) (node (node (node (lf 7379382255801213173892) (lf 116559171977244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 100066161770526) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 8707800028486463782924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443662515)) (node (node (lf 1140957193) (lf 1144024269602144328) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 113261241024556) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 7010555462912068419604) (lf 1745107) (lf 1745107)) (lf 1144052310303654074)) (node (node (lf 119307280490633) (lf 774702701744455704) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 136351925076026) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056347) (lf 9003074047650059616292) (lf 2056347) (lf 2056347)) (lf 3162407)) (node (node (lf 30239724216359) (lf 837761893560287260) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 5460875833932270125068) (lf 69823216705567) (lf 69823216705567)) (node (lf 8121032745) (lf 9445615769131380408370) (lf 8121032745) (lf 8121032745)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p26144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dfe2ab859a9efb03640cc842503693b062178f288d731ae47604f7b8a7606127bcc47b0a793dde0c2818902763c8a7bac45d093d1246248853c9ee70bf433a4f7180ee3dbe0af8e889edb17e437347e1901e1f8278dc5411e351f4e3e987da9ed7058c0c34f698fe2120a066c0cd01a600927b3c53909453cbe0a18f2e9ecb1d042234f0783b23c1a7b1cebd088d1f5617d84468f9720c43ea476b8f961daa41fc6d5105621042c7883f0e0d3b26377858f07f21aac38347b79d921eda7b0c0591ce53d7e35986e69ebb1bbc1fc8f129eb704740d8806100d2065430f4f5987263d5e35286d49eab10bc3d74f538fc61f42286c4f90a193d4622f8e46903f11dc24346778cee20bc418881e9e9f1b9c2f6853c9e9b1abc3714f4b88be120a39dc007101a1cea75dc4231d753d262ae8077023e047404680b9007600dc24f853903053d1e06e8e7a9e8b1b5431e8f399e7220ca3fbc80f0fed3d0e2ac859a9e83014c07647e390821f8a77bc15f1ded3cf62c786a31e793cfe2018f329e7b18fc33a870b1db2207228fc51f0a3a0dca79dc4f90a8604d434585870a1d3ce633a88219046208279bc5311e6b14ec3714ebb86463aea73ac4291d711fae0af81b10312061406687ea849336241248e748fd704e479147938f961e4a3d4c58f0f561ea440788310fd6211426285690e193cce0ff83728f23208c3c8451589fe1452798cf250da51ec629c853706f50de620587310f610dde1bb853b06f13cbe0b18f2d8aa60612795c4230f6103be26780ee9e5315dc76f4f2780ee3a22792ce8710593c8e034806100493c862ae81849e3f0eec3d3c7a71e3b20f43db4f1b89f2117c28547a590821e9278cced910551fee42087fb0a551f263e587c89ccb211c3f4c8230fd10c8635283891cc9048e1b7837302460c8278bc71b1e2b14ec0d94f13863639c2788c4291cd114560a185149e1f151c2fe86d49e1b140c2c04f0b9cc20092784c6b30dc53c1e2eb81f49e0b10547818049036d3c0e20a8ee10bee3c060ca80249dff14ec77ec40f1cd13a7627f8e9c9df7065c0d84ef983623bde08681889deb20c43d44ebd9d7a20fa779c41d1de31c6c2bf81b29ddf1bdc37a85c49ddb00dc0a38eeb803602e2774c6f908521c82288c4ff0a29021e27f8510810b021400480869dcf17443064ee58abe0612771c38706e13b8620a8edf82d606ca76ec55f1d7d3b6e0cb80cd03611eb63e587ac9db3210441f4ed78d6605ac76ac32306f53b462c786ab07da1c1a2a8c5510b163b42769c47b09453b46399859a9d9f12243f8c7f10fa720f43e94ecd8abe3b0a3f9c8310fe53b2e210816b1cd13b2641e88428eb71fc441e875a9d8f1be4357872f08221c6a762c5570e3615d42cd4ec382be0612760c5e90e313afe0b181848ee3203c3b84763907a1d8a75ec8410f7d3aee0b186bb06f53ae60af8e689d6f1abc34985510dc517de0cb81b28beb17dc2fa853c902f188432747b18df21ebe35d871a8dd3076c2fb86e88eff0c0440b87768c670da42f38eb68b8f17bc2e340bb8bb218ca05bc0b7001602ea2e3c051043d0efe29d8186800307443d787b31072206c3bf877b040a080c2d0800103d10ade0ef82b68757177434c4357877e10e215bc12906ae3a6a0f2c1d10b8e1b2c0f283ab04cb1ddc41d87b08117022c15b82649d6f074411282bb04093ad6004814688cb1e0c3ba445388a6142423240f9811203e40554eb38a9e14f2758c5d30c191ba602b821c8dc31b8429786e88f1306740cd80248e8f20ec3a341d58f121ce40ea4eaf807202e23cec6230b011d7e41c879c8e871d0c3af4ead820202aa755c0570a793aa62f4860c904f17a430547cd8f9a206c413447388ae11ca753c0510435205e41d87968f0720e43bf47398e721e0a39ec5a70e7a205a3b9c81b0ee5134e22c805309a617c423f46198c5e185c30c85808f2b1dfc41c87949d4b07642ef835b03e93a8e3ce88390f5d3a8622b80410bc211ba74fc45700821784239474d901a1d3274ec58b0a293a6e33f83329d33076402085e103ed1de641487789d2f172c01681ea9d2b189404e82729d27162c2a685988c6b0a8c318c6310b5618d20eac1d5008a0adc10340f18baa1822077c0ef002603c24b7c4e709d613844b74e4f87460e3c1d2899895ef0e4c1d389c29547139c2fe8e4e8faf2a8c3008af68ebb096c12a85d70c111d0641788310f851cfe41988350e7e1d043eb875d090e149c0bd4e9190663a3e41187d68c23155427a85988c1f18442d4860e9d1b13fc2a6853c9c430b3c337c6210ca1199e333866f0cda3882333cdcb0cce373237ec6fd0df61712745ce6d0372187e0cb8024894b31541568c3a8943129429684a08c3b187c30e85809d1315740c44e87907a1fc2742c197013d3a0e3f988310ec93a0625484b684b307640ed82589cff1d043f54e7d88f6136273dc47b09de135a73cc6f90e3939de2c58a989ceb2f3c5ef823317c9195631082748ca719542d986529ce7157c0c44e7183220eea0c5c6250b0106060c58531030139be1e4809b04e539b60b28195037139ae2e986089cd306640d94e6787060f84732c31b06e1398e18d834e9687152c1ca86d2967b398c59e8b5f070e2d0a731c9d713960e0c4de4b3d87320e3459e4e61811e024c2c04e5f82520cc20f3c1d103cd) (q (ReplayFast.packedGroup 6 0x3b227cbc4a9098920c627384a908ee20c279fc4e709523cfc7cb505381b206d2828c1bb15393c7e18d83f71e3e1e8a827c56d03494136279859ca0931cc482449f382aa054c4f94a318d4a1a8c5184b9d973a1904597504b883203640db50499e2a166c779c52f0a623bca3e7c7cf0da9411e2aa84f509454116392897a9e2b15dc2ba841d1e2a107438d5043838e257a820c1bb14e940fe2aa84f50b3d40f607381b48f4705643d1503b895e160281cc0c9201f403c0d64f958b0a117c7ca47a387ee0c821a7c7a3069d1d263bc8748a06f1a943518b70a06b14c42cd416f824a05ba819c03d03f7177c0fd5031a062101c1fe8a76a06329841ff8b12a05b40b41fc840514c540be2fe8812a05b10041fa8403151140ae06e811c8bdb16142548f690cca3e5a24cc70b1e321b52246c499091a14f22f5c5ed0bd614f2814c4e71d9d409e5b58a99080a2e9a667cdef01fa333a812c54320471a2c2c28fbca043117c286501f8d16257a5b6c6a30d4a2db23fbc6a30d4a273a3d6c7ad10951e8e3fb87a2a03b1a2c4f3501b8a6206ca80ccf191d911eee0aa87a786360fe43558f5d0f4e0dc23b4c07b02c63a220a7c7690f75052e0a7800d02950cae2f7821e86470cac191869ca02f002c03f50158aae3c22809c5411f2d404631f870a859f18841678270a01f1dbc263500d8dde0ff4383500b812209c2804c45b0b013eb61fe8faca00f0c1c802c20d04ad083e10782549e9b1cbc7a646478c0e1b9a322c6470c8a1712801c1351ed140060128fff832e03840d848358bfa151c351858f095211dc31e84c10fce1fa441a88470ace1c127fec82903013fee23f853c9ff315640c24f958a163e5425e4ff78b0a3a047ca850a9feb142c7f1cf250d9d20d63e587fd090e05447f147cf8f9e20d27f9c5d31cd63fc62da86989fdf17742354fed8e5a3d327f5c67d0d313fa61c486d29fcf1be43904fe582c63f8e02c81889fc311ec26a4fdf82c606227eec5ff073a1b5a7edc56909753f662548800877f14bc1df4fd7807611b27eac4771d2d035e06b80249fa7037c07180249fa3180c7ac4fcf80ea06027e6c6af0e313f2e03a81888a070cac2814fc98a7606227e3c15f03113f1631b87209f87117434280869f8310bc0d94fbf8fd2211c3854ecf88be1614767850c9f7b3cc42874fbb898239943824fb99052097205ac08d01693ede743850e9f6b1aec21787208ecf12ec3ef87668c0b181c302846e9f571a8c7d54fb388523eba7d8c07f002a051a7d7c6f90e351dbe3f4876e9f5b18fc3844fab8c7a1c127d4c5370dcd3e9e01b80b09f4b10ac79e4fa38ad21c1240dc54d1035128627c84a3094211d422e87371d0e142a7d0c01b028d3dd624487f18fe2142a30ecf750a15134630e84d1095d3d5e1ca8f569f3f00d42364f9d8a72135a7cdc08d01713e6673284c09f2f117c28684b51f2b1f7c3fa4bf582ea2fd27c9c4c71cca1c227b4c58508be3da42864671898219c4412ce7f10491f4e24187d309693e4609381b09f1f15f426d4f8d8362066421a4f8b8e6a167a7c4c5dd08dd1a7e792850a8d371a7c2d6869a900f117c708473b8e76201a7c3c6ef0e0d3dde2ea846e9e7f19642604f3d841a0dfa781cf030d9d3c1631082728bc301042f081fa9e0714942414e9789521302731c32306ed2bde3f184c09083021c288814508dd20f601f846e907718fc201870a907308341bb48318c7a1302417c6b30dc920a601880350a25208e027853c9037162c2cb4819896a13043f187d8902b154c7bb48138e4a3cf2408c16b1e05203e0b58f0483cb08fc0f2473f8a921cfa406c6ab1e7d202e1c18e628117074c045431f87462bda0e8c1d11d2d080e0e9820283af075c18f420783a6081a105c1d3041508160e9820483d707440f544c38b1a130a287c4f90a1d142e27c850a8e0f163c38341ad8b2206b2384c58f0e111c162c787048e1b163c38644c98b1a1322263c58d098d13062c684c0898b163426241e983a207a20f1c1d103c5200e40788028f9f203c3e74769901e1da2003c829000d201641d88048eef20ec3bb46139046184a3efc8230fbd1d5e41187568ffb20c43fe4809906220ba3ffc83d0ffd1f6e41e87da8f4320f43d04801908220023dac8410f691e3e420878e88f3203423c47bd90361ef23d9c81b0f651d6640d87588b4f20e42d3474f90721d3a309c8190c25169e40885a6900f20542d348059026169a2b7c8090add200e405856e900320142b747ff900e15ba295c8010a551ff63ff852a8f9f200c29547378ffa14aa23cc7cf08f1001e39b80068413074c1044f5f82be06ca385c58f0e152d0e3528b429d4f157c7af45c783b6171a74dc1db1d4d38860ef8e9a8d0717cc710465583ba19520fdc1d903f507e60ec81f888d7115c235447188ae11c2281c5030d0539be0ee8e6e8257141409541f583b207d20fbc1d903ed07ce0ec81f2843b076c10e421f83b6087a136c1dd04d9086e0ed821a8433076c10c421783b6085a28cc4ff0a31144e27f85128a2f13fc28b44af88b612ba236c45708d911be22b846e88ff116423f427583ba09d2137c1dd04dd09ce0ee827284e30774138433383be0cca19ac1df06690cc60ef8330865b077c196432f83be0cba72fc1df1cbd3e160b18e729d2b077474a4f8382ba060a7c0c5550b35) (ReplayFast.packedGroup 6 0x3b3a883c6a31fbb18f43858e651f2d3ce6345854305f617fc79c8fdc8d3f1a7c36b510582c63f2a79ec42d0d76058c79e510391222254012510182c2019c0c14f318a8e161422f868b1e6143fe2128e68a06b06d40db8577206943e627390f8a1fb1a8c377863d1f7543ee2c884a908ee120c3e887e30ff606a426150f98b0a117c2a58f0f0bfa20b44198e871d1e14340ba8488a1ef0bdc22350f58aaa13bc2cc50f38a9604cc8114fc588ee12a427c858508be120c3e887e3100213043758fc4a1df06dc0da85310aee1662818c16b085606da26cc0dd0c961362816c5110ada1a1422e86d71d22120a2bec4f30b3214b429884d70afa06c2757c58520410b762dc81db03ba16fc32682dc95030f841f38a808ccf199c7574f1f83263c7a814c54120513b3e2a08ece9ed315047b4483b8d5620ea7abd0310e0240b223cc54b1ead115622a847885af1c9c877416f80aa0b5a025c04b02dd0b1631082c48527024414950158e6640527f6c5571fd93f060b58fc0a1e3057c77e456d8a9a15b2819c35f206543be37783e721d143b60b18ff8a1d718f48398708a1d31a8c3834eb389fe3aca798cf310a1513462c0809909a1122e027848b08fd20662548818a1cf06640d850e582be062476d8f22a1c7140422c855f0d5e14f2870c62d1141437e468868b120d3cd603a860c9c8b439479a90df21c61cc472244d58a9a162c043445b88b616f422c85b709e6135426b4e45893a43847228906a1c3162c86c90e0893b115c22c85b70b5e155427a849d093e01e43054e459232244422b85bd0b6e16bc30488fd09ce117c2fe8e3f09e6240c326863d1c89438e22b85b70b5e420c81f86091222241c47e85fd08be390c723866b0c5a376418888a09e6b438439985570aa2004401185b70b5e438c872903f0c1a01d47e78189029a0d7479a50e590c206f444250e38e6643842a885c10b5e0dbc370853b0d3a0d747fc50e1910a06ec43950df8b7a16bc31750dd8d5e1cbc1b750db8836114286cc4570b8216bc2a98513010e050c34c50d78abe3d3286ac17d0a79434e37788e489ab037432784d499c3343468d833919c14346320863d118d433e3b581a4a19b140422c90c98d764322626cc5518da09f462650cb8abe140422c86b32193058c29e464782d60dfa2adc55b0c8d37ee7058d77067237ea84cc8ff08be24225e4c0d1095a135a30bd0950c5e185c38c4ae988ee16242a4845f026214347b487ef0fc63cfa120c24117922ba46b5824317992ba65e48d568adb162c28943b9884e3eba1dbc3b90ada0eda4a4c94915d202fc4a74949819203044a45019812e188484c49698a9640647ab4439887208341be496592d20fdc4b241f784da09bc00581f6a18f3af438550c583ba09cc2de8024a187003c05c41f78b5607da860c09104d942fe2eb803903ed42de24d8082948b175c128803303ed28ce12790b6945728ac51983f9148942f60dd8894a1770ffc1fc8a7e8e931d240f550b98bde087207cc1a301f142de2f7804d043942d631e8b2a80a3014410b50b380620202858c04d043542be0268216a15b01342f7821a955718fc31e8aaa88cb119485450ab87e60fb41f38a768e931d2405550a9808a0af48524a4d95522ac41ff8a4ca14f0b2c32950a58bce081a851c07504b9428604b8654a13f17cc74d45298056078a1b7c55f0dcd0db61b7852906d905be0be816ea13b025c1668270a13700ac0f3509985aa09c23ddc3870f75414e20c9052a12f190c38443758d461c9438242d78a761c6438d85f305ae0dd410f468f8b6a1a3c73541af835e1142840c02f020e42026f9c345067635426b1cdf3068a0cec6b14df39ada0cfc6f950958c2a18ba848c04b02fa42427cac5411f2917462e885d90dbd424e093809500493eb63778fac9f7f05ac20a81b6892f18f441886ab1f7d00d601a85d5092e11ba757ce1b1b9219a470c429385263aba834d069070a0e1c4cf5069937a0e4455c4d658d4641a25e7c3030c9d0b161628270979707fc6c44bc99792089411e8bd697932fcc1138d96940317fc5004241848208ec1178247179109065e5824104522f3a5e5cd651795402e310900a8faf2a942ff87d6a12300c4041508f801200540a4508d833e1602845c36703c942266dc8dc5076236a26a7cd4f1afe09f46ae4e95858a37d2737ce950c4239bc2c04df58c4209ba6b2c2351a79358600d814c9a1b34346b08d650692335a6b0c347068a3442686cdf51a1a0d2c6b05087806e0532842c58901520692841c58b0a9a166a7c3c6a31f0d420604680b2a0ff00f428c501b8aee406c28b507d807a0104289507b8b6e16f432850798b62003c2e181470d32144283bc5ab0ca141d63168aec8acb159426050738ad21302838c1b70afa14e426d506d908e1fa441845dd8a9a162c836867f1cbe1772837c5d90d3141ae043906b0a21177634c85dd0a2541b62888087025241ae01f8146a0d31b4c78c8704a0cf100c7cc5065806e00ec2894f998c8611dc2548f990e1903360b280cca0c71fa429540cd819a41860b281b7036a05a430f40d5819e0354012505f80d6018c012505d811a03b282dc1990369352e1438d4a95373b2454d4165832a05940d947ab87ee05643d181930f561dc40d65059881e06d282bc1651df90d3e79d813506360d3a82acf5d0f6e))) (q (ReplayFast.packedGroup 6 0x1ac08b40f388fa03ca8d9c63117e906a60e281bf126a070c0df89850ab206a41d1838f2365462e79286d4835306fc0e189850352462c0a18a430a8604fc09685592042474c51e502189ce40828c5c1c3037e26142ac8ebf145e0fac8c551cf8e6a40fa8c5c5591d7e28bc7e791cf140a0bec2ff918b1486150c7b28f58a3173a4c2c584dd09ea13cc51e8a410a8e462a8e9c4f500ee474623985391e4d473e1d1838f13f93f462a38fd0a39b054c0ac89cca397290c22f8a3ca32346445ba51c992ea117c4b8412b833604aa8e3c077147947161d1838f1589470e17782ff12b1470603a830f0312097412a8161065546fe03791bd827e0602589cb2b0182256221cc43906f50fbe1f78b12a3771dd40f5517988be45e47ea4467a0ca02ca021c4671052419483e80429fab137c7ea51b9841a1aec216837ea36f0bfc1778922a36b1cd47a1502d89c619d2714d0830d3638a27dbc5470bfa11dc27c87ce9ef313d47494f318cea20942634e7f8d76058c7f384cb0a7906a60d4861c8757144c1d58510864f099c15241a9835206fc51241a9864e10fc3608591073607140df81c3126a26148c18e930a9a162c26e84f509e628f452085470bfa1b5c2548477205a1f9c2608141098645ec31b868f035606a450e84271fce2ebc35087ce8daf17f42a388090dae149478747c79cfe1f1a193c3270c3b10fc1eb43279ef23edc30e81c5037e24d451e8a2507361a2c2ac8f31064e1a948d9ca05220a28ba781c4e71e05187630e8fb7837e070c4c2461d8c3a3de60df8a429e4304b47904f39825a3eda30ec5850aba07140df8935144a13d43088077073615c430e86a10d4a1a8c5178a4b02c61da42118f79140a3f9c31b8a4109c23ce28d8c68b169946b61d1839b1575468e1ce91a295830e8c1c78ac095af17f456b4ad18bfe17f45685179a2f246b2781c58508be17f478151af968a0e245b051ad8a86161428551678fde1fd476c87df22ce1c1a8d5c6bb08463f9a8d4ce3f0bb611aa781c5471e053fd62a18ff4a34f1a8c0c983ff0dde45648748843108a3c7440486cf067a0eea7a5c4e71e9546963168e4a9e07142c3fa8e871d1e20b478151a38bfe14728d0c625095d467e8bc850aa33b1f2c241519b88ee1f4a8ccc5fd08f1465e3168952a32b153474e447b8aaa11ec277849e96730e7c1ca8b38a04316142fe90211ed23a1c292882d1e1d398e1068e62a327153483291449f87029c64446d790121f2c36b8fc30905464622f8b7aa31f1aec2168720a31b083412a518b88ee40b28c4c4eb014e18b425d51878a421ffa8c2c4f31d25460e39a90828da71a941c786d2a30312a457b517f89c23a5a278c4f11cf945f62fe84e70ce945ee27080c91da51dbe27080c9035a1dbc76951798fd21fd28bbc5211d2d1a662d885c30d3145d613a82a49fe316a47f851738b5e170434c513d8b5244f28b8c5b70b821afc6db46098b6216e4304516f8b5e16dc30445c784aa171c12e516d89ce117c71f516b8b6216e40ed81d922d3182412b4fbd8a863ef28b3c569096d459602480e8a2c70dfc1bb86b706654586418847720c5457e0bb8179221145761ff8e2ea2b70e7c1ca8b3ea2b31a8c37783ff107d455e01e81f8a2ab126c307515389e240aa8a8c07904b5453e2d585ad0dfd45360948332a28317f48a0514ba066452675084d4a28f135433dc67b0d3216a435f4219842e086402a85f48d1f3ddc34784d4a28b153474e8f890ad9450e10d805506f511be24a882908dd158631684bd85f2029c62f420f88fa3aca031c063041d12e625c856109792fd65e38bf49cd7097412a85ef1cd5447e3988411223e166a8a0c2f110252b5e2ff8ad6a27f13cc08f4f7789263dda89ec5b30c5d1a3e2e9868f0d3144ee2d585bb0d3144e62dd8274a26f44ac83751358cfa1bfc2d58fea92cb25941ff840512c134be5e38a4502ee34ba899c3ff1c1144c639884170f5d44be35286a3158d44b62d585bb0d2d2f1e0bb8179178d059e1bb837f02ce0cca6f0c2f51bc144ae2d685bb0c5d2fd65fa8d1881af186c13740d181a2035a894c5df03f143ce1cf90f2864f180c2c2845f064d39e62088e78a24f1a6c68d5125a03a26fa891c3ff1f0d44862088faea23f14bc7d74fe98d4a3fa288ec5df0d3101ce03981ef04a9446e13083bca23301640969108a15720a40c14b5d85de0f8c32084470cea20843e249438bfa17fc4a14a8987d60f945ae4a81a1562a045444fdb8c823b4c41286729da719047cb4e538aaa13bc76946778cee1b52695ce531a561424720462b8ac63f6a314c62b0c522012731c41f1cc5445e2a583a50da93e0e254847721f92d8e35286a316c5379e5a2868b171136de22c85010a7936be3168672815b02b405780248d3f154c09d8f82864f150c34f412b864e04aa6a7cd4f1b5e0a1c13c8db69b5f379c1408dae825705740954f7b8a5e3dea88ac6a31e61444e0ef81db06f944467148d1d0a12385a540c3e5150111ce251849f0baa11ca887c049005e0202886c8431e3a0eea57bc4f90b0a1ffa43fc87f11020092500c5fd1401146e31e8f450cea146c57b881ca2173e5c811c8250ce93d163518f448fe31fc424146d182863f3a30ec5430d16408c369812d105a060c74385390c391186273862b08c212d228ec6d10a3a1b5a884c4e70bfa) (q (ReplayFast.packedGroup 6 0x57474e442188423b5a90ec0bd1cc9036e06d8fbe9f23057c0c490e502163e427b7c07b1edd486e274920388be3dd286bc36f0ba6435a751c55f0d5e057c3968f430ae215d42bb853d1f9a134c0d843ad875a3a8c90152198b960a2c84d521782be439a90ac7e31db21c1674b85250e09484e359837aa423052c68d50939dba3e14018814ca07311dc81c4eefa12606da38fc55f02c61acc80a873321da3d0c346836f1f0a0adc2b8848d0ba617ac1be824f0c191926397871f1e9a1c6c37386490ba63bba887c69d0cfe443a907d131223715d47a1510d863644347644e0f8322446a6e9d20f1c1e11246e94e0f9c1e483e225844f1b893d567aa857f1f8148362688720a4170bbc81751f18ab247c48e84f418ab205ac35d842f1f823b048e885f70af2166429e84cd1e813b563598ed480af015c10d406782c2019c7444f8d9d7a3b225e4c58b0f9b20a48a241d587fa2f22045c1d5011511c62ea84708dd3124c235468d8ab2167a229c50908a61f3434644658dd2087402a853c83d311940f440b19f1a10ea047c0b1011e06c2904c1c51269481e009800b01014816009800b00f9480e33c81d6a07b106481e5201880a125a8ffc7ef1d5d131e76c87e30c7a131c0d590eaa3fb1ffc421870c829f053c0d251fb82be062487291f9821a06540d84fdd8ab21faa26bc4f309ad37de0b080d30361363e2708fdc9a27344c1a2833f1bed344e68e83391a25089e11382391b1d47de00a801b01d944060048015029a4402883c4e1220d067e86787f8824f049c0cf51f583b2076c12a51f384ba095c026821ea3e3175c0d94a2381b6288a849c55f0baf06240c280490062424a0fcc0330bae07e28f7c09704d947b628284ff029947ae2e08011066605347bd837aa157154c0a090aaa2af19fc1974f5b82be3d6a2a7c35f22ad121e00580ec82e705cc24345158aa61452021c54f0085188e3118272898f1f8c76c84c6a3d31cc484151e78abe1b8a8f2c045055a081a8f1cd531ad608bc69f434399b20d0c6b84ffb8bea3fea8f0c6ab06e5477e09381469f470fc48084e6582be3e348e84e538c0e01ec729457d887e1c9c06244c7898e13142928fa289af036c2be85730aee135c29c81b089931c2c73284c8a3af399438651d182be06da6d0c40303fe36828d8c55f02c63e1476e86b31d4e3c2415b8253215a0df23f5c7eb235f0654872517b8aae1cb42cd46258c4a09c28a1c1631d1201c4407510f86ee16d435b91429da7058c35991129503138476941a983522a02281c6b70a053abe2a08eae820f041c88751018aba440279fc4771e7d457e2708834a0f3008483c45ed89c617b27ccc4df1f31419e3559066a00715048014f758a823dd2574c4e115d13ea633f869c8a5b14b47d45119884e3f9a87cc5d90d3943ae385852521d54026187825c80c70c240314b39967226ec1c489c29feb1a2c5884fe98a0240227f1d1b117353f263458fe89f172dac3458b3e9f1303244b94f0d8b8a1bf47864f698d76105c38f4f598bfe2b12792c68b1e763c9428e4f338612035408b46098c12210a287cfe30a1d3cc61ae81809e171a2c7814e9d8a6a058478542ed85da204a239c181031214e4239803f093d2f2637784a0951317fc7ac483f82ba04e40c1482d8262143a164c0a10591159e8af90f88a33139c418863d095211dc3f38fbb0ace1ff2288c5110a32153c75046099e3a0ef212cc60904b10fbe2ac910487d70fac1f747cf8a5e3f223cac795040513f62898f890a211286351883e88c711dc2718f30819f033c7308116825704e409540998132045a1c0c1df03b60e02216c305022d0b2608b811f017a137426141a987e62a22063c30f023903160d491d711e623bc4ec80c517120b245c185fd0ab23c0c2738de7018e2b5403a8fcf237e062409681390a7205847b4802508ee0efe5c284f31791031e8eb81a913b215641648b830bfa031c5b086a502b203145c4854309f21b042c88fd1072620ac3e787a508ea11dc7998b85164613cc26c8f8a859306a40638b61018a2e248eb89d900ee157427a86110b0612846f382c923a22b52164c6c1207e1cd4308857509ea475c0d489d90aba01dc0638b610d4a05640628b890a8613e42c883930bfe3d643e7882b08ea1e9424f84731e6600fc01d8b23077e046408f82cb05921c82063c1a9018a2e248eb89d90ab247645c18fdf22323afa062d1d70352276447688f10b223a4c26e84f509e62e0c5c28a390a8e17f423b84a90b1210b45b081590d4a3a7434286cf105620b441987e30ff61f6c7478fd5098613ec27e8461090618ec31c80c5018e118a74ecb610d4a17f42a385531d3a13540a1845d235e120c748ce911e1d10b60d491d713b23a4c2798b8509ea2e0c26e858b0d82460c2a98f2f220a1aec5a28ad5073a1b5c3f3917b1faa2c8c31b842d1fce0f5a250c07709ea150c27c85590b22056435284a123be17e47fa51d1a37e47428efc0770d9e17e48eecf270a72411a242c47709be12127fec58b0a9a050c7fe9144a3b717f48cdc4a9233547660b18f269feb3fd4415845d0ff611d424f4f3382b2100479945db8bb6176404351d7835206ec51c4da989c611dc0648da888c7118c39d51d58a960e5435287ce8a171fbc285500f861e0f726d4c3fb0c82403a313c627189a0a0c1448da888fb) (ReplayFast.packedGroup 6 0x297a37bc6851fed0e4e391821307262bd450a858912a63dfc37b858b0e4240fc27987230e4213744168b0315f22bfc22f8541247620c4342919e8def28543918f7f0b161c8481f84f30d9b26ac5818af915d22bfa1c9c72910590c1e254880123fd027e380882d013e497c57a425b8396285204fc09f12a6412452f8213837a285204fc701105a1c8c81f908315f22c0c22f8213135615647a18575013e183c35c831300ea3f2c0b7875c813f1c8c81f908304b23d0c2ba8559013e1c044168e130fae0c4c03a8fcb02de096a12cd2711f3e0602109d04924e5027e380882d160e1c8c8418b03125a412436386cd14be027c109859b0b3e15d42c18a152262063c5778395072605644d58aa506260c1c27b8aeb129201ec20081ad03023ce43b64213813e254429785310ab226ac1ca83a715de2a94898841723720dfc37b82130ca1027e8248a5f0e46027c57791310aea3d0c928409f92a2412452f86c70d961c04416872321062c0c496839507120e4c4d58aa50ab23d0c3468313142a15c42b985770b06137426784cb09de02dc57c845f245a3dd4890853d00b23a540ae816104b2027c72281bd004a46fc4a549518d961c8c8418b031ed22bbc1ca839313562a947a1868d0aea137438c853b1ef61f3c918812d00b23b3c57c492d8e4627cc380882d125a254457e8701105a412452e872308a20f7c2088417141a2bc24a8c701105a24b48248a5d0e46114420b89a713521a344a88a12925b28248248a5f0e46114420b8aef072a26ac3468a1509e624b2504ca0915d6412452f872315fe11441ef8411082e2bcc506caef0326282e0ac876e94131c8c86d49f3a1b62baa4f8c4f30d1926b693489a8934f49841ca81bb141125462798950905b20b450a49a59d563fea4c3c1ff071636123f8c54108be137c23b87f0905b20b44c38b0912a62bd43919253207e3a8c92c4987905a072c57a482d9bf220b45848723209224844bfca1514be24b60de895292431c8486e8f430aea3f342d1841b0d721abc86b9083207e13cc30686511f9e16ec1ae869c905b37e434285570e461c842cd8575105a1abc76390490b4644c437383df08362bac496897f130e26940c7876f134e13cc490492d8bf21c8c841925d13e2282c4f98a1103261dbc50784ef09e62834496805d243520b639185570b36160c8418df90d0a285c4d68b050a8a20b43f787e324da1c8c8418b05026215142ab859b0b061c8481f84f315f62c0479f92649bf31c8c7f686e1142e17e46fc860715f63cdc4d692658e461c848418b05026240a4574805d160213cc4aa4f379fda1c8c3708df90c0e2bec8418721160a137491d4df99fda1c8c2ab86e30d621b842fc8a171e6e2a946fc8b0524ca3fe43908189025a137402c849b1d9e2bea932cb050e4626b439084dd24ca2bec27a926c9bf3206c26a85d5092618326dfcdbf089237e23dbc6ab0dde3d743db870c8317062c1e650ad849e42b293dc40d08a149e669f833f1b2149de20990b0a33b104c228426b84d60f3235ec5b50d7a0cce199837a9f6300c47d8434f8d160e241a746c58fce1b148ce51518626454211dcd9704763612324c6af0c9149d62ba917aa4e7497450a5271807e11b2937c1c712a549b60e38954a4d72bbc1fc8af2934b26940ac8986a4d306ec52e5267838e25d2932c05f02623b3a931c1bd12e925460de8950a437161490d4921837a24823adc75b02f5494692889aaa4c306ec509525f8e562c1a92ec1bb14bd496e321907ea4b326ac92bcaf50392285292ac7231e85494e0df8a5ea4a306ec50a491b8152246a927c0a7015224ca0fdc35b03f5246e053891aa35f46bc0d8524d80ea39ca745cfd31d1540060af91bf246206240c284f700ca04e480052478e56031283fd2471d5d0106020907e9f6b3f042bf8fb4a49703648184eb18d66157c7538eb10dc50b2623b84a905923a027c9c6431f2549263778b409d8715647614425884a3ae2286c1310a19491e3f787e31fa93ebe39686af1f5d491606c80cd20ca20a408b520d9e2210a437c853b241a06d2021c145008501fe017807f002602ca921c5570e66167a920c6af0e5a3eca7bfc7331efd48fe2af87eaa47b06047bd849b06dd48ee37091e70bf248b20c3c30b08a101be0378186a4730ff44218f1d1c1d48de2e985eb0c1947e60af8edb23f23c8a8f8c33506c13b16325871c8c93106c2af86488dbf175436f4a53899e194a1fdca5307f60ff452d4a5394a6101c56745df82be47c22a7c5df0a9d168e3578ec48413077c0ed837683af0014001836703ae168c10452358e4e1a8c385449987e2190c39386a309311c862ab859e8af710c407387210af615fc26d853903710eb619e83aca4671a2c7de4fa98d66157c75386e30ba63ea2918c07b1d1148be0ae81391dc948b67bd87cf025a0164767522b8d160e7c7de4f738bfe3dca7a2c4e51e8948a65308a74a44f077c0ee83cca44b17f45b2522382be06c2910c96b05e22c8253bc7c7088d298e62f80ff17cd298654e868b15310f961f28a6314ee0f8c5304a6387c20fa4531521f81f603dc5d948238d7614f21f5c16110450f961f283eaa03f022407b87498516172c3a44d49850635227fac977203e25d26f3cde71715013e247804f08fd0b7e0ed81dd05bd2eee5dd80ff18093b5e7fa8b2c9d3b)))) (q (q (ReplayFast.packedGroup 6 0x43a442288091dea2c640aa8395151211e48f08f0f155e17e40fe9151164d0c1e183841913690c1e43b830702be105420e855922e2231a43bc30702be3c9c20784150832107446288a7115222b445c87251d92211440485591fa23f2c44b43078832057c7938877115a22d428384d7060e22c243bc15f1dca04b44518f27116a103c20c841d247e22bc43b84d7115622ca451c8b50a0e057c45188a50abe3b940c4806915d6008c0a648a5881e106458e841508322c6445188a5083222ec46348a59146106457888a5118d2bc645a834f15e1228e45a840f082a106420e88c5114e22a44518af91172150c5794af98042003c45a850702be05347724af38e4a3b2478c8fc8916b057c793841d083210540af855915e6135c0c48061118e16e42e188b508fe3a342a886be95e722dc2a89170860f106418388b7116a231a183c58d02be103c20c841d09f22bc42c38ff9025a22ac46388c511521bbc18348c782be15640c491f908961a32455c58709f2163445588c721a60c1e0c8830695e3106450e42e181b23df4829904b06162bbc2bc81970a6214ec23285b30be609cc1704aef81b23df4829830b05b60b8c0cb8f0495db15dc7bf4aeba3f6490a195c2550656097252fc15f2499285e1fc86ab0f5a3b2250ac8470fd23f52508c065027200947e98efa941f17f45ae437588ee138c31e907306e928360978587245526ae23b900293531b5c3f34955844a372a4a9c42b0bbd228627684bf87e2482a12dc4bf15de228452f8ecb15e6096c4d5809f042628540e481c715ea254c7df904901b6492c05e8b0915fe2bac377894b88ee0ff42718f929143096c92844bf84b626ac25f92728f5b1eb444f44bf84b626ac0aa84bf160e1a944508953038e2852450c4d715fe163425f8b070426151c12d89ab013e1464584904924ad227e0aa831b1dc520960a185168d87424c194921284b71b0c4a9882504b62bd2412ca150426255457684811ffa2c0c22f825912a613b425f8b070bfa1564450889f014a02dc63b8c750c1e06f48008a5e8d8712fc58382130a8e12042ac88a1113e027c50a882515ea25545768ffd04b21fac58185fd09ce297c27c845f1e06252c2cf8e1709e61b0c87d8afe9297252c1098a15104a2bd4240895515da3ff4581845f09ce12fc58385fd04b21564450889f013e1cc42c98b091c7e457c3078aff1f960c4c8df807502ba034408e494b942a209457a84bf160e1564109809f1e861664398894a92ab28544aa8953066e06f452f89a7a1e20f6a4aac4bf160e1564109809f1e162c0c74991e9129713cc584915f15fd209604f81bf14be12fc2ac821309ae2c1c57f882522be2c22412c1bf14be135c57f84bf160e084c04f84c715d61b36218850b81b24742263c47709be0bbc320917d104a3a5a25fc4bf12a628544aa89a6897f2854109855709ce120436088a1113e027c2c4894b15ea1ccc25f85510b3e150422f84f315fe1b3449091fb24762c2452f8685098e142a4a5c2130902027c0df81c914be26ac26b8ea315fe2c2431e883112961fa424b884715de1c243778ecb15e525564a986c11142227c04f81c70396084c4d58af50902057c751873324863dfc25f85510bbe2c242bb8259083206c45758a5308be254631f8e4c9297252c1f38af2929f3b643f1863d09ca43aa4a5c3df1f5e2c244a5873315ea0fcc1f68a5f1d962bba4a5c3df1f5e2c242ab894f129640fc841859f15d6285427984070d9a3ae452f494f92a6027c109908309022c0c05b8a1508be029463e894d9fde11ac2ea86e092970f7c7d78b091efa297c1f98af506161ccc228482d80f639ca109caf9105a252c1098af504b6084c57a894d037e28524a6c21314be39d475c92171d9610941ef80bd15d63dc457a82ef013e25544a686ab0c7e3e8c6c78847129e1e4427782c10d1a07fc39a8e531549084e8788a5f08e6084c4a9494b95f220b44a5895092ff02940d2494b9296285225dc7d90975252e4bf89a908e602dc4a58af293e71a1428a494b93e63a4c26e858b21ea141c0c8809f0b122c2457f84bf0b1e1bbc254863d12960dd24f9c191037a027c4f985891612227c4508aff1606297c2c786ef095213e48a1880315de21247644a0989361b824f9c4ef21ea1a342bb80a509d6297c81e8f5f15d611341788c5a88e73de423949a993523de44a949a992a611ce2ac84f500ee11ca4bfc731209240fc4bf49a7837a297a4a8caf9105a28544a88af50396254a4a8c6110aee01dc81f8af512a228540df89a70e5a3dc452e49a78e6a3e1452f815f036606c406c843492a3027c0628f7114bd252e87e8949a30e210a490c7330ab224847a6482d935620b492b492d806e3bac0a4482d95f228544169049161226ac937903f0c2213d426b87330aee2bfc5838ee120a6138431e8aef0ca60e5470e482d942a49744d544bf960e1544581439389ee490a04fc09f07262c22164c48500b20b221c9c725072612fc583476d8d56100c7cc44bf905a12fc3948af48ebb05ac3598fa4897f1c8c2ab859b0aee3b8492184dd142a20b444f88a115de1aac25f91fb02be43c42ef895303620624579926b0832029405e80590dde2bac178863f0eab04143868ed90ea912fe9218a15135612fc57f84f324dd12fe4d587232106285425f86cd09ea49ba1c9cb070726) (q (ReplayFast.packedGroup 6 0x163422f907f15ee068425b407d80fa22c472288a911e520162138fae8bf718f4394870a8957029c63f407d80fa17ec40284590956072c43d44ab900a12ac0e58862900b116442884ab109a0724427407d8bf6244443088052092116403e888711ce071c878887480fb1164481863d11ca16bc2de862f248613dc008801f016616dc824864d0e6600648788eff0ab60f4403e90e1190a03fc5fd480590fa215422c88dd0956071c43645fb922221ac22c85fb100a23d492088dc900b412448c45fb88b2240c2de85b70e0219342fd8f7d11c917ee270863d118623942ab85fb100a13d492188f2900b236422b840311fa419c375880511e6162c207890708be38c2435c91108b2240c43585570bf623947be88d91156155c2fd83ed0d561c0421f8e65017a22d46c7486b922211644818919115a22cc435872d104a40fc43d88e115d2237a459c9111efa22ca198c601103d099e13384270df2170401183d306610ee635783b891ab0c2c93d48b38d5e41ec774489783324162255c01f0032485c21280ec86630cc41e6445989561164488449d8dde3eaa22cc4590956225c24e88850e4a21cc46d8918893b1c8c2ac8f43093a22ca44bc897120e225c25588d508ae0044011856d09aa0d740a348dba09242f246ac7df120d225e44b85871109225e22c84f912061634442819111aa246444b8fab108612a43ff48d5a09222ca45ec41d1ebd12762bb8f151dc222f2154cdcf0552366a22cc4ab08b21274479886103962212463c1cb12e922be39488ae91830c3c1ec4459895623cc48188c108b222ae44281c910e514060aa91d488b322ac48888fd0bfa138c22c85010ab243240088023003e006444288d9071e06fc5ae9103118610c40e591d101b22182460c8f30956240c46088f9122a1ca4462d06d115d2306479872b0b7a16dc32684ab22de240c22b8735118223fc2fe8e4721064262460c72b0c7a39642fe88fc917b057c8b848ab8e562442431c8ab10c522ee06c9222916f15b481984d48cb3064c6d443438cb2343419e8341068521fe6628cc706ce32c2255c4ab10fe23ca446d23d0d1921fe43f85570e661a347a18577111a22ce0088023003e00647229102911b007c00c8f5f02be3f1c20c81b1021a03b243fc5570956240c0088023003e006445988f30e66209443988bb111a21fc92190490bf6137444b89091efe23542bb81c712ea40fc82988f720ce22da45dc8b30022008c00f80192206240c25588f3110a155c82488970bf612a42c6819115ee210c48c88d90c7a0fe4355870c916712ac722886d037621f2255c4ab116222a60df8884895722a425588b2912f1bbc48c44ab87ce0f8444b86af115a12ac43448b3915221cc459890291730e2c3ea48b3915a22d486588b311b122d639489189167057c459888503962184793849711f922ce45689189163008c0088019003e440a457c3e70e1122b60af90e29157073442747098dde18f438448a98392221244bc8db02d60942440c1c91101209622b8011004615b426a8693028d094635982508957155c25544b1896206923c2c6930f0920160cc8fe89003004401190ed079e05323efc58b21b11e162a988248cb33434670833b067e35c2128c5571b6d07e612881f88c270ff469045fb8d6612ae0b58db688f32e1c3208b2488ab0f5404f43b3a0ca02d21b8c3d10c610c1e01e835903e5081e744855d1ecd031e03c80c683f70a440fd4047882a106420e83df115219643ef8801166a40dc46088bd16321c947c3884510120c1c596854315122abc0238f6f1369011e3928f87108a20242a18a8909f23bd442388430dde163c0aa8395168611e48f083710ffa1a2434385fb008e081c3c08785100a18a422a84ab0c72184c1d98af6860f0f7c3ef84191002107459a8725082a2c6418389590d823a4c84184ef089a194c59588970c7a441c4da839501fa373a44bce930aaa057c7e38877091e12548a38eb29003196420c8b268fbf10643ef8b310aa22cb23efc41d083222a432c8b35082a0f7c27c8b190d562cc4377858f0e663dfc3908a1d0b062c9c2778191165618f425491fc8977200425d46598832107459a889711521bbc4558307082a10641ef872516321aac4ac8b3109da155c50e845f038e029445789b50fde1fd40af8ee51db21f7c0c4812d0e1a12e402c86591d9d225e20a8419163222b4183841902e2225c4ac48ad91523b244218e871156106445689b4915f26d40af8b311dca04b475748ad82be3abc0968ff8915722ac20c8b2c9157106420e8b3521061c8c2a8858b1152105420c83df0dde2c6459886ab1d92151c2fe8845094220241c483950d9e2c444f989b49153103c20c8b1c8eb715043ad8eae9147228c49f4487829a0024243448588ee117c25484851ea6130a453c7df096d228e4518994914b0d6c89448a3838e27e244bca1d038e26d243bc1431e591cde0a18ecc8a570d6452290bf178a068c5da42c98b1a0b22183c419083a0c1c59a42c989be11dc27c858508be1cdc3fd852b0fb61f443f482c8860f21dc391858f060e105420c84d7210640fc58c8b2b165a2c9c0aa86ab09f215142c2847708be1cdc743850d143921de2078419163a0c1c20c887709ae15443998b2d143a40fc5958ae9164d21de3778307082a106443b8419166121de1ef86a30a96) (ReplayFast.packedGroup 6 0x4864294833f1985022665c85af1969011607b8089008a02ac065874f0e89000e00283d100020a3c1ea829705220a5413b80f91a7a000c61b40f9826e069c21f81d1184e32740808029034603e43a58773039e05dc69f41d1826e07440b281b702d60cb411281b702d6057c01681d3034626040bb8d99203e32b20e9cc3b187a30e40bb83651371074609b82d3082a112c070865504ae006c0cb832d03620894298853b02be1b9c59f800703a230ec62186cb20d107460d18a24800f00b46d28c491966068c80f400580020a3c1ea829707a20a4414a8277000e33940028cd0800f04dc21f800705a6011c20a844b01c2195400d832d03a60ab46478c97193632540e88c9883a7335467d8cfd1a16340c0e8c36706720792003c1d3026e069c21f8165036a06dc0cb816b0caa0cb415381d1183233546828c9319fe33ec01585cb01ee0224022836b01961d443a987790e721ef40f5820b08120c742d2800683a310fc0e88cdb182a323c66b8101011201141b580cb0ea21ce4101822b19b1074611181d1183a306c5ff81e386d603f4022879506010746111810100560c043cc877903ce48642d08204826f0b5485040e18bd20b4c20e8816800b000414b83d1052a09dc21f8c1719da040401585cb19ce08dc0f387770cd219ac3cb8ceb19e20c042f4844b054e33a432a866f056203846484001851e0f5414b8291052a00040f1800519de19746764005852a0a4414b83d5051e00040f180051a8619746a24005852a00146238295052e19746224005851e0f5414b8101034600146d18137125e074420e8047144e0ad43218a23195d07466d18d9f056615ea09bc3451b3100160d183d507a20a440028415144a0d2c1a2822522ae3672002c1a3020200b414783d507a20a4413b81650a2e0cb411281d1144215ec3a48a1f0ef600141fa87591b2605dc09b4225868a49e20f1cd3d186e3394001c1a319ca36141a28a2480030a3c1ea829707a20a5413b80030556000420e80470832105422581e31a16341c32d8d0483c710fc0f182bd057609940d18c5f18aa30140e8822502ee025c3bd82750f6616ec1d4832f06ce314a15dc33f06960d146dc91571ba1099631f8a2683c731846e781a3068a05dc761898080030aac001828f07aa0f4414a81650002318468381a31bae145c6e7834506d2287a000c1650556000c14783d5052e0f44148829504ee10fc28b832d0a7e000462b8dc51b76068c1a2826480030aec0f18c55068a0da4112817700020ea20f1c1a303c61dd43c186331b7216be1b5833f143d078e0f182251b9a36e419f81d083c700b40f192191ac514fe67f8cfd183233ec319822500560ce43c0877703c50aae001828f07aa0f4414882951ab630ac66a81a3055605946aa8d5306d2145c1968df3143d145e0b5916285570a3c1ea83d10522011c20c8415057a354c64f809704ea16ec1978d511be60992001c28f07aa0a5c1e88291052a09dc00182a7055a0aac15785171aee35f4225866b1b01145e1ea829707a20a4414a8277034e10fc111853f082a112c28b832d065e006c89c451783ae32146988e231ac638040d1826586ce287a0ebc2230b96075c6118c6f18ce00b41a2836702ee079c13283a883af088c01592190eea1df43c1875f0e9a19ac7018d131c4e34e40eb85168a7f31cc6908cc91c72040490c81a30ef61dcc0e7866d02ea38d45fc8349821a24d2001c43f008e05941a480030a7e32146988101034615ec1a28e228a7f088c21f853f02021dfc90c453f8b96088c21f8c2318e600b40f3877b0f6631bc1a2836902ee0ea2001c22302ca179c29f80030cba08161118d1f1842040484d83010b9e1e6469987391c4208141b58d0e8007088c01681e303ce0d142e58c6d02020c043cc87970e721d1c85280030a2d14fe2f387750eee1e0c3cb820506020d8c080865d065a31941b58c708693011c0d3853f0692197466e8c330202068c2bdca19125e0364171453f887e337c61a81010a7e0c041158d6e8a7f04040d1843f0f361dcc0e781771add0d261a4865d19b90d2632e8d6d1ac60d247108d7e8a2f068c756445993f607fc50f44578c9615ea0dcc64b02be10c4073857b037214dc7c7444580da0332221c55f1f8d099e0a6802502c2205203ed25501890046008888500fa06fc479407d9c8a004622c88951d962144008887310c2071c442401184ce240c03e889510a214fc29d8f7d20f63ba486888f30d8200442e080230b5e145c34b8149079e437c2218e2510d20e244324443a1be38940bb8d3684cf01f4428886304ce21ac21f86c10e6a115c00885c1004616bc841814908861a5c8884443910221ba133c8950a7e14ec0cc85bd0b6e16bc2148fe7036a1944317826705964384220c443088211146ea44439b9a110c704486b8e4e246229fc8951e2214fa431c3a5071e21a229fc8950a7e3bf4479453f80fa1b0444a91710a9a155429f8851120643fc73483df0b1a21cc48388d9118640dc47e891909f2055432184770ffa211491a4851912a01f4360815f08b2218c2ac885090c7225473a845988b223921bac7e7108a0dd2289c6a502aa1fea1afc08706be144a28bcefd0a620f3c22b80110046051c8b9851690a33b2c8b8484f8c860fc438544b7896e3ba2426cfb3096f14ec78841a19faa1f943ed85890952))) (q (q (ReplayFast.packedGroup 6 0x274437585750e623da44e68f1f22f627aa1b7c36f0e1e0b0c2ba83ab1e8627621d5c5750dd618dc387836f1e8641244c981bd0b3a420c7c0892909ba13cc4f389db034227821d4c1bb150d0dbe387836f0e2e1be41b283d686df1c3c37c85750b360f5c779836b838e06ec49e433585862d1419a904914e90cd6512833505862d141b3c73122350d96228831107b50d2e0de895e866b06ec4df431d8bea0152171c6af0aae3fb416cc5d30dcd0b562a683aa85a706fc54342d18392264a161c6f90c390af690489f68577107c76a42b589e640aa159c2d123dd0ac616691ee8557175437442978ae2166a148c25701c62a92125c24b21610a1608a81110549099624a8f9e8493189c626827b1b65091e3138dcc848b0914142828904f63532122c23f186609e4628423f84fa0a1c614423b9d42153c043423589ce40ba119c1bd153108c61d1838f14a108be2d485ab0c9d08b65c1845f171103a600a801b01d108ae5a7845f169108a658980bf1f11089e2358fef0dbd03e639280f881c311dc07042258e4a1272111c5850fe108861fc87b6841710fc92342058a8a1432101c54d179107ee3948fa283ef1cb42d141f588b6004204ec09d234107ce04e862483e30b3474d85b3213907ae26f8fc483d3163c28c41e7a20a47020f2c7250a35078e392915e83af150c28741d3884639fa0e8c5432041073e2708fda82371c9487e40f989c23e0a07bc4e1221503862a085ec81af1c9488340cb8b0a404a048c58b2325015610f80551d5501162f7824f24ee28ca020c6b10bde0dba016c02f016900a637d8502804f10d4023843c800b0b6484f400393d6071c523400180520884000802701ee038c0028007005a09b4009800b01223b6c0af8002805b1064577400781b247ba002c027005203dc071811b04420004002844b003e09cc2d585b30e66182a002c0e304421144023841901c2035c8f7826d032e02440d8800502be00b4902809f044e2ef400382ad17d9009e08d8029044200040fb8ea51d3203e420c801f003209cc013803303e2186c02080cb089e0112065c5b3044211440e781d10195010680d804083a31cbc30540cb8b660d441bb82211d32073c1108ea50c1a182c24086c1019607440e981e303ae33f41188bc283c737441188bea83af19e40f182311b9a075c6e341e397ce2f8c0ebc5c908a5074e6dc823117b907461108ea5045608b42958bf717e22fbc5e285091455032e0e981d1048636646738d911b2a36742e480ca83a32f645ea8bd103a22efa0e9cd8719ca360c6c681d18b9a032a0e7c1cf03a20924122824317ad07460e78bd31b0a091c6cb41cf839e0744116822f17e507460e78bdf046a372a0e7c22b046608c45f240e3839e038c8f1822b0466355a0e7c1cf047608dc11f8d88839f34fc69e82451a81038e111822912a900660ee8165003e4314136801901c64182090c5810a6a06ca08dc001066e0f6a00fc1dd0016007c04b906081f307d40f985ab001609ca07bc001089e11240228073a3de09b40cb81b4808b0b0c81a4029800200a402291ef0586025c0b280e3218a09cc2d585b301ee0f6c228873303de01cc8b440f78002011401491ef01ce004406c81dd0bbe25144d081c71409032e33c8452815744b48f840898aba01c40c14045805200040da85770af215fc0cb8e6f04da0b8c22790348053000421f8449008e106420a844b01ae09bc8f7826d1bea16ec005801b032e024419a81b102be00a400281fb008a0224055809f0196369c15a8cb281970abc1568ccc808b032c0228d8a8197032c6d182b5195d032e15782ad199502ae044828901560abc1568c108157311c15a8c02811301146728c371b0a068c0bb8984808b022415e8dcf1a0e37b46e080451bd502266498cbf196e32d465e804582ee04841b386c7075900a6014802d805a0a1c1458c3718c20af4602402d805a362c6f282bd197500b61428c45055e3212014c09f1a26001c0148de9055e3972014cd130b9600a46858ded197e00b40f44007800e33c2014c2af03ad001600280450052027c6a382af1b01011669e8d5b057a327a014c289184e0abc61a40059ab2350c1568ca88007046c85b81168003077414883d107aa0a3c0008637026e0014001808900521954009800b0036007c0cb8811065a41840d883df083a011c22580e10a6214ec0af82570dce01140558ab915ca2b0c50187b7159502ae05582ad194632ac3658ca68157357c6a986cb1aad01160ff91e302ee08ac6f989b880530a3c1ea83d105220a5413b81dd034e10fc1538269083240c40b280ab005230ac1158c2e805300a40d18045193e08ac65140ab865a02ac01481a3008a327c6528ca102020dac43c893113fa417c08b40ab986230ac61681e318010226001800507a2000414783d5052e0a4414a8277026e10fc04482d3008e105422580e10caa095c00d832d0156068c22c833f068a0aec1568cc0815702ac6038c091826303419f908a81570ab42528c53057631748458c62811300b409b81dd034e10fc0b281b5036e15dc0cb853102be05ac32a832d054e022405580cb18ae314c1b5833f1372232450f8175026241845d988291675032e11180fd06021e643bc873903ce16848f240ab9816301c1b5833f137205dc6044089805a068c02280890446040418087990ef2) (ReplayFast.packedGroup 6 0x1b5c3b287e703aa2e8c23b8e97210a190412d8b3503760c445508047248907562fe839f0a9641541ba81d522b22da4595924b152905ce5c08b7516f21a8c2a385fd06ea078c23b81e90f961b5c0b989d08bdf153489b85db0a3517b65258a3d146a153e07c8a40893b15642a74367893a0d9c4c145eb8036421a05cc009002602e22f3c1330eb517562c28f1a803b007486145af8b1a460200dc01b0b5d14ce2998cd48ba702bc08b45cd801e00840a645cb826a3cec2e4ce8321090116022837c82ff05fc8f690d4833f04d42c3819f1e7517062fe8f248a2f3f4c830447da4960b8406c847c890f083428b441d82c620e4106916306fe04a47bd428b883a121a141c4e708be12e2047c08f02ea05dc5ed408f978205e467a402d805e00b40474245848a0a2a13ec19104f5026e13691ef013606c213dc6ef04c20ff4304900c8493092413d82831a09092660c827d1841091e1248246851709fc140c28105163522140cc2b0502312a2dec5bd161a0fe458545bd87fa100c59b4487890e35522d7c00d017114ce1a1827d19b90cee689833b19c50d162fa85eb01c50cfe299834519fa0cfc6dc4345868a0ce467d45339aa637cc66a44879baa0a046d5444d8016358220ec41d1aea09e46da441d84fa352a143cdc51c120a1c6b4424d849a3c1a1fdc55f1e110d1e1408d04868733dc679828719a50cce67e8d1904fa33d2065c4a901950cbe23591df20750cb635d816b06fe0c367da8005036d0a660a181808487030c54041b38bfa2b62074c3d5061a0c44074824314b103a6074844d06060c44186908303661a347a1815f0ab215dc7fc81b10312049c018804909de02020d9c0e9081e0c4418689450366266c0e389fe83670c3418880e9082a10740d98945008e0f7c14c897d1346266415bc63f04410a660e389fd140e1aac31f86ef0f5a1c320d9c30d1575059e40e867281d3113c1818311061a0b941e8829901d206cc2e0832d02ce16dc15b8ae70e4a2b8a0b3c1670f5d0ade6e98d7906660d1c1a28e3d056e3492196c94113f606f452741b39576420c34d81b3090e2b8a0d9d08302ca1694196814b068503a6181830d036603a455741b38d66420c2ab90150586443a074c30d06220c0c1e883fb0afa0a642e4852f0a7614cc3568219065e06cc2d790830e4203a40a585bd149e265c0dd89fa8b7b16f41a1822f0d3903a62d78ff9031200c40a6801501d2020427786530b962aac6fd41b395da06ca2e4c30d06220c0c1e883fb0afa0a642e685d30b922b9a2e9c72114a640d22e4c165065a17222e6c30d06220c0c1e883fb0afa0a6484185570dce1b8c2e9869d0b6a16ec5e791570b9216ba2e5c9411566293c31f80bf10fd172655d85bd8c7e37ea2d7c947140e06f452d43fb8afa16f42d786b30b820fec0b3871a8b8305940b581b70a2e1af474d45bd955216f455391b1114516f61fc857d156116de1fd8a4c8b5f16bc1fe83f5158d16be55e8403159d16967af857f8aee3d0a2bec6af01921c6a121c945037a281211ec72d01921ae211cc239047a090c6ab42399b9608e46b5457b8b3216742ab87348a1b057c7778f5e890f2aec5028acd14b22b141a7815907122b7c3d381bf0376162c5738ad5075a268201bc03720161e2429f4365865e455c34091e6824f47dc243402787de049c013836508670fbc03a85591f960c4c7e7816102ba00f419543658ab20fbc09380751f8e10ca093c5a30afe0fbc03a8559024e0d947e58b1d0af611447e7815102c21c8c1958359166a3d5c58c86ef1d92211477a8b11064244340c98a6886cb0fbc2d1812706ca3f3c03a857f1ce60584195835907ad0d96591836514d206fc50d4365964629ac2be8b34824f15fc1f780750ab2049c7e7818902c20d64195412783ee168c093873106c9049e53581270a1a0312093ca1b037e2c8204ac579024e398404a81168b4701d42d0c5591f8d15fe18988c0807b00f48f48359029915ee3998921004e11422aec009062607bc195454f82be060a2a2c0471ebd14fe37c83cc84ff09146ac8dad04fe317a138c9a506f9067613881f304de06742c0452b8a32393c1d0838b139514a6294852b1b860ce46ae452b868e0cf46a845299ba2354c1a08db885d70e5c17584468a37135441e91948a3314644ce8e4f133d146628c8abf072a2b4a28cc38d1c9e2b0a287c4cf09ed1436598872b1645140e15282908667374c6bc83391bf9059e37a86f90d76059c7b485f3043600540b68332894b153483543b19a4633e41d88d10867735cc19d8d66893b04d409789d488d7002c7d0445b837a25aa1b7d11d22910d9e0998a3685b30e7c099868b1a350b0e16c8f0881930d9c064836f130a1be41618a390e6241241b2845993ee0cd60e0893481930d9c1b789850df228d41618a39066a15d43888417083610745178a1d13ee49d452387ab038203242ce8935087b13cc520436f8aea3d0c1b382c30e6228e21b3c57f06de0d9c45e86f907ad0d9e1b785751e860dbc161843d06ce15d43968b8b00fa114e0de896c887b15d454683ad8e623d0a1d5c5d50ba6021a1b7c43d06de1cc47b483ad07560cd42ba917b23d2052c34d8453073e0e1c5b74453825e06ec5308d1a887b0eb41d582c3081306ec54643ad8df241241eb43ab86de0cd416189d9075641244c943ab8df2)) (q (ReplayFast.packedGroup 6 0x3f4c0db408b87120c6c7898321076e0db42b486f30a4e022c261426f974a2e447e88ade84af01dc79a42418f6a3c4a11dc6ef174d08e61fa8e0e846f3af441d41e187da0fc458a41b38af226920b9c615054904f620581631daa1b0a04ccb6b08022cb204ac0e70021024617c80a318a9021e2718a0e81071564030cfdf101e00c4876405f80ea3f1a025c4e3074e3a4402f400d8bfe0032003cf790a9a162c0258007007f051c22e4007a106113c003400d83662b8a003cf790aa2162c025854d007e020c005882920ca045c003858b001a0f441ea85ef22760a941668274801b183c31881f1048a2a943eb823917ca2fcc11b8bcc800f162c2a680831052419408b800d007e3de42a8804b0c1e018474984f323d2420c27f844b012218c41488245013a001c1e783c7010d001e006800b0c46001c8464091a106112c8f4855107a20f54710808786ee183c2a684ff1fe219ec23282411575020e7bc9145007e08ec2c58e9309e6154427f8083010e44ec1a240879ef245141ae803e81073a4c27991e90b1616ac01f86950bb216b47bc91450476024201fc58b23d207d474984f30a9a3de427f9195010e146c01f85ab0b62020c09e8173079e453c0f080950b0212bc730809883c3105406641738a9a020c8f48f790a3616a42d685510096183c27f86bf08ca090402591e915ce47a4025855115c644bc7bc823b1d2613cc8418723158a2b7456c860b134104f62a6858b1ef2146c2ed85ad0b56021c8ca803f04763a4c27991e9012313fc19786ff07a2096c77683cb0489020e74984f323d2162c7bc851b0b5216ac2a685b10b5a021c8ca803f009608ec0fa85512122020c2458e8d0026005435f84af101e41ac27f83cf229e4232025c58b23d207d474984f30aa215347bc84ff062645ac048814702e607848ca851b027a16a42d585ad07560974088905f00960f3c80283d50c6209bc122825a80970c4c12b91f308d2012c0cb905283c3051c34a846f1cd505ce048856d06ba13520a3cea106bd02467bc858b0aa20c4c11d8e9309e6153427f809102e6451419881471ef215342c58061062615440488173228a17bc11d8e9309e613fc0f0900708d6477c1b783d1050a02743ce827486df162c2a885ef21060f6c12d90750c35051e7bc854d0b160c4c2a8809102e6451411d91e91d2613cc27f81e104ae0dbc2348125028d11a64d285f50d7d0dbe2a6858b02e6451427f85ad0b76146c1a2cfeb065d07867498f790a9a162c1898551012205cc8a2823b09e613fc0f0433184ba078675081e106dd0c065a48b4d24022cfa11dcf790aa201847fe8b511ef247a474984f300c23ff45aa8b4d0a9a078c5a44173a0fa3ee2048c58b0a9a3fcc1d5851a80c30cdc74984f321061c8c8f485511ef202445ca8ba9173e01844f5854902e62dbc35585ec82e715448f48ba91d2613cc5cf8f79172a20c43f4884721061c8c0b98a9d1d96492c5bf8fad166105ce2a88e9309ba3de45ca858b09e62e7c8f48ba910621f9c3e589eb00be2b8c18987e9108e17bc84187230a9a13fc0b985f903aa2dfc28e83d104ba096c10188290c5a14a20eac3ff0e1105ce8f4855117523a4c2798b9f21061c8c7bc8b9513d615240a981e90d521a9c26e88310fce1f2c02f87e3103a12a431e8477121e242c21f80f50ce219d4316862904b61e5c1e883010cb22dfa02fc54900be0cc2030c5510b1602448f48ba91d2613cc5cf8f79172a20c43f28763066e18242f781f521061c8c2a684ff23f62a749008b6f21da058c7ef9105148e04b411d881500c204548aa8ae3031e0d1407190850436096c13482848123162c7bc854d23d2420c3918e9309ba13cc0ea817307a202421e4ca4b154206ec4f7427f82822e8c3208b34828318fc85a40919ef2162c2a691e921061c8c74984dd09e607540b9814104b618b42a883370a3a162c7bc85ef23d207d474984f32106113c2c584ff01223bb413f83cb079202742c040918c12162c2b68091232a4514234827f22763fc41e4809d1e19186e30d9195040639aa30dc58b0a9a13fc294800d105239ac252460b8a8e17b60aa81e88a533bb40a391df04fe04a422583cb03160cba28ece9309e6162c2a68f7909fe3a8483e836f0ada078626a85bb0cfa0cba0a0c58b1ef215348f490830e463a4c26e84f303aa05cc2a8833703c23f3c18981410d1e428c1e8914a83c33a4c27991e90a9a3de40f08ae715ba078c56c41e19ef215342c5833708ba154430791e921061c8c74984dd09e607540b985ef0bfe0f4412d862d03c235ea22ed07d047644a428843758c5a3782112c14104cd07562c591e903ea3a4c27984dd21061c8c2a8854d1ef20ebc11281d50bd908962c583af1d2613cc8f48f790bda18442a691e921061c8c74984dd09e605cc0c882250c22153474991e921061c8c0fa84dd09e605cc7bf83370c12151c2fe8375174627bc2c491fb1542117434285290a3a20ac41987a51d1e1e8c40f8fe516e114a61ce838915ce44145b8445d895211dc19b8e9309ba15343089195010e146c22e8ea10b5a1f4c241914d0c5a1f4412d87e306223a5c32e852886eb17f42a38723234e0dd48fd80f913c118262d886990a350dd607c8a9483ab0cdc0b8907903220754112cb99171e163c377858902370894254894902350756097839f0322) (ReplayFast.packedGroup 6 0x2dec177872b07c6111c3df87c30f4a202439583e316d6055c56f408782b604f40f98015118e06fc1f780870e561cd454c903f09ae2b5c30786530ad23962043c55907de08ec11980868477433435d816307360e8c8898ab70fd6295a119cecb1531021e3958a99010e2dea0adc13d02b607cc0df84251531079618483d30c6211020adc1f3027a056c46381bf046608ec5418ac916ae1b3426b838b05f617fc5be8b77095213840f2423b8b1215640c8823b1532057c36680d90a1607d45b681b107be15dc0ca861104960e3c46990e484971cac22387bf0f863b6440482d71e1e2e4a11dc2e505f6295c44d88990d9a135c06c8f5b15c22b6c11ac4dd023508ce0df85a3150606fc2d18a7b071e1cac1198b6d066221144048e771e1e184454742338d9a2a62100c0ad1e65056e0f9813d002a231c2ac872b018a492c1f78a5707460bec2ff81631fbe3c9c547860f09ce372c08a8e1882af07fc28f8a88805706441f4831b1cce3c4c1a6880b06da0edc0ab815b0ac61bc437985cf0402098c0d2802b0e75046e377858f0235083621384f30c96136429b8fe683e700545c4419b8b1a1a941ca85fd09c63c3c23b882b0a021f8c2b2413d802a04f45c440879d82021a0a0c2ef0bfa118a09ec1c913cd021e92584d70c222cb45cd80871721005600a8a428133113c62f40298bfe0bb200ac23b013243c400a8ec700522a648138b6b031e0564119924309ba1ccc7638ba7047643c454c847309e623545c88141173640e45964029802a08ec09e8098802b08ec04c90f1002a00a40cd82330d36119411d809921e211cc54c8ba7174a2d3c8138b6b17221aac1c484e724023c3c5cd882b09e63b647028e1f2022103476b419b879e02620c5c60106e900a611d8099002a0f3c37c8411223e1cc42bb83d10e36114473c86b51ef6113472f82c50a7d005611d809921e2058c205820904c20f3c34d8029046a156487688011fbe1134018814d23da0054194819b06ee1ec42fa826b12ea02cc052820d22ca086c1258769049e0f441b882590bc61bf42e283cd03160b3c0f9859309b625bc2b48c80841b08ec04c83cf0d36200487685591fbe00c40a68329033647b40b1840b06ee17d41358975014a1134059801521e208341e890b30c621204109862d037a48a4643426b88160ddc2ac8fdf21da0f3c34d8029041247641f782590c1e42c41e88631060e178c37e826b0b8908d604c823b081643c42288ba704660b948ec830b165a2a645d28b91080e08d2130c3790131036e13082e7189502665bd80db12ea13ac052823b0132057c13787010dde0a342328907120a3dfc38f84430a1a15dc5b5805907be011c0d886ab0c7e0bc405e8754851b1c044ba80a50476057c146873324863dfc22185a50aee011c20c81b10c7e42045298c8a851b13ac14685590e02057c8b88905174a2dac1fc8ec9108e20842ef80470c7e0bc47b9902f15be48c45c8428d920e020a06dc28d0e0208ec04c80db06be119448389050aae2baa1afc907120a2dac82a8fdd169d0a3604c826fa0922e9a07cc0692379036e20a80db041200442ef40999532498c5bd809901f22a64377823b08e609bc921871f09e62e6c5968b910eda2daa137c55907fe1c042328b9109ce2cb45d2902f0bfa151c1af82e9234e2b7c12d8b4f03cf07b40f340f995320264377823b09860ffc23980f924861c7c2798b9b17222dac31e88310d56475a07cc30b0e0211941468ba51722448c07c884510122e6c5b584f3205601d4137428d8e021194876841307de04b4938860f174a0ffc377858f0b12448c56b884310922ebc71687630962200a11cc0a90c5a0984174828d0f161e343da87e10c5608e204cc099046708cc4ba4099875a2e9c11d84c30e621a3490784f315322cb404c8b6b14162e6a1d6c23b0ab2241c4828a99174e2dec3248591075a1cc420d8ba50aea44c438e871b0a4e2dac31b853b0d422e6c0ac83f7037a25d42398fcb1722183c56b8fd50a8e11dc5d790628a4f106c762445d80ee454a11dca4313ce499c11d845d112e02f476581992092135c82985ad0e66149c4f289e91392277c25789b28a4f08ec22e85ad0e661c8c824819909ae07d42078e6902a2182c2ba9227019a2e9c293806d0bd9149e2938b9a8c1708ec22e840f1cd214c444b8599021a17b2293cb910a92149a2f6c3cf07a20dc40a58bf50ba318b412d45ad881e39a429888970b3e06be08781ae8ad32e7431e863f165114a6277859e8a4f07a43518ba48a3b1064073903488d31ffc3f288430e090dce42188470ffe1fa48bb423b86e611744f38b7b209208ec0d3872308d23dfc2bb92671dc22dac8248ba709ae40fc8298b9b17221db4596437393ce117482483730e663dfc2bb8ee116f62dac5d38ec9108e1fa49339049174e135c81f905302822e6c7ea8b9086e71174824851d16f62e945b58ba7206e25a40aa83951d920fe42fc85ff0bfa211456f8b911dea0dcc0fe915124cd147622e9049082a3ca40e3897516f62e945d384d70c222e6c07c8b9089db1abc2e886168987063c0c88a82895f100c06b448b808e40d2234ca99209211965d28725174d117654c81bb13cd061e20d81868803011c8e84083882a0824041436fa4723eb21afc3fd05d90d16276914086632a6c53d43219da6432c91f427582ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6442ab843f10ba21844ac863f1f5a210c42381bf0ec63c743ff8791127a0ef41dd84a702be097c18c8ee50bbe3f1c09684350062069435980a106fa07f402682c1017a06c47428f008643072c4bd42eb8396259a169c2370126078413081cb00df25ec4b3885d10c201bc4b1895304ad01be1f3872910c221742ab8ec920aa212c4af87c9037e22e449e89451d9a057c739806f14210a3614683ea846f0b4c04981e1039608da0b3c4e50c7a253c0b3423792f60bac11b8ecb04ad08de4af872912c606fc1f68383127a10948e18959046e111a175c97b0e52095c095886110ba25ec2108425242e057c766896312b202f409f883b02b6211c4b987e915010aee0b182ba80af14f42fa805685a7024c13041e7838e25ea0d4c3e71639024e0f0850701260bac0d4816307de3b747c282711e4e04b402c81bf069906a60fa83210352101c0f382d3037e296453f872908cb3e3445c41e78abe10fc03a83d707b20c3c0f391f500c5101e0df8aa0864310fc26b8a5f020e0c84394838b03221bbc231840716d1118e37781911d92415442185af1699115e0af855f1f8e3b9403485cd1f2203348fd843501b23d6a1c5c72916f22b345ad863d05f60e2c1f686ab218e111a190c43f020e057c52f84d7034e2e8c57380d516aa138406c81b10aee18445cc82df8c0226aa08ac4f31c09041e0af84d703ea157c91f8fc70b72076c2df81070c9a39940d882df0aee04542bd427189ae057c2af86b306423b748498f710a0a04a413842eb81260bac0e481bf13a2264c0c886ef09ae2784203c3b5115d0ede84b83b58b5e210a175c1e1050707244f741d988563b7a049c1e1037e0ed42af80931d96058c76e8f85220a3c9c09680590699024e1da81bf0126035406e8a7f14d60fb4394883b1086212c74387c903b2081e45c8a5883b301d47e7812d1d5e2a4c27a8607040d03760fa843f09ae399475c8a5f017a01441ef810704fe1ca406e86ab16d22c6459f8ac515021f1c17540dd8e52363c3858b2b15ba2d3475e82ea81ab10fc5b88aa1166a135c7328a5f05de0fa45d1827f017a2b9c54081ff0fda1e4c1604093876a07d40df85071efa29fc550889107da1aac39480dd0126296406a8a75026a22e43df87c11db23a1c2fd870b1d5e2a5431b84f1152503567be81bf0a0e224439483ed0d5603740498a5907163df417d83ed0d561ca406e88b907a61efc3e0825b1db21f6c054862d0bf61c2c06a8283152a18dc26e8e7d1525024e03a83091f9e39cc0ae81170126421a06ec0bd01ba363c54a409387a61744049410794be157c91f8f711f8e16c42dc81d903ba16fc08581070c5e1834122850281ab0f4c12d8631015231b46e681131c35024e03a8e7302ba058429a830907a646fc0f2825b0c62009406a87891e660bdc049811d1bd20f142c98580876b06fc0e483b51d96264a1dac1bf0392264c4e689ef09ae3df41f686ab0e52194c13f89e1136a07ec24b84e105de211c42589db10421f2427a8daf1bbe096c18788b913410de657383ad17310d3652c83ad15250afe35981631f520dea0f0c43f03c20de41eb41e183c20d3415f83730ab243340b186bb222610bc2ef43ad8c0240a215fc2bf03c20db60e58976857f0afc391834d03c23d0c346857706e60ca62ac815f1df10afe0f08b6f039607844bb83b7075a0d342ac81e703c22b8c1c5834d080e115c73a84d7065222e43df87c10f1e1e9459881ff06da2dfc5cf81910c8216bc1da82be88af06fc0f08a9c888315640f3440785de0bec55643b783c206fc0e5834d153a1b34218885710b2177a1d6c379087e0f621bcc34d03c239d41b9c1bf15390d8622f8a9086530ca45ac83e9163501be09f806e86bf0bbc17f8956869b0784198c1c913d50ca61f183e1162d0c2e35d842f0c8d08f6218823d02ca004428b423d8862115c073853b036d080629785311de1077e2f49077104d00be21481990799008601792070165003e0ef800f004207640a4836083c3078411e843f04020f5a11ec1cb04790c1e09a80e0847b080428382e3100a1abc39680c90e320bb42af8fed0dce1a7411e85bb0ca227c412b42e38e5a0b8a100c2ed0396080412bc1bf12790806357872d0abe1b9c1718f430aea1ae412b820103010bb6396855f0d5e057c751868d1e8615c429e848d0a590b3e2188274851b15e40d8426f88ea45fa135c577036107860f0826084c7264c0de89288497072c12542618392072c494424b837e24720f0c58703c249042ab872d09ae40fc2cf917b09ba15d47e686370392092c4f089db1faa11dc2a0845f0fce20643e586650905092e39685570b3e13740e4843f07ae3fb4342824b0346276c2a0845f1fee2782125c6af0a0e1cb42ab82270496117c4ed424b8e5a0804694423b850a0952119cb7920fe2dd2100c35d1fd907ce2dd865083c306fc35781c90aae1cb4390903f1fda1b9c279898d0d0a17e4111898e82b73ffc0728024827b15642178f291f823ed48e886110af2134c8644087810e2e9209cc6ab1b1d035e25484e10b1218fc2c781911f5a1bbc1b9406383da3f3c03a8063237e04e41004087827a00540f9815b010e231c0df80d709ae2a6206bc1bf04661cac329856901ae0bbc54c8e650e6a1a340878dec81af2cbc5948a6703c2487406b4233965a2a6473a85a31582) (q (ReplayFast.packedGroup 6 0x43c077424b80be4002011c02323d507ae2a081ea84631c947a2408b8a96144a03ed24b05c1013e39584c68057013c84187231d2613742c5854d012610fc015807d1ef213cc0628011049608c453f889115262a5454386a50dae131c0a383e11e1e1f0c3dc87e714d618ec41590f711721e9412d8a590116018c53a423184e21b44118424b805610fc04990830e460dcc03ec38b0057162c2a680930d8201f43ef815f215600ac7bc8edb09fa050c09d860904cd074e5bc84c716e900ae03e815f0396024c0158877049500ae02781cb0b1601f40af90ab01261b0484187231d2613742a6843f0e6a08644b1885d10b6217c4b3895f0d4a08f41f091c312b2111c3df87c10f861e943da87630f421b5c0158f2112e101f60e590830e463a4c2a680930d8210fc03e838f074a14ac4338869124e3de427989c50e6a271c28284c7135d01f60e48e9304c213cc008843f2106024c36087351ef2013c39184dd0b1615344e6887113a2276c19889e107c21f0c26388b9136a14144d04043808613da027c07d0706058c8418e930a9a13fc04986c1087e1cd40e991ab219217c4027818880fb072c8418723012610fc03e838f074a0d5c4b180c504e208c4368898a86af1b0421f90830b1613fc1ab407da1061c8c74984dd0b16024c360843f06c60e0c1c58f79230a01f439a8a93152a29fc2a385fd028e131c3528f0f0c6e29ac41991191d1e207c02c87ce8717072c12b438386c6420c3918093087e07841b9c0c505a10db649e81bb12510d8e841858b09fe024c360843f06af06a439a43318dae276a190ce6108cd0bb6235838b1d6a03b2138c38f073629b2125c38f0736256a0c1c5e1116d051e270858b0a9a26a47ea4093812601bc04381471d2606fc2c5854d00de2a74125815f0a2a050c0c1869508de15b2125c06f066108660af8876828f01bc0a381c913d6057c3ef82191ef23b6c3048814843301bc1b641fd8c86285442741a9833248320a3c06f06e5051631e902310610376217816b0c223ed426981b681ab419483e82a480df06fc0e581c90126051406a806f01ba24f421f80571ef2461484187230b1645ec0a38aa080af162c8bd84ff0aae1acc0b191050a06015c1ab837e81bb01bc0df81cb127a041c7bc9185037e01bc841872301ba051e2728a7e820f461401a8e930aae1acc0b18edd1f0a140c746837f06fa013c20f85b5229903760df858b22f62a82037c035087e0f5c0e581c901ba01bc08380351d96258c4af823712b1041e2c5917b12f501be21281cb039203742c5917b00dd03762c5815f22f63a4c2ab843f1db6092c06e8ef71cc903762c5917b03ea3de42c5815f1db6092c7be918521061c8c8bd80dd06c611fa06ec15f1db6245c40a40d5812606fc54c8093039625d40e481bf028a10fc13882ed020e0f5c0a38093039625d40e481bf028a09c417680dd01a9051e04981cb12ea07240df814505da07d421f8271020e3df422b414593ce264c0a2814703fa24a42c5917b21061c8c7bc84d713de26d44e881a913c2276c377832083fb209421f81fd07ad051e1c18928828b142c76584ff0aae10fc0a3814504320e0c48f91b7124e248c18b89868707420c391858b22f6135c7bc838313dd051e2858ecb0b1645ec0a38927124624ac11b8924828f420c391858b22f6135c7bc8147070712c44e641479382273c4db89e313ba0e0c17783e90c8229dc7ea41458a1624a43499195028a13547658e930b16155c7bc81470c0a146c37285a90a7647cc08790e68a173df4494450581b210c418481b50aee4912281c58b09fe18448c289a482db05b4108837c89cb2a542038a92806b157c34981430f0a06047bd803489c7190481644dba01e3712261c15f04a23b4c4a943818f6a3d720fec6b302d610ac1c0869303fa05148ca438ba3ee39b201ac0350dc90d8e1f683630962297c39b838b20aa119455d44b193c2101c4ed447f96b62da44628b64880f0fb424b41a987e206a2192cf4f08fd0c863218a15212d0b6e27f85db0c31092e76990cb102907760ed81dd05b507f60b586b303f907860e4824a8127078404983370c39024e0f0832101260c940df8b31046e12c2192c4c3084a024c1b941e1837e072c0e48321012607844ae88cd119629cc4de832509ae15642038b4a876f064437783b6880f2c3c321815f030a04b483f8f71168d078620381e08343138c0d041e1837e024c54e809309b6130c0e581e109c913c61358598890b150426f848489cb057c2ac843f0e6a3d0c34685771ebe06c421a8fdf021a25da26dc093037e2a7426181cb0126078421f87351e8615dc45d8976880f06fc0e580930986101c4bb44d98cae07fc0548643188d130e0e4809313d512c654e8ecb16dd123609a84838c7a41fa203c12b153a243490b83bd81a60bae0af8edb09ae004417543218126078421f81c9039606fc4f68979153e0c84489891516a604d41928b3309ae2e84320907f239e2e5a192c55902be03648d743218ab2244c48a87ea863316347ec42eb9e46009409f849c85a7063c0c88a848583072c49e428d82be3ffc0ad828d0049097e3428f94846f0fc439482ef10760e0c7b1405780ae0df20fec42b06f60dfc19282151d1502861f683e712c1024e11b809303c2161c27c82d323860984175832103961bbc1f387290b1e) (ReplayFast.packedGroup 6 0x1b048c1801d16c62e245a28b6102470e240fd40cf971a2d8409c8b84814300744ec40958bf2445a037c30900ea13fc067806e81273a740c440898d46404478c8a8880df01d434f82251f9d017e8bc86c51fa900ae7cf92710939009e8e880950bbd00760df8093004e1a8c393802b027a15640378a990a86007453f816301120fbc75f8f2714b204b454983a300bd0076170806f14ea00ac54c813d003a024c04480a102ae2a1a050c13d011201bc170802b15320074049802714ea0fb42a18895112202840f08a5900c60bdc12d40a194ea04ac1d783ed071e150c44a88911126223c3518727065a111c34386890f7e1f0c3d28ed910123b4491a86d50dda179439e87870f3e048c0f08a592152018c03a8309237e32dc7cd8f3281130b04037c13d003a009c380806f087e02242158f292369022621f806f004e1c0409e801d06ae024c050838f011102860e580930056009c00e813d084a10fc037870106ae231c2a187270b1e02844b381910dde0b5c250884315ee16bc253897301ce39ec2fe8970827b0b4400e82611efa072426b802b00de021c049802713c227440c886ef076a0b5a044c1cb12c50076170813d0ab2022400e8a6b117e2c4446187ea803b04f404480270e02024c037843f0e6a3d0c346903f003a137425f8a9280bf180c8c58eae803b15dc01383f10ab2024c39382e10056057c26b8f5f1bee06c400880bd003a3b2c02f8fdf1ee21fac02c88fb12021214482405f969e2d041db8b4c803b02f426b8559004e1c04170802b012610fc21a814100be04ac02883d305d6096c2dc85bf1202235c44e801d09b105061f886a30e4e2cfc5a78b4d071e150c3218499095207f42fc84c9169211d403b90468113022409e82c1004e0fc40378701087e1cd42ac82e101261a3426e81cb12be218442e824b0052251209ec261027a009c0498727028207244c984d71d96278406b89d0828301bc0138701087e1cd404987270392264c4e684d7207e12c209ec1c9136902260e58958804f06fc0a0855903ca0a0404982e100de10fc0138089027a2a8453a8a8702ae29fc79e81d282af2254448854307c2055c54984f503c2296403183091e910786395832882af0e3c352872b1e1e074441b812d0f923f3c103413d8d9a0d5a044c2810126150c0e58141004e0794170895f12f6218442e8967127a057c4a9872b059e258c09f91bf01121a941c783e1128a250c16186d4804f05042ac828105c2055c0f58027027a0fbc0e9cebf1fbe04b402c80770699009e0f281410502024c2a18157004e29ac1f28a7f05de1cac1c78372804f05041378f7109ae05042ac81e501260a042a181d3004e0a0c02f8b8f238a2b6427081e0804f009c58c8aaf07c20ca654482c38e8222e2141c5fd05de0f8c02f91c5088e1f0c3e2880910423c3c27186a516d109be391820d9e861a342bb832883a7074c58e41eb8ab207aa0abc093039607940a0897b12ce24f44ac91c307c6057c161872b12c61a941c784470f7e1f0c3d2880902ae3c3c4a2923112e107ae550891712321fac5aa4141837e0b44130828302820a0404984d7086203640da81b721de063429d84f5039227844ed858d0bfa07aa0a0c0930e5609841418093041a07244c989b509ae05ac2178fb51d8227840db86370c2202f40a089da841b09840f282810126150c16884d7039227444da89cd13c20f84352838f05de190422387bf0f861e943f1880902ae1b5478789a10bf2276c2aa84f500f209bc25141e5837e0d8c0e580930502150c17083830662109449e8aa114ea224444a8a7f084e083454a84e10716296403185d103c90e2e1c786a50e5617fc17d86770c5a0f4c12d433185c20d8c1c180930e560cc21c1cecb15423aec53a433186c6072c14080930a860b8421f83311cea24f45358a7f07d20e3c1778373888e1a943df87c30f4a20240ab86d51e1e29642fc8a9300ea4772198c97b1542245c5aa83311cc90d8e0df81cb012607244f7892913261be425b8f111efa3b2c26b84290332213429a89b5139a278482d84d107d20e3c27085931c090d7e0f7918c86af22ec39a857e865b0e3c196433182560ef2196cf650da50b860df809305c201bc015808707361cac0fd86a51e4a17fc2fe81cb065a0cc41ab8a7f07de29621abc93b126e1da449c4331866e10fc19883d71d9639d48e78b6686630cdc21f83d71cea25ea196c337005601bc34d8093010e0e6c345813524210b86049839b005601bc39386a303f6021a135c26b1e850a06015806f010d095e0a5912683f7161c09a923283c317fc5ae414785de07ec1f88f6280a73ec4101402b8a9a162c049806f087e00ac74990830e46014c7978735019207842798611220a031409e8a95235a2a4c0a386410c6e463c53541e180de420c21f873500a6162c015816321561f7c0e5885d04ae03760b182c3085e09d2029d0830e4600ac049806f087e1cd402980c505a21aec2a6858b09fe05ac06e853c80a70784841802b0a9a162c27f806f087e05ac029873501ba208a029c02b02d6420c749854d09fe01bc21f87351f8210bc35d8fb5032e06dc29e84cb00a603b48dc828085970d7c91042c3827a3d02140c42f065908fe1408289047d09c635982c280fb106403e402f8df200ba102c5870409099e01d8f7680df1b0403740ef8596))) (q (q (ReplayFast.packedGroup 6 0x156409c8fdf00b225ec239910506f10286003897a80af06f4011403f803a2d1400e803f019e02840b18057171204d40de896d07de3c9c7c28ad5170601641d64057834e007402b8452820f162c2ab851b07561b92067c01d019d03568418086819f2e2c062845280af041c02b403f803a00fc09e80a1037a2d844b6903f13e22e0c9008b84807f007457a8735007e04f405081bd11e623bc5b0896d080a0e1456a924d00ea0c3c0ae8161019e02b489f403f803a1cd409e80a1007e01be2028b60807f06f42ab801d15ea069c5b0896d007e01bc06a8b23060a3714067866d022903560ac818f003a20ec42288491dea1dc48f0880d035a2b5415684da807f007447788f307ae10ec1e183c507820c1401f8b89019e13cc22e8b8304b2139c40340cf96c22e140678497017a2e0c03b809389ea0472037ce090c6a0a74150912b18d637146b481a31a2a397c6f883411c1a1b6c2ec8e07212a197c705403f860a162c7bc8e9300de0b6c01f80d5064e0a140494141803a114a08dc4e10235035e31f863d163d008e01180d7028207ac39981c7127a001c81f9243002a2a4c2798ae9152907ae0b88f7f0aa215dc00a814b1dc2071c0f5825b16aa257c59f83d109ae118c5a041eb8e66154400a8131038e3dfc2bb8ee104b60f440f581d309ae414c329827f1a7107ae2a880150e6607a64bd84d7207e2e8c5748b9883b312cc6944141828229d40a08a9d1542081c00a8007038e24f20a0c17103b2096c5a88b5503d210547658ee11e522d040c68141002a161c0f58b490aaa43d42cc8235169907ae7658b410dde10540b581b7017a071c4af84d724962d344a58b1082833b2c5a08b51000e07ac0a0895f16922c441fe834483d32d440b88b3f22b6079c00a814b026234741e8844b16820fe468a41e7800e410a0ecc17104b607640f484151e5218440f381eb002a081c0e3897683d7105479490f50c2205ac2fb81b71d96050407682ed041e1adc16a41e982e207ac0e381e883d7071c09c41d9825e05c40e381eb082a3b2c0fe81d9002a052c103897716fe135c9258b9f0ca62cc431e8612840f1a8c50641fd97522e644bd839f000e170400a41eb82e204e40f4c1e9002a052c34d82d907a207220f4c00703cb258c82a83d112cd04e65d48b7112f640dc091813883b310540b28f291d9605c40038141094a25dc4b389590d0a152c1cf86ef0c7e35920e9c96320aa259a0e4cb6f20aa2dfa09cc0070029035e011801d151a00745a2801d02e204bc09e80d702962e240e3896d09ae2e14270863d15d22e0c27a8d2d07ae3df432940d7827a007409c81c712da135c765924b170a2dcc06b8b22827300745b081550d56071c4b684d71ef22e145c1854903d104a62ff82fd046102ce2ff80f68113151c78785fd067a1b3a011c25b00460222013c419090d008e01380b3004604a41818733233904a600e8a8d003a130c4ec40238272104c01189930ab2058c8768fdf083a04b401891ed032a0054914814d0b0e04a41bd86a1153a29d452c839d1f79065687685591fbe00c4209841d04120c0c0b1858b000e1f7c749813b22c6085401290b304d2125426a9135226e229473082a480470c0c925802303b206340a0801502961a6c2c389bf13d624a409a901d1e7634243fc8101219d050681880e70022104c0b28f29004605ac181854d20f2129413a8e2106f6458c35b82cd20de035209cc01d151a007447988ef12a62762059c139004f06540e483030282074c01380b283a72a84013c2a70802106407382dd004d072e20c903d01ce41c20e4c195027a00745b98b4520aa2d820cac19507a21094082419587a20282044c195011106fe2a990d90bad065609c8195037e07240118a74839300745a241bf87ae008c38f8aa1153a29ac54386a30dde0ff438388431d0e3cec00a80071d2624f426e834500522a4c3b48a588047058c20a808304a21f7c0114195937e04e405089931dc205ac20a8577032a06dc7bf89ef13a226d44f586ef07fa43a442188451d0e202479d8015000e3a4c25289290d0a294c8d1863f05e203a46eb413987a23b2c082c01d1519022609c83d7037e022455080b394fe29d482a8a86811302cc04481050ab22dbc5ad8b1911ae23649218ecd03223eb48fd812d0b12210c0e48962820b02240598559020a2d045a888cf11a2064476492431d9a47ec421812d0b12257c0e4c76312fd04160af855920aa239458e8b7f11c6490c2218f7f107647ec26e80590aee211c4b380a503621d5c17880bd020902260598089167e1a8c0af8b5b163240341fe88431d0e072479d80148393001c74984dd12c60bc4817881316ca48c47ac408982be15640e485bd16822c4476488471042072c00a854301122aec7e5923112be0d145a441cb8c7e001c749895f09ba0d147b98b4924622aea0e4c6a320aa048c1c48015000e259c58e82f10806374a059cb7116aa15640e48ba91702246448b92431d9a110c399855106360d948fd844d006225ec05980a518d10726352812307120054003897b17022cd417883f51ba506fe09c8141939a05044f74157939a05064df905513a104e61e8801d151a007409c80a11d72485c1ef80bd0282135c0674141a42e02f40af801d027a25b45c58b2316c220ec17884eb014a211c3ab8f61020904f600e8b8c8273) (ReplayFast.packedGroup 6 0x3ce2aa847b01e6127a0e0c541059106b62bb857508623c5a0d1c5550a5106760af826a8287050c101418386c22a5a0abc63d147d02ae49a81c5147101ce549845f1531007e3168af4803324d44fb81c11309002613b80ab0175000600c8073003e0004166800903de16cc818821c82933a7c1a8835906b609dc31881490526055c1998183037618b44e883ff1a3d060e13b8993150e2a741d8862d0d9234ba0abc2770c6204c4316899313a20ffc71d85091c5d052613b86310152043c09881218c5a3082087c2770c6218b44c989d107fe31c2047c1310492023a005c007079e09dc1ac800b01f2474400c8f9b0489002e0b28277029224b4005847d04da0912085c277016e18c40d140b186b60d64288404380e6007c31080190396010a055c165079e00041588073003e40c42dd80aa803f007c139401b83ea05c413b801d09ae3b2c7be80d70ca6388c0bc8bfb00620524066812500360f04058810b0489041e2c584d703323df43088e9301ae194c0838e230a7605e40d8810d17f504265c580c5151902ee299834304f20d1a04ec4d7170a12a431e84e10139028637785af1086075204ec58f08d1008e04e80290046028405d827707b604247659040821309dc1ee8015026205c40a583db021e0424820410f802a04c40b8814b0d36347469d8b3f07220e5455c8157081e11440e3831312bd02ee0148023013a09dc1ee83db0e6606ec0e3895f01763b2c53a40bb96aa29d444b84d71efa02f459f8b51162212bc5a640a1804609dc1ee809d03ce00a204ec023013a0284014827707b604bc0b88ecb0176052c08781210d3634ec0abc1bb2451048620585570d664054373827106460cec1268376821f00540b8814b04ee0f6c765873302ad02ee13b83db1d9602ea04ec0a10052008c097817104ee027439983db0242052c08781bb1a3a0e1c53f410f8e6604bc084c2772486225c0c181090c62309469a8289021e342a0c1c277016e02a461241218aa2027604e8121002a05c40a581578d360b648284121813a02ee003836a813b09dc04e801502e2052c09783db0d36103c44b82d917522dbc0e3838712ee345406c8403166102760b882770b161534003818321060f6c227889720ae129489d80bb013a0ecc122409d8332420c225858b09fe09dc1e5819d024240f404e412383762a2a08ac0411d6102660ff8c3681131fbc3fc8ed90ed6413c38340298052008c05081230132156408a87330aa206f4022808912be11cc4f883008113154400a8733037a09dc0ab89f10c62022446a865304fe18b472e415784ee02dc09cc631015218b464441158ab209dc08a813902ae11cc318907516a22d24054822b09ce078c5a684f318fe3f5c720415784ee41d431881bd04ee02dc34d8ff5039104e6003834a822b063c09c80150b1204d40ab80f508e6172c08a8b9501522dbc273845f1d5e1014355916682af00540c781bd0b9625da09cc277000e420c0c180b70c6202a43168c3307b6113c636824506720f1c6324099937e026439982770272001c00a814b0c6218b409a8d3482731ccc2a88015029604d40ab4099937e026400a814b0d3604e204cc277000e02dc84186310c5a0264494415784ee246c05b8c248247048c0d6815714e906b60d6801504ee04d431881d30e6602a43168c890bd634d20e9c2770c62005409a869b02ae48a4054862d1a6617ac64341c98152321a0d6d08304ee001c05b863102ae068e49e81958c5a026605182f90131055e13b89a6824709dc09180150296055c3998631248618b469a83db034604d46448989016e042444b4157802a052c34d89bf027309dc3188135027218b46994139a03a27aa091c551000e09dc05b891b210618c409c812320ea026209cc2f91251048e003908304ee246c05b899304ee060c1ed844f1d96315461585dd0672314a050c0a10045033e0c8811a814309dc1ee4029804600a409e89ef014206f45aa924309ba154400a8733026a25ec23989f117322e8c065c62d019502865aa80a1002a063c2e58ba88143001c02bc1bd12f500a6011827707b604f455090f113dd008e01181bb005100fe27f83208053008c01f8057014200a412d8551002a1564399804507a206f4044895f167e2d044f884628113074c09a847313e202245b4848316c9022682a8b7524022de2014c0230052096c00a8559011243b47ef812d00b206f41e88115019e257c2399109169104562ac8fdf00b243b4096897708e60fbc5ca83ad15c5033e35181fb1e760e743f78ed92246259c1f78acc811300540de83d10112257c59f8b4108e61014231822b169227c427984e7089609647154089839204d42c386a302461a2c4b181d708e64892014c02309fe001c74984dd04b6033c0de897712be1a8c1e8819512ce256489186ef07fe00a44218845128a3c7440487691ce202244b840cf800e06f40f2895e814300fc050825b0e66155c2a88015029626fc09a83d102ae3c24138869d0cfe0cec14f82a11d3e30940ec8d34814326fc01f825b037a028400a89eb1e761fbc1e88ed922462742050c0071251015e5aa8023007e015c2ab873313de420c0de80450142096a022c1630d663f7c15f8fa9008a3a9a050c733210600541e8836516e225ec5c0831b08e609645cc845f1bfd015e011803f13de015c0508015026a)) (q (ReplayFast.packedGroup 6 0x1cc4399844f0896008c52580b1004602d44fb89350456009c1e888971d96261412d8a2f05f2100c5ef8a1d01fe05d406f8c551f4e33f2013c023011602c405a89f702ca08ac5128a35130a285c1fe854b145e2874818802701ce28140948a40816b0cd44c240b387fe101451440b1804615647e389f71496008c2ac8fdf126a08ac2028a2e8117008c52340518ab23f1c7ef89f5080a28b2021c02f0086014451c405b88122762028c0430422054c02886c1005e1c8c39a810916e6135c7be819908520f4c5c28b23036a2bd431681ce80a30ebc028858b02a602c474984f309ba0a647bc854d008608443608337005e1c8c47688f10e6a04241ec8b830b1227645c2817304ee02d436b858d08ee12a45b087e70fba118426085010c7618e427d8bab175a169c02d91ba80a30ebc10886c1010e054c021802f0e4623cc39a810907b2168426b817313b22e145b081310d4a05540e88b8309ea138468b8359211e022c151829b052a386c057811d1b92199c6d88b230656014432e81df0551022e36081090116047c08c8b2305ca0c3c05e864101662b520e8c58d1f6d054e021802f12da08a40fe40b58bf24024568404384221b04391844b079e0f5422787310086001c00a84f90a86096c0e88a35149602d44c2815313ee092409685d12365054e351858f02a6456489185f90bfa211451e82070ff907461ea825b000e005436081ef03a227bc09881bb04922a820e8c473030207445cc41ef800e00542c383d504b60f3c36081ef026206ec1248a87042a08da124c00707aa0f3c318800b001200041994237832229ac15a811b152907be2c383d5079e07bc4e8847303022dd40e8c12d03a107be12d8191042a02d44da82b50236278205ac25b0b4208240c0863106b242ec14340438e62113c1ea825b0086292c124897a80870f5439182110896113c12d8043126a0be45ef80ff046d010e1ea825b079e02d40f7854d0b163a4c31881c710c221744b381bb042a24f44ac823120ca010c12341ef82e21a8c1e780150b0e04c40dd8fbd0d0a003c0e3886112ce24f410a8959046203ec4a285ff05ea25a467e896306a640c41bb82cd211103ee0f7825d231a17e44b48962816b0f5412d824d0a9a162c14c892905f2028c5ef8c5501f6419405a8cb6849b0f3c00a8543049a259c49485a1030224f41ac91590bf217fc12e8944849b0f5412d824981460be411bc3d5016e3152118c1650a2d08ae6e9810317dd0846017872304221ccc3968a39171a08ac1188235151a135c5c2863d0952138400f8b730dde027406cc5210a463eea00fc3d3003e036204ec58903221bbc04e423583762762118c5570b42082454681810f9e00d45b0813f06ba1b945c491d3080a11c45c1849709ce117c5c284f31c2108ae01782110e6625b40f18733005e28e4114c5a103c90846017821117150856377836e84231c8c22583cf07aa113c3988a4716fe096c5d4821112ee001c00a821513d604c40dd8a9d0c6218b40058d18842b096c2d08631153a18b48994211948e000c0e385a107aa0f3c0de8991153e2a1452e85591fbe0be453e83f91ba5083e50982f91265077654585a113ad073e05e82e9039d076e1748de5015213847288113190903661e9863109ae3df432980d71c4502be21880d901160774057906082e7135c0088ecb24960c2c0b5842f1f6a0f640ed85f3061a084434181650ca20c3c0f680ad02e5076600e81d9126508262ac8fde828f0d4c41c408b81b210b2017c02f003a022c10440c7945e08dc50e408b8e4600bc00e80c70e5a292c0a3855901160f4c06585d10c623f7c01a8181145e04fc8e9846d147a472c20384e7087a3902045c01d018e1cb452583f3005e10fc39183dd144a032c7c28a2f0d5608dc50e8305056a2904900808b1b1d051e00e88851106156421f83d907ae28d42d083e713ee032c7ef8a2f08ca2814031c0630881032e00e9208818f00740178723148e007421f85a10405024e5b58b6501962da2017c01d005e26143918a470e5a070c4fb8093018e0e641c68a25084228ba063c01d0e5a292c39181cd126a3b2c7be8a2f143a025635581468127007452581c313ee10fc1ec8a3501260e341d08a2f140a1d7450e863f05de07340bc893509ae0c3c3298be881271bbc1f3801d039a24d426b8a410c7a22bc27084a9242a211c3df87e9088e20c426282e5011728f405e8092805f083c0f586c1003a10fc3918735011610a476584b71e22416c51785350d4a06a42c58a4321e628941e985d10c624064017835317e9022e00e88830d8210fc39a872307b228d40e6893509ae290404580951479022e00e84d7148216341d2854b0aaa184427a8f791d82290c51784f907c2022c0f08447140a0bbc10a80c6812b013c50e823d060a03642e9408b8f8620243df801d0116466404a8a3c844b13ac31684aa843b2d248128b90842b036450e420f803a05be0b78984812b11d42928095094508262d089f6840f11d4823420393ee031405541ff839a24d20fec1e312d907ee2048a3883d700744c241e7947207960de8a8c83c727640e38a3883b307144fa40138026405a040c6d90dba124404041d786ce26ea0eac22914d5074e39489d88397291c3938a4a82df070c4fb408584aa0cac0b78eaa81030204042855f07d50726024810d0101) (ReplayFast.packedGroup 6 0x20a427b8495091e01ec0338024807f005452089f7146a064c05040258ab213542b686991fe244d489b912902fe05f409d8025007e0a9433d916304d2086a01bc631016e00be2e88c6d1b9a040449a40178e62113c2258001079e0f5431880b7002e00dc037802f02be4744073809b048e096a037c0b700dd00de24090f509de084c2b982471fc204dc73d402f816e18c47fe8f9f04b600bc8e585d11c29005e398844f0896004404480371ebe177c8e88197002e0b74076408987aa02dc398844f00df096c525809112f500de1ea80b70c620f3c227844b000200dc3338a4504b600bc1438a3507fe27da01bc3d5016e18c41e7844f089613dc2408213005e174449a80a718d900be04880a90216259c1ff8c6a8053291c5258a3d106a2902013cb8d17122e0c2418b84800b26fc1c489cc800300bc0008a39000200a4013844b089e1cc43998007002a00dc4c28039079e0f542e88631178e24b408f84f524e20014005825a80731a6c0584037800e15647e384731fbe096406f83d5079e00164fb85d10c6228d48e5915d1495000601c80010052009c0178723000a1cb4011803707a62bd4318862d0812135c7be865301fe05e45fd4037805200143968039000200bc391803709ae2e345b98051970a0274377863d0952138406c4037805e1022002c03902e200040148027005e1c8c39a8005006e3b2c0cc8429096e416c028806396722cf2028c3d315ea18c480c862d178e0d4c29f4037806e06ec07d403787a62bd4318862d178e0d4c09180c5074e0e54445888914aa29e40548e630d7646ac211816d006e054a002c029000200e439a8171004e00bc1eb83d9000a135c0b9801100a2146418781ed015e095419585c702d206dc08e81b10e26165427a81b280a305c418f839116bd00e6000802f00a200e4000802f00c6276401780010e461cb401183d315ea00a42ab85891f0a060414c812d027e474c5c68b6117122e0c03780a90d560222031c0290072000401783d913b2155c39681f50e46008c0178f8503021f3c0c48299107e10dc1ac835d027e058437291d300c60c3c18290b915aa2c8c5c68b610c7e36841178ea880c7060409f808d00c602b40128117012e0a9489e8ee6811b16c42dc91f50c1900e6017800100a200160008029005e1c8c084400180521c8c225844f0e621ccc003802303ea0f540028171011a024c066863104b6001c00a813107aa0f3c0058009000200e404740938b62170c34b800e811b0014391873100460f541e78029000e0054399844f0896009c011808d012606ec550409384b618c40b881490c5a2f1c1a9892d06ee045c1588244811b41441ca81bb14fd001601487230e621ccc00285a109ae001c00a858700460f3c01dc9eb13a227bc06789e0800b1c8c398802307aa00a4225844f079e18c400380150e66024c10480b90902155427a8213023e0474316808d125a3e6c01c803b093e03cc29c85370f6246341bf835503e200146958d4f017614246ed86631c9102e6318899313d6096c4e889ef13b617f4054862d08be0ffc08784e71c5e38dc1338e32812700a4225844f0e461cc401183cf07aa001c00a87330126047c08e80b91f3603e401d80e308f6264c4e889ef13c2063c05040e3823e00e401180f907aa18c41e781512056157486082170c1e038c14885b70515024e39184dd0b2a13cc27a809302a3264c4f589db13c247343fb81c0812706040c4812d02a2096c049818d17522e645d19037038106362c3818d15262dd45ca8b8f031e046a0c6c6ab0b0e063441a8a9516f20fdc054808981123aba0c6c1c1173d054e0bc8bb880a316844ec402980a21684014802f03f903ee545839f14dd01460178029147200a4017808a8053009c39187310e6600a407d80230b4228940288a4681f700a43998731089e112c01387230b420f3c1ea80fb130a291c5258a3504b6220c44283a7072a1a8c5028a2f1dc2063413d81df143903ee0148731089e112c0138723036a03ec0a941df86be08c207dc3d504b60e9c1e781c712ce25144bd885d10c208544ac80fb0461054e1ea80290b42113c12d8929016e18c43168152836b00a42d08733024b000c4bb4051873e2612014c1b500a215343998731004e1c8c0b88fdf053200a406fca2501be291a028c0150e661cc4227844b004e1c8c0ef869b004602c42ac8fdf03020624092908700a2289406fc389145d01464998a4900a2037a0efc731089e112c1ea8631036a0f5405b83cf0ab23f7c41f8181031204fc1ac816104b60914862809701fa24d449e80a912ca073e8cb8c70836b06a41b580188353098c4c2419b92ee05d60de8a9c82af19040cd40fd81fa487c5dd40fd820603f40808bb082a70be453140ff81ae11e206fc0df0202040c5db40df98ae03fc5f0406f80de2a32021c14b05b1009e013802f1472009c021802f0e46008c39683d701be054c097c12f0b1613fc0d48108825f2d144ec812f0231054e1eb8023025339d408440df804e00bc06f81fc8233379c12b40df8086009c391802307ae00bc73a808b83ca25b2013c0430e46113c39887330046009c00380150d36022c058c14b148e289416c89848117001c00a855908e63f7c0c08189025a0494843811f09e602c40458a48816328c45128f0b0439022e51d8a3f02ae41fa013c0430e46)))) (q (q (ReplayFast.packedGroup 6 0x137409685fd0e7e4662016c6a502aa0e542a58059026207440bd8b830e8601e441b802c801f002400589d90036005c546807d0e462e340288b7307a62bd4316800e80a3135c028401f8012276200dc00b001207f2007c3d3001218c457a84d71efa194c07f800f170e076c592400f89ae00247be80ff0ca60f4c39a863115ea002c00f81771a620d641ae8107001e006a00bc0170386005c018c01d0016261200bc0091472002411a800b802e007400580090e460f5c01886c10e6a39d4101403f838a27da018c00b00120f5c00b801d00020164018807500ee025c00e8723144a292c01f8a05147a0fcc1cb82fb09ce180422381450f8629043e591851486472c2a084888063002c00483d7002e00c4065803f803a289452589f7084a3b2c06340318e5a39d40ec4017802e002c00483d714721c8c011872d0251005e005800907ae005c36087351cea023a00bc00b00121c8c51c807d0045002e00480010e46002c3608017003a00c403a807700ca03143078a0100ee3e7c4418885147a472c4fb84e723f238fa018c017003a002c360800900021c8c39a893505fe00c44fb82191486150c03485771d823d7c51783df071e1a940f08447140a1f0c03d8809007d01a600e8e75146a057c49a84eb05fe221444186c10ab21664132824b140a45541d185ff00d201c487a82cf14822d7450e4069a39613dc6ec81b9062d00c600b801d001202aa00bc00b0d820024000801700ea01dc5688a390002019403b8f9f00121c8c043807700ea183c47988ef02122e0c8fc916c802f002451c8009002e25b40188e7503c900c6004801712da002c360855900020f64036815f0432021c05284eb004213c42cc90810ae215dc7608f5f0e261c54218831d19022c8c62082f10572316c1478c4e8043057c4b688ef11e61b042ac82650496455456a85ff05fa008403880dd059e2d845918317215e2f2a010cb830042117c63b402d95122b5200bc00b0d82026a005c00100b21c8c045801d012e002c0fa807500d201dc032809d245e292c4418a43140a28f479182fb0c02139c7678145025a290477284f3095a03447ce400b8116007404b800900021c8c049815f01423b349178a4b1106221449a85df00620d641a9835d05fe0f7c00b800b07a6109490b83c104b600b418a815b047e059c520401782be156400b400b803a28d41ef88851106292c0af8435145e3f4c23281b100162812050c08b003a027604b809b80121cd204bc72d148d024e045801d0579022e004800100b201f4045809303ea01d403b8735245e2e344778ad517063c8c30084e708be15047678489025a1f4477287e30a7220c41df4093801228e403e800100da057c04983d30256109490b8b8d171623cc477896d15ea00b418a8b231d9a0be4051863f006231840ad86528127002451c806d0116161c03e855900021c8c0498ecd245e2e345b988f311de25b42ef812d00621bbc0c883df014a06943b08ed9129e1c1c5c286a10519024e004807d0e69023e0f3896c811701f439a8035171101f63968b8a80db0024045406580ee050a00bc6b309860df4856882e8017019430f4005a2b60012004c7330e6200043918017000e00540048023148e292c3518a2521e63c2c8e3898480131cc40058a4b00160f5400b873103ea1ccc227844b00022ea4318825b00da00241e4406d80ea01dc573860f001a0dd2005c3d5079e005c00380150e6207d4399844f08960004391800b148e1a8c2a18883146a096c318808f130a00cc03c806d140a03342ff83a722b227da019c5671479002e1ea83cf002e001c00a873103ea1ccc227844b00020164391863104b601f40478009012e18442b9800b07522742005c5870322085408d800b03762a547a38a6a801700ec7a389b48013001c04983d504b600542c383cf09ae0334005803b006604c40044097817204c4884809183762a4a047c07500d201dc307846d001a020e31683751c86117c56c407d8c6224345bf82151662020c01b80cd00d601f2041c07500ee2b8c307818b172900de82889ea802f1cc439180370046292c3988723006e008c00b8733089e000451280df126a291c442839d073e28144c2807b010628f44fb85470bfa3c2c8d38015146a162c2f783d1016e02362e884bd04b5014e0298a12806f1cc401b8a4b006e0f54398825b12f618c405b81948113071c4f7403787aa113c01b806f84b624d431880b70ba212f2029c0b7041e493c62f403787aa0f3c00b873308961c8c31880b7006e096c0548125032a259c4948215232e0e541d3895912c625140a38177184100de1ea80b70c620f3c227844b0002096c01b810b1ebe3b0c8e88165032e00c41ac8049218a091201bc0a9037a259c1ff81ce805f09648e48c78802f1ccc39880010e46005c0178023006e0f44029803980720052029c4ff00a615342c58e93105243d424a84d50ada44ec89a832e806f1cc4391802f0046113c01b402f87aa02dc318844f005e0f5405b8631089e096c0548091232e31b2012c36b0351005e3998731089e112c0008723002e008c01b83d1004a01bc7af8ec302be47440b285770062053487a8609037d01be52589f7126a291c51a912309d61a8c1ff88451c0a2024277803f9e1e28f2012c011004a00fc76185cd0bbd00fe01f8a4a804b00442ac858b1d26) (q (ReplayFast.packedGroup 6 0x4021805113e240fc03b8093145e27dc5208a3d0e524802049cf430ae240fc2ab8ea707f6058c1f7923680ef010c000820c80a305bc00185570002010c26b903f0b3615c42bb80510d6605ac0d8853d01a60c92028c4d7148228f45178729080d012e5208a3d239618f40284043809624d452580770086000451c8985007e01f6346819d1e8613bc28780e70b16472c0158951143901de52580430006000403b4029800200a203bca39130a290404982ff0c7a16940ce83df017a363c07b86ab0bf23a9c5174031806225b2025ca390e52292a021c1ff147100ce3778a3480531a3476185a1001f0d745044003808600a40018007002a000481f800f006601dc011804b13e22ea45ca8b51091a2e7a03bc0330052010c00180070b120054000903f001e0f3c1ea84f9175227ac5ca8b7f04b627c422f81910dde02a40488b9e8067010c0148003000e000481f800f00ee05c45d4807d006501de01480430006001c00a8001207e003c1e783d500ee096a03ec4d720a101de5ca806503222dfa001c00f000625da036c191011d010e007806d005100ee283801d0262075a007c03b0052000403b807d207e001c00a8589012a010c34689f109ba003c2a18b990952117c23b85fd20061f4c5aa862d08a9010e04a802900ee01f40038015000240fc01d8b9913de026c34d804316a9026e1e783d51702027c0c88064812b1c9401d409189be0c643ec8e8080fb000c822803a80ef00ec014801d00ed019622f808e807700a4011800100fa00ec03283cf07aa001c00a903f04b62e645c0845f0322023c4f782590c624692047c1310b920812032c03b027a00a201dc02900fa023c0038589002a000481f802307aa0f3c12d803b13e20964318809508be469201dc25b000e162400a903f0c6200ec26b84f30122276c31684e71ca900ee04a8065007502565ba80cf171d024609880911d5e06ec3fc8a870ed60644842408f80520074000808f21062e22047c029003a23bc479807d0002023c346810923f21682047c01d0a0e276409881fb09ae40fc013407d800200a4011807d07aa02dc09c825a80fb00a4001801d12d900a60148a46806727ac0198ba480a311dc40c403396a204cc5cf8483172900a65258725000600a401980012106005449a903f012900ce0148003000224d481f9083144a28e451e8a4b00a2290c1cd91148053291c0018001006624d4525903f00fa26142ac868d13e21374392802880fb001c521903f147a1c94032c6a30acd00ce0198003126a01a402880c48067000484180030002019401983cf149624d451a903f09ae153c51e406580021a340ce83490b4100ce0288003000201944c28a4b126a1a8c81f803280070004841800280c31564000819d02be42040c440178ab200042d2819d02be106409381848007005c03e8a470b12005400185591752243448880a5011e2d4409a81bd153a43c40308b7f16de06440a78f5c811f029407a83cf07aa2dfc05b825b02ea02260008f430aee16940ce854508920acc06d40038006005e03e8017002a0224052808f00461c945aa819f031e064455090f11701025e0c8819e811f01f400b8001011203d41ea80b704b6023c3188561037a11242d28aa0811f01f4044872507aa03d400080b7014a022a044c07d002a292c044869b144a1a2c3928001011e025c6f78ccf020604045fe90811919025e00080e9073a38a2047c0f5016e096c0538c8c8113000407a83d5016e096c0538725011501ee3168f94802f022400b81c700f5022603d808900f61624351807d00460f541e7800104b6071c4e8827d136a06f44c9851d007501ee525872500fa0054351807d00f62894879898480f700041ea807a811718c42e88c8880fb01d40458b8d0002420c392807d0116023c51c80a5045a0794000819d005616848408c7c811f1c9403e8001011628e40de81a3151a1a8c2d2819d07be02f46c78b8481170004841808b003a292a045c093000201f4045801d033a16845218059017a007451e848500d6039c0474095947a3c2c5124093838a01a2047c01d11422872045c01d14961a8c393801d000201f407a81a3011616940ce83df017a363c520408b803a4824034407b81ea01ea03ec1e3039a07aa03dc5d1016e096c3188fc280f30fec359816306aa0df421c811480ef1c945c64075948e01b600e8b8a80d7290400e8b8480d32a3400e89f680cb021c5214051839628e2025c01713d500c6394897a805b1abc2ab80010dcd007e1e8809e8037000475b40178e4a27ba002c69b137e449400281351a35003e3928ba280172de45bd863d046500260e68984800300240008723002e003c00e802d0016007c00d89f709ae29040188a2f1d9605cc1eb4031803a2214441854b0d4a00c450281e100960f7c2228a3c8063220c0358079047a28f40ab8a1c805b003c00e80970017007c00780170016000400e8723130a292c4fb84d7148200c451a8ecb1efa28bc0168a1c8063138431e801d07ce1bbc4579215108e1efc3f48831147a01e450283a10fa900b61c68094803f006c007801d03fd006e018800f801228e400580090e46003c011872d00fa27645a283d7073e04bc0fe400f8016005c00d800f003e1b04004800100b21c8c546873502e6135c5b08b85072a00b4043854d0b163de474987cd1706) (ReplayFast.packedGroup 6 0x103405b825b232e02a463840418056000481f8934805701040de800f0002068c0208003004e004405290830e4240fc2ab8993152a019c91e863d008e113453a804501d629fc1108a8707a20dc405b825b005618b42248c6d18e2303c6428369080607541638c44808f48f41ae86e10dc6126c3e740418b1e003c001802700021c848418f7f0346137400a858313ee290427c84a9018218f47cb87e50fd21f6c8c4825b07a200cc51a81930add00460008011207e003c1b5402b816e18c40464011800240fc22c800f8006009c000800f002200ac02489ee8057009c000805d0a3a01040238011001e420c00a89ef12f62e6459a85a500c200ac052845f05e2112462c405d8082009c1c9800280830044007804113dd011e0078a4a8083009c00085a50832000c0248ecd033a420c92184ef0052049a008c00f004e00040084017814e31e2008d083002a292c0e381e8801f009c0018f7f0aee000484180152486155c007903f09ae414c00b8041009200444df89db13c226d409a925a802300440234049a486110c086819c808f261444191fa8083005c00180270002420c00a8f7f0aee3b84007903f09ae414c0208047004604c40b8814b07b60c44329804908be253468086611a4d012602e8b26808f00cc51e8a2f14821db450e4041801e000401380032486225c0d78efc802f003c26b8003004e3dfc2bb9053000240fc7709083002a160c92184dd079e0f540208047130a005c12d4047a07e490c07c8443033a297c0e44041808204c412d80a90086117c75780650fea15ac453404396ca2c9c11c8b748083420c2e8804a801f009c0018f7f0aee3b840009083002a01040078043008e01244b1895f12e224a409a8eaf21e21fbc1c089668093000c01380012106011c0b8814b002a010409880230086003c7bf85771dc2155c4b1895f23921eec4b383d11dfe02dc04f82270152307a023c043001e010401380030002420c00a924309ba0f3c1ea804712e224a491d835d1d99011e84180152392259c036825a8087010401380030aae000484180151efe15dc770800f0086490c27b851d008e02942b8804921e216940ce815f005601842a28449099a133c072853d0d62087c02e845f18f631641578c3e80bb2d245b282b716e9012600a814b136a27344df84030c7e04d411089d107a2103c05b8c1c808f071c02040438006009c1ea80b70002420c007894d079e01047bf85771dc2490c26e825b014613dc28e81c7002e16942a28089089246440244017939a274411c89b4801f000c01380012106003c92184ef002e052c021848100823dfc2bb8ee1002a258c4af8929026a1eec4b383d106e202dc109919701523082007c481004e0f5410980030c6202dc01480430082490c00089290152465c00740438006009c00090830086490c2778017029601042408f7f0aee3b8400a80a5038e27344f089bf0c7a04d411089d107a20dc405b81210425010e0138003248612040208f7f0aee3b8426e83cf07aa00a405b86310426028c0e389cd0c5a274411c83f9008e31c2020c9350006155c0138f7f0ae201740af80432486000427b819d099a14f43568ecd025a16941ef844300b243c402085771dc20d942a29083002a137451e8a2f00fa289451a923b1d9e0bc418d90f90cca36fa02ec9850006009c00090830082010c7bf85771dc2005451e8a2f144a01741c381550bcd010e49a80270082000c0009083248613bc00b8f7f0aee3b8426e804307a2290403880bd0186122a038c985146a28bc5208a250d560fe431e87a9113d010e0138003248613bc2408041000202dc1ed82130c62174444b8eff081e029c2ad808b18e2281438182f3190a429c62f4041804e000c0009083002a0f5405b8043129a18c42e88a3d08be392c63c8041013d012605382e718b1010e01383d5016e120410980410006009c1ea85d10c6200a49218001130a003e636817702f230840078bb88083029c49a4027808600740138b8c806b13d434640318d2601c403c4027808600740018001006a008c01380310082024c7a1868d13e2162c27a80a0808302740e94031806206f40824027808600d400e8001168a010426b903f21062e2409a80268083010c00e803500460f741eb8003000200c405280410d1a06740af8f43084a162c5298b89009200ac1168b2305e218fc6ee829b18f5012600e84ef105a440406b8127062e41746118c61026a0bf455a4041838e074a01ac043003a000c0008041010200d4024809b13e240fc050ca8d1712007427c858f17062d845c285410d5605648b0409b808601040408049012b050408240498086007400180010d1a16940ce85a11d9a00a48408049021a0d741ac84f721661b840738253086a0f4c1e08af50c620912040c043003a02044ec40798d2601e2040c043013a010c00e8001012a135c81f908313b200745c4801d0262009a03cc5570002162c42083ab0dc101c6000881b09aa124c370404d814a25b2020c0030aae000435986e70dc60d541ae809b0126058c7b58ecd06fa093c026804104360aec03c849b00e2165c2b880808137010c00e89d90086026c04ec01d0811026e00186b30aae0004371835502d60df404a84d7207e0a5c4d24095808601de00e81fc8087292c0218a3880a312a423b84df0ff61f6425a40438006))) (q (q (ReplayFast.packedGroup 6 0x8400480030002003c0138fed05c61a441ae888d003a06f47a1868d10a621542ba84f70c8a3f32007c01100120074001800f1fda0d747668a8c801f15640b8802100120074001800111d225ac54588eb03ba02940078f550d1a067412590af05962c8418b8b5f210202645694011801200bc01580210012007403a80111519008600080090d820354018802100120074000803313e200d4062868d09ba008e2a1850700d6008c5c1865b002d00ce0108141001100c60048021005f069c00e805a80431b04004800101aa00840348001041a000481f84d70012007403589d915d22e0a010c06900120074001800100561684346804d003a141c010402b80ee0022014c01d00d641fc5c14027803a116a00fc0691cea276200ccb49169a17f41114009804e0064003800900060324000801f0aae1abc2be8fcd0e42106c27982e31fda1b9c34e86b903e5007e0038015207e007c4f88a25147a291c34585fd0446290200fc0070071006601380090006032400083d700321abc7e686370052155c01589851e8627c401a858b1eda007a015c1c3147100a600483d70002000c42689f68033213400c89f6804f24d40018027005600a40178009019244c40008a470aae1abc2be8fcd0892106c841872105c63fb4373869d22ae1ae415585bb0ca2068c5178a25146a28748e5831b05e236f2017c3d11d8e284a015c9350012000c064802922624124000802b145e00bc51a89f70f5602fc0608a1d0a4e2902017c009144900ae014802707a2096a014c00907ae24d40008003109a00fc51c4027801209dc1ed8003004e41240148277016e000420883711cf23b1c2e88933249e27d4112805318e203bc0d58c0e805309dc00483db004e09dc05b8935000609dc2e883710012032489880a70d82037c636402784ee00241ee4023971208b45c18b850b0a476a00bc45f0a8211dc02f40098002420c0018017207e00248bd802d0e4215d42fc84f31f9a18dc00fca43147a29042a084771faa3d4c7a540098002420c00480150b0a0f542e88631002e40fc0018a47147a472c2a184e70bfa002c8cd8a408017139c82684f30aea002c72086b901e1002600b8009003328e41058a46802f005c1ea80010032002400180b5241e096c2e88631016e28d449a806f145e029c22483f718e100661e7801794724824004400b8bfa139c8d48aa28013002c00489f70023000439084f3207e155c001802d0d5e45ec2ba871909da1ae42b89049109a3d5400783d900aa19bc32885ab0c1a0c3c0f6823a8013002c4fb800300223a8c0044011805200260019049126a002451c400b8002000c00589f7207e41240078a3909ae291c50e8a3d009e2902005c9f70006412451c80030002002a007c431035a08042cd400b9eaa213449a8a35148e28bc39583e1071e1a9417f84470f7e1f0c3f188091e1e28f40d18f81148206b41218a1c800700040018027001600443909083002a005c0078023003213cc5aa83071745003e00b802700060004841801500221c8426e800b001e0f5400c84f3154206ec22f85411746096c4f780a9003d005e000800b002e0066008800b001e015c5504017a07e2e62008ca4b0017005c01380030002420c00a802f001606ec0c7872109ba00ac01180190aae00442798031013e0f440198b4d13c22de409a80450dde0ffc7578b6904821fba019c63d01c2068409a92488063117c054862d09721f643ee87e30fe620c475781351699007e37b923a802324a44af8045026a258c75787ef0ff21ed43b58f5d210a007c4b3400b8002000c3908011002e0064015802721060054017818f12e213cc26e8557171e2d24254863d026a00c410983d1001606ec11089db008a2d92018c589015242143168766805f009c00180012106005439080170056008c008800f152600bc2798a75060e2a52017c00f003224f2015c019002e0044001802700020f3c1ea8031002a13e439084dd0056063c01981bb005e13cc22f84f90b12096c054804124761a1403d404193c201044e8402f802e009c00180310056004400c83d5037602dc318892904b602a48cb802e80831bbc0484033831e1c8426e8589042602a44b884f30b1e2e3c5ba862d09521bbc25d402b8002000c39084dd004e00c400a801107aa006400b800f152600ac4c9825b247618b4054825e8057117c10287ef0fc624f427988311529006600b81bd003213a400b80a501ea00440078003004e155c0009083002a117c0e3802b0046264c53a923b008a1a1453f8f950c5a196c12d822107a22a1a015c003004e00041ea894d0c6202dc63c8c7d0c5a027a00cc017037a00440078a92802f00440078003004e000400b8019147a3dfc2c19083002a1c8426e8935130a27dc27980931482012c51785d10d56056418881c0803300640008003004e004400b8f7f0b06420c00a872109ba24d42798a41009618f42e8907f07aa04cc5124019802228f200bc019004e000c0009083002a1c8426e8011001e28f44c289f72396096491d86850baa1fbc3da801707a20f540198a350e3e02cc512819307760c6c517401781ea02dc318825b0ba2005a00cc17101ea003c00c40118002068c00190830e4201040158011004e40fc0078557125225cc49e863d031e011c4af804512c6056420282210ede259c4ac83d106e2) (ReplayFast.packedGroup 5 0x3d341ae8009003600541ea800109da412400580b704b602a43168c210262098a005c005001e155c0018f4d06b61a141718009003600542c4802d0bf20f5476386af000240fc7bf872103ee061c2b8857509ba112420b8fcd1d5237d404280590222001e12292030425001600780090022001c00a8001207e000c0058005001a27c4346801d09ba2d445ca8b9f05be2b8a006c005001e000c0049049006d0016000800f002240fc0018005003a183c4f880090016032489880070d360054824800d002e0c441e88019003e48a200cc0191cb6378c09a8f3b0cc208cc3f7834f0fc62da47ea8b64803f1a2c7c58fe316921a940ac81c0802f000434684dd0006003c00e89f1000e005481f83db0c62096c73c80210c5a0dd431b8e5715ba005c56c40058006002400780110016032489880070d360054824814b000a0b64820401d830e10ca005c00f001200440038015000240fc0019049079e0f54005801f0d1a483c26e8259030e10cc00e8b7f166208e45b7401f935a0b4c4f5808f0376060a00ec60f013e084c3eb8f50801700040078011207e000c00483cf07aa002c0c384330c1e001c12c868d09ba483c318801504b6007c00681130105002e318825b0152001c00a903f209218b400e800b150e264c039806c801740fc01191cd031e16443168007002a150c27c8589207e117c032800b13c227343528050804706ec4ed401da07e105c89884510aea0c4c2ce800d0c1e044c64140118006003c004801112ee41240ba4011801e00040089083003a000c9078009002a008c1e8802512be259c1a78962804b003c1e880032092002405281bd14ea025c5434023803a003c000801100060f6c20884510043000c000800f22421ad473c8411241e3d0c2bb857521063dec2268e5f058a0f3200ec00f002200042ac859f09ba000c9078f430aea00248418015079e0f5431880b7003a13bc293825904b6007e054862d18f2117c021401d8012003c00190490336003c00883d5000215642cf84f70902084c00480b70c6202a43168c8918da1b2c3638c83190e126c7984011801e002400190490049003e0048003001e032400083d71e56007c42680111f9a0ee431b80211e8627c401a858b003a2d145c48135005100862be83df003a04140c781bb138626c40ac876f0e4213cc4e94011909a00740088f4313e200d4346858b09ba021c03480750046031200fc0030012003c1eb801f2482025200fc009001e0f5c0018001002205c40a0801d003d0046795801d00c6035400e850700760462007c02100060004008800f1e8600d42ba8075005a3f347f682e31d520d747e7400f8022)) (q (ReplayFast.packedGroup 3 0x112420d90831efe1c847f686e705c6162400a857109ba1a148ab85f90d721a742dd865109e613bc2658ea90a7a002c006818100b207e49018011037a25c2008ca7114ca24ec178833e801b0574898817d007a0212005c0050aae003c00080030012001c2be8f7f0ae21abc39080c91f9a1b9c35c841b21063fb4171869d0b7619442778ea9099e13cc22491311d8e0f6c27690490016021414f80fd06d9002e009807f03f245d2003c001000a155c00184ed001e3b1c00483d5005a006c7a685f90b120054342835b06ba002c7a1868d124206042ba81f709ba02dc02c8fcd0892106c6fa80068017001400785570006) (ReplayFast.packedGroup 0 0xf0006001476386af0aae41240048001000e03242be91311f9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26144 : (runProg 6 (evenMask 217) (s26144,get4 s26144 0) p26144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,(R Z5079 u78 78),Z954,Z954⟩,⟨Z1589,Z6886,Z1589,Z1589⟩,⟨(R u56 Z2647 56),Z7727,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,(R Z4168 u78 78),Z190,Z190⟩,⟨Z1102,Z5257,Z1102,Z1102⟩,⟨Z1837,Z7024,Z1837,Z1837⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z367 16),(R (R Z4666 u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,Z5493,Z1222,Z1222⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7231,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3211⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4908 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1412,(R (R Z5752 u62 62) u126 126),Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u111 111),Z7487,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5116 u78 78),Z989,Z989⟩,⟨Z1610,Z6913,Z1610,Z1610⟩,⟨(R u113 Z2720 113),(R Z7759 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R Z4364 u62 62) u126 126),Z247,Z247⟩,⟨(R u94 Z1139 94),(R (R Z5312 u62 62) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1886,Z7071,Z1886,Z1886⟩,Z2999⟩,⟨⟨(R u1 Z414 1),Z4736,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,Z5548,Z1279,Z1279⟩,⟨(R u43 Z2216 43),Z7269,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3263 u111 111)⟩,⟨⟨Z676,(R (R Z4950 u62 62) u126 126),Z676,Z676⟩,⟨Z1430,Z5851,Z1430,Z1430⟩,⟨(R u49 Z2490 49),Z7543,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨(R u16 Z1631 16),Z6953,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2797 56),Z7819,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z309,(R (R Z4415 u62 62) u126 126),Z309,Z309⟩,⟨Z1173,Z5357,Z1173,Z1173⟩,⟨Z2017,(R Z7118 u92 92),Z2017,Z2017⟩,Z3052⟩,⟨⟨Z500,Z4786,Z500,Z500⟩,⟨Z1316,(R (R Z5606 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z7406,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3337⟩,⟨⟨(R u16 Z782 16),Z4990,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u94 Z1494 94),Z6751,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u113 Z2518 113),Z7640,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩⟩,⟨⟨⟨Z172,(R (R Z4044 u62 62) u126 126),Z172,Z172⟩,⟨Z1044,Z5223,Z1044,Z1044⟩,⟨(R u38 Z1743 38),Z6979,(R u38 Z1743 38),(R u38 Z1743 38)⟩,(R u56 Z2849 56)⟩,⟨⟨Z341,Z4532,Z341,Z341⟩,⟨Z1198,Z5407,Z1198,Z1198⟩,⟨(R u56 (R u38 Z2052 38) 56),Z7200,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u107 Z547 107),Z4838,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1357 u92 92),(R (R Z5670 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2299 45),(R Z7434 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨Z894,(R (R Z5040 u62 62) u126 126),Z894,Z894⟩,⟨Z1573,Z6821,Z1573,Z1573⟩,⟨(R u113 Z2558 113),Z7678,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R Z5090 u78 78),Z960,Z960⟩,⟨Z1593,(R Z6891 u92 92),Z1593,Z1593⟩,⟨(R Z2675 u120 120),(R Z7744 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4214,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z5267,Z1111,Z1111⟩,⟨Z1863,Z7033,Z1863,Z1863⟩,Z2960⟩,⟨⟨Z383,Z4692,Z383,Z383⟩,⟨Z1233,(R (R Z5508 u62 62) u126 126),Z1233,Z1233⟩,⟨Z2175,Z7236,Z2175,Z2175⟩,Z3235⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4924,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (R Z5777 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7507,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R Z5127 u78 78),Z993,Z993⟩,⟨Z1614,Z6933,Z1614,Z1614⟩,⟨(R u56 (R u38 Z2737 38) 56),(R Z7768 u92 92),(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R u38 Z267 38),Z4378,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1149,Z5329,Z1149,Z1149⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7078,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z440 65),(R (R Z4749 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,Z5566,Z1292,Z1292⟩,⟨(R u43 Z2224 43),Z7277,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 Z729 16),Z4963,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1434,(R (R Z5872 u62 62) u126 126),Z1434,Z1434⟩,⟨(R u113 Z2506 113),(R Z7568 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,(R Z5191 u78 78),Z1009,Z1009⟩,⟨(R u94 Z1653 94),Z6958,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2831,Z7827,Z2831,Z2831⟩⟩,⟨⟨Z320,Z4424,Z320,Z320⟩,⟨Z1182,Z5367,Z1182,Z1182⟩,⟨Z2022,Z7149,Z2022,Z2022⟩,Z3067⟩,⟨⟨(R Z507 u78 78),Z4799,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,(R (R Z5623 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2251 43),Z7411,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3375⟩,⟨⟨(R u16 Z789 16),Z4996,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1500 94),Z6779,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u49 Z2527 49),(R Z7646 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,⟨Z1071,Z5232,Z1071,Z1071⟩,⟨Z1777,Z6991,Z1777,Z1777⟩,(R u56 Z2853 56)⟩,⟨⟨Z347,Z4578,Z347,Z347⟩,⟨(R u56 Z1205 56),Z5424,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u38 Z2062 38),Z7207,(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u107 Z556 107),Z4858,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,(R (R Z5691 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u45 Z2309 45),(R Z7445 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3456⟩,⟨⟨Z907,Z5046,Z907,Z907⟩,⟨Z1577,Z6826,Z1577,Z1577⟩,⟨(R u113 Z2602 113),Z7684,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5096 u78 78),Z970,Z970⟩,⟨Z1602,Z6898,Z1602,Z1602⟩,⟨(R Z2680 u120 120),(R Z7748 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4246 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1126 94),Z5282,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1873,Z7039,Z1873,Z1873⟩,Z2976⟩,⟨⟨Z392,(R (R Z4724 u62 62) u126 126),Z392,Z392⟩,⟨Z1241,(R (R Z5519 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2202,Z7246,Z2202,Z2202⟩,Z3241⟩,⟨⟨(R u45 Z628 45),Z4934,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1421,(R (R Z5805 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7512 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z5137 u78 78),Z997,Z997⟩,⟨Z1618,Z6938,Z1618,Z1618⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7800,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4394,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1156,Z5339,Z1156,Z1156⟩,⟨(R u38 Z1950 38),Z7092,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u107 Z3033 107)⟩,⟨⟨Z472,(R Z4756 u78 78),Z472,Z472⟩,⟨Z1304,(R (R Z5584 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u107 Z2230 107),Z7287,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u112 Z3300 112)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4969,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1477,Z6713,Z1477,Z1477⟩,⟨(R u113 Z2510 113),(R Z7591 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z5196,Z1031,Z1031⟩,⟨(R (R Z1676 u80 80) u92 92),Z6967,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2836 u120 120),Z7837,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z330,(R (R Z4464 u62 62) u126 126),Z330,Z330⟩,⟨Z1188,Z5373,Z1188,Z1188⟩,⟨Z2038,Z7188,Z2038,Z2038⟩,Z3074⟩,⟨⟨Z512,Z4810,Z512,Z512⟩,⟨(R u94 Z1338 94),(R (R Z5650 u62 62) u126 126),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2271 107),Z7423,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5010 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u94 Z1547 94),Z6795,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u113 Z2549 113),(R Z7650 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩⟩,⟨⟨⟨Z182,(R (R Z4114 u62 62) u126 126),Z182,Z182⟩,⟨Z1091,Z5238,Z1091,Z1091⟩,⟨Z1781,Z7012,Z1781,Z1781⟩,(R u56 Z2861 56)⟩,⟨⟨Z351,(R (R Z4583 u62 62) u126 126),Z351,Z351⟩,⟨(R u56 Z1211 56),Z5461,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2082,Z7214,Z2082,Z2082⟩,(R u45 Z3124 45)⟩,⟨⟨Z565,(R (R Z4874 u62 62) u126 126),Z565,Z565⟩,⟨Z1383,(R (R Z5707 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R Z7451 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨Z929,(R Z5058 u78 78),Z929,Z929⟩,⟨Z1581,(R Z6841 u92 92),Z1581,Z1581⟩,⟨(R u113 Z2613 113),(R Z7689 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,(R Z5102 u78 78),Z984,Z984⟩,⟨Z1606,Z6905,Z1606,Z1606⟩,⟨(R u113 Z2713 113),(R Z7754 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4290,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1132 94),(R (R Z5301 u62 62) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1880,Z7048,Z1880,Z1880⟩,(R Z2994 u126 126)⟩,⟨⟨(R Z401 u80 80),(R (R Z4732 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,(R (R Z5530 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2206,(R Z7253 u92 92),Z2206,Z2206⟩,(R Z3258 u111 111)⟩,⟨⟨(R u109 Z660 109),Z4940,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1425,(R (R Z5816 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z7527 u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨Z1622,Z6948,Z1622,Z1622⟩,⟨(R u56 Z2790 56),Z7812,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4410,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1161,Z5349,Z1161,Z1161⟩,⟨(R u38 Z1966 38),Z7110,(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u107 Z3042 107)⟩,⟨⟨Z488,Z4772,Z488,Z488⟩,⟨Z1309,Z5588,Z1309,Z1309⟩,⟨(R u107 Z2239 107),Z7291,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3322⟩,⟨⟨(R Z776 u111 111),Z4979,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1488 u30 30),Z6727,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2514 113),(R Z7633 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨(R Z1039 u92 92),(R (R Z5206 u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6975,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2841 56),Z7847,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z334,(R (R Z4508 u62 62) u126 126),Z334,Z334⟩,⟨Z1193,(R (R Z5388 u62 62) u126 126),Z1193,Z1193⟩,⟨(R Z2047 u111 111),(R Z7192 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3080⟩,⟨⟨(R u43 Z531 43),(R (R Z4824 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1350 94),Z5660,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7430,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5019 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),Z6804,(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R u113 Z2553 113),Z7668,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩⟩,⟨⟨⟨Z186,(R Z4144 u78 78),Z186,Z186⟩,⟨Z1096,Z5248,Z1096,Z1096⟩,⟨Z1807,Z7018,Z1807,Z1807⟩,(R u49 Z2902 49)⟩,⟨⟨Z356,Z4612,Z356,Z356⟩,⟨(R u56 Z1217 56),(R (R Z5479 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7225,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 Z582 16),Z4902,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1408 u92 92),(R (R Z5736 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),Z7467,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨Z933,(R Z5074 u78 78),Z933,Z933⟩,⟨Z1585,Z6860,Z1585,Z1585⟩,⟨Z2628,Z7708,Z2628,Z2628⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z957,(R Z5085 u78 78),Z957,Z957⟩,⟨Z1590,Z6887,Z1590,Z1590⟩,⟨Z2648,Z7731,Z2648,Z2648⟩⟩,⟨⟨Z191,(R (R (R Z4182 u62 62) u78 78) u126 126),Z191,Z191⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨Z1858,Z7027,Z1858,Z1858⟩,Z2942⟩,⟨⟨(R u16 Z370 16),(R (R Z4668 u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1229,(R (R Z5497 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7233,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3220⟩,⟨⟨(R Z613 u80 80),(R Z4911 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R Z5759 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2329,Z7501,Z2329,Z2329⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z5120 u78 78),Z990,Z990⟩,⟨Z1611,Z6914,Z1611,Z1611⟩,⟨(R u113 Z2725 113),(R Z7763 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z261,Z4370,Z261,Z261⟩,⟨(R u94 Z1141 94),Z5324,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1888,(R Z7072 u92 92),Z1888,Z1888⟩,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z420 1),Z4737,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1281,(R (R Z5549 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2217 43),Z7270,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3264⟩,⟨⟨(R u16 Z682 16),Z4951,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1431,(R (R Z5852 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u49 Z2496 49),Z7561,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3569⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z1006,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1006,Z1006⟩,⟨(R u16 Z1633 16),Z6954,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2807,Z7823,Z2807,Z2807⟩⟩,⟨⟨Z310,(R (R Z4416 u62 62) u126 126),Z310,Z310⟩,⟨Z1177,Z5360,Z1177,Z1177⟩,⟨Z2018,Z7124,Z2018,Z2018⟩,Z3056⟩,⟨⟨Z501,Z4790,Z501,Z501⟩,⟨Z1317,Z5614,Z1317,Z1317⟩,⟨(R u43 Z2245 43),Z7407,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3339⟩,⟨⟨(R u16 Z783 16),Z4992,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1495 94),Z6752,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u113 Z2519 113),Z7641,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩⟩,⟨⟨⟨Z173,(R Z4052 u78 78),Z173,Z173⟩,⟨Z1056,Z5224,Z1056,Z1056⟩,⟨(R u38 Z1744 38),Z6981,(R u38 Z1744 38),(R u38 Z1744 38)⟩,(R u56 Z2850 56)⟩,⟨⟨Z343,(R (R Z4546 u62 62) u126 126),Z343,Z343⟩,⟨Z1199,(R (R Z5415 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u56 Z2055 56),Z7201,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u107 Z548 107),(R (R Z4847 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5671,Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z7440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨Z904,Z5041,Z904,Z904⟩,⟨Z1574,Z6822,Z1574,Z1574⟩,⟨Z2574,Z7680,Z2574,Z2574⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R Z5091 u78 78),Z962,Z962⟩,⟨Z1599,Z6893,Z1599,Z1599⟩,⟨(R Z2676 u120 120),(R Z7745 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4216,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z5274,Z1114,Z1114⟩,⟨Z1867,Z7035,Z1867,Z1867⟩,Z2962⟩,⟨⟨Z385,(R (R Z4721 u62 62) u126 126),Z385,Z385⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨Z2176,Z7237,Z2176,Z2176⟩,Z3236⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4925,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R Z5786 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7508,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R Z5132 u78 78),Z994,Z994⟩,⟨Z1615,Z6934,Z1615,Z1615⟩,⟨(R u56 (R u38 Z2746 38) 56),Z7797,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z268,Z4380,Z268,Z268⟩,⟨Z1153,Z5333,Z1153,Z1153⟩,⟨(R u45 Z1904 45),Z7081,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z455,Z4750,Z455,Z455⟩,⟨Z1293,(R (R Z5570 u62 62) u126 126),Z1293,Z1293⟩,⟨(R u43 Z2225 43),Z7279,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u16 Z732 16),(R (R Z4964 u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1435,(R Z5989 u92 92),Z1435,Z1435⟩,⟨(R u113 Z2507 113),Z7570,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨(R u94 Z1655 94),Z6959,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨Z2833,Z7829,Z2833,Z2833⟩⟩,⟨⟨Z321,Z4458,Z321,Z321⟩,⟨Z1184,Z5370,Z1184,Z1184⟩,⟨Z2028,Z7167,Z2028,Z2028⟩,Z3070⟩,⟨⟨(R Z508 u78 78),Z4800,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1327,Z5635,Z1327,Z1327⟩,⟨(R u43 Z2252 43),Z7415,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3376⟩,⟨⟨(R u16 Z791 16),Z4999,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u94 Z1501 94),Z6781,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u49 Z2529 49),(R Z7647 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,⟨Z1083,(R (R Z5233 u62 62) u126 126),Z1083,Z1083⟩,⟨(R Z1778 u102 102),(R Z6993 u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u56 Z2855 56)⟩,⟨⟨Z348,Z4580,Z348,Z348⟩,⟨Z1206,(R (R Z5429 u62 62) u126 126),Z1206,Z1206⟩,⟨(R u56 (R u38 Z2065 38) 56),Z7210,(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,Z3105⟩,⟨⟨(R u107 Z557 107),Z4865,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1371,(R (R Z5696 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2310 45),(R Z7448 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3458⟩,⟨⟨Z908,(R (R Z5054 u62 62) u126 126),Z908,Z908⟩,⟨Z1578,Z6827,Z1578,Z1578⟩,⟨(R u113 Z2603 113),Z7685,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5099 u78 78),Z971,Z971⟩,⟨Z1603,Z6900,Z1603,Z1603⟩,⟨Z2705,(R Z7749 u92 92),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4247 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z5283 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1875,Z7041,Z1875,Z1875⟩,Z2988⟩,⟨⟨Z395,Z4726,Z395,Z395⟩,⟨Z1244,Z5521,Z1244,Z1244⟩,⟨Z2203,Z7247,Z2203,Z2203⟩,Z3244⟩,⟨⟨(R u45 Z634 45),(R (R Z4935 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,Z5806,Z1422,Z1422⟩,⟨(R u112 Z2475 112),(R Z7523 u92 92),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,(R Z5142 u78 78),Z998,Z998⟩,⟨Z1619,Z6942,Z1619,Z1619⟩,⟨(R (R Z2785 u102 102) u126 126),Z7804,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4396,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1157,Z5340,Z1157,Z1157⟩,⟨(R u38 Z1962 38),Z7094,(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u107 Z3035 107)⟩,⟨⟨Z475,(R Z4765 u78 78),Z475,Z475⟩,⟨Z1305,Z5585,Z1305,Z1305⟩,⟨(R u107 Z2233 107),Z7288,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u112 Z3309 112)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4973,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1483,Z6719,Z1483,Z1483⟩,⟨(R u113 Z2511 113),(R Z7593 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z5197,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6971,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2837 u120 120),Z7838,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z331,Z4490,Z331,Z331⟩,⟨Z1189,Z5379,Z1189,Z1189⟩,⟨Z2041,Z7189,Z2041,Z2041⟩,Z3075⟩,⟨⟨(R u43 Z519 43),(R (R Z4811 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1339 94),Z5651,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2272 107),(R Z7424 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3386⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1550 94),(R Z6796 u92 92),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2550 113),(R Z7651 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩⟩,⟨⟨⟨Z183,(R (R Z4116 u62 62) u126 126),Z183,Z183⟩,⟨Z1093,Z5244,Z1093,Z1093⟩,⟨(R Z1782 u102 102),Z7013,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u56 Z2864 56)⟩,⟨⟨Z352,(R (R Z4584 u62 62) u126 126),Z352,Z352⟩,⟨Z1213,(R (R Z5462 u62 62) u126 126),Z1213,Z1213⟩,⟨(R u112 Z2084 112),Z7215,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u45 Z3125 45)⟩,⟨⟨Z573,(R (R Z4887 u62 62) u126 126),Z573,Z573⟩,⟨Z1385,(R (R Z5715 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R Z7452 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3472⟩,⟨⟨Z930,(R Z5061 u78 78),Z930,Z930⟩,⟨Z1582,(R Z6843 u92 92),Z1582,Z1582⟩,⟨(R u113 Z2614 113),(R Z7693 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R Z5112 u78 78),Z985,Z985⟩,⟨Z1607,Z6906,Z1607,Z1607⟩,⟨(R u113 Z2714 113),(R Z7755 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4292,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1135 94),Z5302,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1882,Z7052,Z1882,Z1882⟩,(R Z2995 u126 126)⟩,⟨⟨(R Z403 u80 80),(R Z4733 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1255,Z5539,Z1255,Z1255⟩,⟨(R u43 Z2212 43),(R Z7255 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u109 Z663 109),Z4941,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1426,(R (R Z5841 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z7528 u92 92),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R Z5162 u78 78),Z1002,Z1002⟩,⟨Z1623,(R Z6949 u92 92),Z1623,Z1623⟩,⟨(R u56 Z2793 56),Z7813,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4412,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1166,(R (R Z5350 u62 62) u126 126),Z1166,Z1166⟩,⟨(R u38 Z1967 38),Z7114,(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u107 Z3044 107)⟩,⟨⟨Z489,Z4775,Z489,Z489⟩,⟨Z1310,Z5592,Z1310,Z1310⟩,⟨(R u107 Z2240 107),Z7292,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3325⟩,⟨⟨(R u16 Z778 16),Z4981,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1489 u30 30),Z6736,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2515 113),Z7635,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3595⟩⟩,⟨⟨⟨Z156,(R (R Z4041 u62 62) u126 126),Z156,Z156⟩,⟨(R Z1040 u92 92),Z5207,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6976,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2842 56),Z7848,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z335,Z4512,Z335,Z335⟩,⟨Z1195,Z5397,Z1195,Z1195⟩,⟨(R Z2048 u111 111),Z7194,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3089⟩,⟨⟨(R u43 Z532 43),Z4826,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u94 Z1351 94),(R (R Z5661 u62 62) u126 126),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2276 107),Z7431,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R Z6808 u92 92),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u113 Z2554 113),Z7669,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩⟩,⟨⟨⟨Z187,(R Z4148 u78 78),Z187,Z187⟩,⟨Z1098,Z5252,Z1098,Z1098⟩,⟨(R u107 Z1815 107),Z7019,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z358 16),(R (R Z4614 u62 62) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1219 56),Z5480,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7227,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z589,(R (R Z4903 u62 62) u126 126),Z589,Z589⟩,⟨(R Z1409 u92 92),(R (R Z5741 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2325 109),Z7479,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩,⟨⟨Z934,(R Z5075 u78 78),Z934,Z934⟩,⟨Z1586,Z6878,Z1586,Z1586⟩,⟨(R u56 Z2633 56),Z7709,(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R (R Z5086 u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,⟨Z2669,(R Z7742 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z192,(R (R (R Z4184 u62 62) u78 78) u126 126),Z192,Z192⟩,⟨Z1107,Z5265,Z1107,Z1107⟩,⟨Z1859,Z7031,Z1859,Z1859⟩,Z2946⟩,⟨⟨Z376,(R (R Z4686 u62 62) u126 126),Z376,Z376⟩,⟨Z1230,Z5498,Z1230,Z1230⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7234,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3232⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z4919 u62 62) u78 78) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (R Z5772 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7502 u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R (R (R Z5125 u62 62) u78 78) u126 126),Z991,Z991⟩,⟨Z1612,Z6916,Z1612,Z1612⟩,⟨(R u113 Z2726 113),(R Z7766 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4372,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1144,(R (R Z5325 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1889,Z7074,Z1889,Z1889⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1283,Z5550,Z1283,Z1283⟩,⟨(R u43 Z2222 43),Z7271,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z696 u30 30),Z4954,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1432,(R (R Z5860 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u49 Z2497 49),Z7563,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1007,(R Z5182 u78 78),Z1007,Z1007⟩,⟨(R u16 Z1642 16),Z6955,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2827,Z7824,Z2827,Z2827⟩⟩,⟨⟨Z315,Z4418,Z315,Z315⟩,⟨Z1178,(R (R Z5361 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2020,Z7125,Z2020,Z2020⟩,Z3063⟩,⟨⟨Z505,(R (R Z4797 u62 62) u126 126),Z505,Z505⟩,⟨Z1321,(R (R Z5615 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u43 Z2246 43),Z7408,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3372⟩,⟨⟨(R u16 Z785 16),Z4993,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u94 Z1496 94),(R Z6754 u92 92),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u113 Z2521 113),(R Z7644 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,⟨Z1065,Z5226,Z1065,Z1065⟩,⟨Z1755,Z6988,Z1755,Z1755⟩,(R u56 Z2851 56)⟩,⟨⟨Z344,(R (R Z4548 u62 62) u126 126),Z344,Z344⟩,⟨Z1201,Z5416,Z1201,Z1201⟩,⟨(R u56 Z2059 56),Z7203,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u107 Z551 107),Z4848,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1361,(R (R Z5678 u62 62) u126 126),Z1361,Z1361⟩,⟨(R u45 Z2306 45),Z7442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3454⟩,⟨⟨Z905,Z5044,Z905,Z905⟩,⟨Z1575,Z6824,Z1575,Z1575⟩,⟨(R u49 Z2576 49),Z7682,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z5093 u78 78),Z967,Z967⟩,⟨Z1600,Z6896,Z1600,Z1600⟩,⟨(R Z2677 u120 120),(R Z7746 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u30 30),(R (R Z5275 u62 62) u126 126),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1869,Z7036,Z1869,Z1869⟩,Z2970⟩,⟨⟨Z386,(R (R Z4722 u62 62) u126 126),Z386,Z386⟩,⟨Z1238,Z5510,Z1238,Z1238⟩,⟨Z2177,(R Z7238 u92 92),Z2177,Z2177⟩,Z3237⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨Z1419,(R (R Z5788 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7510,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,(R Z5135 u78 78),Z995,Z995⟩,⟨Z1616,Z6935,Z1616,Z1616⟩,⟨(R u56 (R u38 Z2750 38) 56),Z7798,(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z276,Z4386,Z276,Z276⟩,⟨Z1154,Z5337,Z1154,Z1154⟩,⟨(R u109 Z1931 109),(R Z7085 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z459,(R Z4753 u78 78),Z459,Z459⟩,⟨Z1301,(R (R Z5575 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u107 Z2228 107),Z7280,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u112 Z3296 112)⟩,⟨⟨Z750,Z4965,Z750,Z750⟩,⟨Z1437,(R Z6309 u92 92),Z1437,Z1437⟩,⟨(R u113 Z2508 113),Z7574,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5194,Z1019,Z1019⟩,⟨Z1660,(R Z6961 u92 92),Z1660,Z1660⟩,⟨(R Z2834 u120 120),Z7831,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z328,Z4460,Z328,Z328⟩,⟨Z1186,(R (R Z5371 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2029,Z7171,Z2029,Z2029⟩,Z3071⟩,⟨⟨(R Z510 u78 78),Z4801,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1328 u30 30),(R (R Z5636 u62 62) u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7419,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3378⟩,⟨⟨(R u16 Z794 16),(R (R Z5000 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1518,Z6788,Z1518,Z1518⟩,⟨(R u49 Z2530 49),(R Z7648 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩⟩,⟨⟨⟨Z180,Z4084,Z180,Z180⟩,⟨Z1089,Z5235,Z1089,Z1089⟩,⟨(R Z1779 u102 102),(R Z6997 u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u56 Z2856 56)⟩,⟨⟨Z349,(R (R Z4581 u62 62) u126 126),Z349,Z349⟩,⟨(R u56 Z1208 56),(R (R Z5441 u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2068 56),Z7211,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z558 107),(R (R Z4866 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1381,Z5697,Z1381,Z1381⟩,⟨(R u45 Z2311 45),(R Z7449 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨Z920,Z5055,Z920,Z920⟩,⟨Z1579,Z6828,Z1579,Z1579⟩,⟨(R u113 Z2604 113),Z7686,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R (R Z5100 u62 62) u78 78) u126 126),Z979,Z979⟩,⟨Z1604,Z6902,Z1604,Z1604⟩,⟨(R u113 Z2708 113),(R Z7750 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4248 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 Z1129 94),(R (R Z5296 u62 62) u126 126),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1876,Z7042,Z1876,Z1876⟩,Z2992⟩,⟨⟨Z398,Z4728,Z398,Z398⟩,⟨(R Z1251 u120 120),Z5526,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2204,(R Z7249 u92 92),Z2204,Z2204⟩,Z3246⟩,⟨⟨(R u109 Z657 109),Z4938,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1423,(R (R Z5814 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u112 Z2478 112),(R Z7524 u92 92),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R (R Z5146 u62 62) u78 78) u126 126),Z999,Z999⟩,⟨Z1620,Z6943,Z1620,Z1620⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7805,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4398,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1158,Z5342,Z1158,Z1158⟩,⟨(R u38 Z1964 38),Z7107,(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u107 Z3037 107)⟩,⟨⟨Z478,(R (R (R Z4766 u62 62) u78 78) u126 126),Z478,Z478⟩,⟨Z1306,(R (R Z5586 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u107 Z2234 107),Z7289,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4977 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1484,(R Z6721 u92 92),Z1484,Z1484⟩,⟨(R u113 Z2512 113),Z7608,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u92 92),Z5198,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6972 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2838 u120 120),Z7839,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z332,Z4492,Z332,Z332⟩,⟨Z1190,(R (R Z5380 u62 62) u126 126),Z1190,Z1190⟩,⟨(R Z2043 u111 111),Z7190,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3077⟩,⟨⟨(R u43 Z522 43),Z4812,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1340 94),(R (R Z5652 u62 62) u126 126),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7426,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 Z1556 94),Z6799,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2551 113),Z7663,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,⟨Z1094,(R (R Z5245 u62 62) u126 126),Z1094,Z1094⟩,⟨Z1784,Z7016,Z1784,Z1784⟩,(R u56 Z2865 56)⟩,⟨⟨Z353,Z4588,Z353,Z353⟩,⟨(R u56 Z1214 56),(R (R Z5471 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u112 Z2093 112),(R Z7217 u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z576 16),(R (R Z4892 u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1403,(R (R Z5723 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z7464,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩,⟨⟨Z931,(R Z5070 u78 78),Z931,Z931⟩,⟨Z1583,(R Z6844 u92 92),Z1583,Z1583⟩,⟨(R u113 Z2616 113),(R Z7695 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R (R Z5113 u62 62) u78 78) u126 126),Z986,Z986⟩,⟨Z1608,Z6909,Z1608,Z1608⟩,⟨(R u113 Z2718 113),(R Z7756 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4306 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1136 94),(R (R Z5310 u62 62) u126 126),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1884,Z7068,Z1884,Z1884⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z404 u80 80),Z4734,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1260,(R (R Z5540 u62 62) u126 126),Z1260,Z1260⟩,⟨(R u43 Z2213 43),(R Z7256 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u109 Z664 109),Z4942,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1428,Z5842,Z1428,Z1428⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R Z7529 u92 92),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1003,Z1003⟩,⟨Z1624,Z6951,Z1624,Z1624⟩,⟨(R u56 Z2795 56),Z7817,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z300,(R (R Z4413 u62 62) u126 126),Z300,Z300⟩,⟨Z1167,Z5352,Z1167,Z1167⟩,⟨(R u38 Z1969 38),Z7116,(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R u107 Z3045 107)⟩,⟨⟨Z495,(R (R Z4782 u62 62) u126 126),Z495,Z495⟩,⟨Z1311,Z5595,Z1311,Z1311⟩,⟨(R (R u107 Z2241 107) u111 111),Z7399,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3328⟩,⟨⟨(R u16 Z779 16),Z4988,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1490 u30 30),Z6747,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2516 113),Z7636,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3610⟩⟩,⟨⟨⟨Z159,(R (R Z4042 u62 62) u126 126),Z159,Z159⟩,⟨(R Z1041 u92 92),Z5219,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1731,Z6977,Z1731,Z1731⟩,⟨(R u56 Z2844 56),Z7850,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z336,Z4516,Z336,Z336⟩,⟨Z1196,(R (R Z5401 u62 62) u126 126),Z1196,Z1196⟩,⟨Z2049,Z7198,Z2049,Z2049⟩,Z3092⟩,⟨⟨(R u107 Z542 107),Z4835,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1352 94),Z5662,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2277 107),Z7432,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5028,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),Z6818,(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R u113 Z2556 113),Z7670,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3674⟩⟩,⟨⟨⟨Z188,(R Z4152 u78 78),Z188,Z188⟩,⟨Z1099,Z5255,Z1099,Z1099⟩,⟨(R u107 Z1819 107),Z7021,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z361 16),(R (R Z4616 u62 62) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1220 56),Z5491,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7228 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z593,(R Z4905 u78 78),Z593,Z593⟩,⟨(R Z1410 u92 92),Z5742,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2326 109),Z7483,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨Z936,(R Z5076 u78 78),Z936,Z936⟩,⟨Z1587,Z6883,Z1587,Z1587⟩,⟨(R u56 Z2645 56),Z7711,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R Z5087 u78 78),Z959,Z959⟩,⟨Z1592,Z6890,Z1592,Z1592⟩,⟨Z2674,(R Z7743 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z193,(R Z4188 u78 78),Z193,Z193⟩,⟨Z1108,(R (R Z5266 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1862,Z7032,Z1862,Z1862⟩,Z2949⟩,⟨⟨Z380,(R (R Z4688 u62 62) u126 126),Z380,Z380⟩,⟨Z1232,(R (R Z5506 u62 62) u126 126),Z1232,Z1232⟩,⟨Z2155,Z7235,Z2155,Z2155⟩,Z3234⟩,⟨⟨(R Z615 u92 92),Z4922,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,Z5773,Z1416,Z1416⟩,⟨(R u45 Z2336 45),Z7505,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z992,(R Z5126 u78 78),Z992,Z992⟩,⟨Z1613,Z6932,Z1613,Z1613⟩,⟨Z2734,(R Z7767 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u38 Z263 38),Z4374,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1148,Z5328,Z1148,Z1148⟩,⟨Z1890,Z7077,Z1890,Z1890⟩,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z437 65),Z4739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,(R (R Z5557 u62 62) u126 126),Z1286,Z1286⟩,⟨(R u43 Z2223 43),Z7275,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3271⟩,⟨⟨Z724,Z4959,Z724,Z724⟩,⟨Z1433,(R (R Z5862 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u49 Z2505 49),Z7565,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1008,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1008,Z1008⟩,⟨(R Z1647 u30 30),Z6956,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨Z2830,Z7826,Z2830,Z2830⟩⟩,⟨⟨Z318,Z4420,Z318,Z318⟩,⟨Z1181,Z5362,Z1181,Z1181⟩,⟨Z2021,(R Z7134 u92 92),Z2021,Z2021⟩,Z3065⟩,⟨⟨(R Z506 u78 78),Z4798,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,Z5622,Z1322,Z1322⟩,⟨(R u43 Z2250 43),Z7410,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3373⟩,⟨⟨(R u16 Z788 16),Z4995,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u94 Z1497 94),Z6760,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u49 Z2526 49),(R Z7645 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,⟨Z1070,Z5229,Z1070,Z1070⟩,⟨Z1772,Z6989,Z1772,Z1772⟩,(R u56 Z2852 56)⟩,⟨⟨Z346,Z4552,Z346,Z346⟩,⟨Z1204,(R (R Z5417 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u56 (R u38 Z2061 38) 56),(R Z7205 u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u107 Z554 107),(R (R Z4857 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,Z5679,Z1362,Z1362⟩,⟨(R u45 Z2307 45),Z7443,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3455⟩,⟨⟨Z906,(R (R Z5045 u62 62) u126 126),Z906,Z906⟩,⟨Z1576,Z6825,Z1576,Z1576⟩,⟨(R u49 Z2588 49),Z7683,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z5095 u78 78),Z968,Z968⟩,⟨Z1601,Z6897,Z1601,Z1601⟩,⟨(R Z2679 u120 120),(R Z7747 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4245 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1123 94),Z5279,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1870,Z7038,Z1870,Z1870⟩,Z2975⟩,⟨⟨Z389,(R (R Z4723 u62 62) u126 126),Z389,Z389⟩,⟨Z1239,Z5518,Z1239,Z1239⟩,⟨Z2178,Z7244,Z2178,Z2178⟩,Z3239⟩,⟨⟨(R u45 Z622 45),Z4930,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1420,(R (R Z5800 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7511,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,(R (R (R Z5136 u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1617,(R Z6936 u92 92),Z1617,Z1617⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7799,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z285,Z4388,Z285,Z285⟩,⟨Z1155,(R (R Z5338 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z1939 u102 102),Z7091,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u107 Z3031 107)⟩,⟨⟨Z471,(R Z4755 u78 78),Z471,Z471⟩,⟨Z1302,Z5576,Z1302,Z1302⟩,⟨(R u107 Z2229 107),Z7283,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3297⟩,⟨⟨Z767,Z4967,Z767,Z767⟩,⟨Z1466,Z6609,Z1466,Z1466⟩,⟨(R u113 Z2509 113),Z7576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5195,Z1025,Z1025⟩,⟨(R u94 Z1666 94),Z6965,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R Z2835 u120 120),Z7833,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z329,(R (R Z4462 u62 62) u126 126),Z329,Z329⟩,⟨Z1187,Z5372,Z1187,Z1187⟩,⟨Z2032,Z7172,Z2032,Z2032⟩,Z3073⟩,⟨⟨(R Z511 u78 78),Z4806,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1330 u30 30),(R (R Z5641 u62 62) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2270 107),Z7421,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3382⟩,⟨⟨(R u16 Z798 16),Z5001,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u94 Z1546 94),Z6794,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2531 49),(R Z7649 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,⟨Z1090,Z5237,Z1090,Z1090⟩,⟨(R Z1780 u102 102),(R Z6998 u92 92),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u56 Z2859 56)⟩,⟨⟨Z350,(R (R Z4582 u62 62) u126 126),Z350,Z350⟩,⟨(R u56 Z1210 56),(R (R Z5452 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u112 Z2080 112),Z7212,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u45 Z3121 45)⟩,⟨⟨Z559,Z4869,Z559,Z559⟩,⟨Z1382,(R (R Z5705 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R Z7450 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3464⟩,⟨⟨Z923,(R (R Z5056 u62 62) u126 126),Z923,Z923⟩,⟨Z1580,(R Z6840 u92 92),Z1580,Z1580⟩,⟨(R u113 Z2605 113),Z7687,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,(R Z5101 u78 78),Z983,Z983⟩,⟨Z1605,Z6903,Z1605,Z1605⟩,⟨(R u113 Z2712 113),(R Z7753 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4258,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1130 94),Z5300,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1879,(R Z7043 u92 92),Z1879,Z1879⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z400 u80 80),(R (R Z4730 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u120 120),Z5529,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2205,(R Z7251 u92 92),Z2205,Z2205⟩,Z3252⟩,⟨⟨(R u109 Z659 109),Z4939,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1424,Z5815,Z1424,Z1424⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z7526 u92 92),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,(R Z5151 u78 78),Z1000,Z1000⟩,⟨Z1621,Z6947,Z1621,Z1621⟩,⟨Z2787,Z7808,Z2787,Z2787⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4400,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1160,Z5346,Z1160,Z1160⟩,⟨(R u38 Z1965 38),(R Z7108 u92 92),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u107 Z3041 107)⟩,⟨⟨Z480,Z4768,Z480,Z480⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R u107 Z2238 107),Z7290,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3321⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4978,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1487 u30 30),Z6723,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2513 113),Z7628,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u92 92),Z5202,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6974,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2839,Z7845,Z2839,Z2839⟩⟩,⟨⟨Z333,(R (R Z4506 u62 62) u126 126),Z333,Z333⟩,⟨Z1192,Z5384,Z1192,Z1192⟩,⟨(R Z2044 u111 111),Z7191,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3078⟩,⟨⟨(R u43 Z528 43),Z4823,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1343,Z5657,Z1343,Z1343⟩,⟨(R u112 (R u107 Z2274 107) 112),Z7429,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5018,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),Z6801,(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u113 Z2552 113),Z7664,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩⟩,⟨⟨⟨Z185,(R Z4136 u78 78),Z185,Z185⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R u43 Z1789 43),Z7017,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2866 56)⟩,⟨⟨(R u16 Z355 16),Z4600,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u56 Z1216 56),Z5478,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2098 u102 102) u120 120),Z7223,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z577 16),(R (R Z4901 u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1407 u92 92),Z5732,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z7465,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩,⟨⟨Z932,(R (R (R Z5071 u62 62) u78 78) u126 126),Z932,Z932⟩,⟨Z1584,(R Z6846 u92 92),Z1584,Z1584⟩,⟨(R u113 Z2617 113),(R Z7696 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R Z5115 u78 78),Z988,Z988⟩,⟨Z1609,Z6910,Z1609,Z1609⟩,⟨(R u113 Z2719 113),(R Z7757 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R (R Z4362 u62 62) u126 126),Z244,Z244⟩,⟨(R u94 Z1138 94),Z5311,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1885,Z7070,Z1885,Z1885⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z405 u80 80),Z4735,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,Z5544,Z1278,Z1278⟩,⟨(R u43 Z2214 43),Z7268,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3262 u111 111)⟩,⟨⟨(R Z665 u78 78),Z4949,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,(R (R Z5850 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7542,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R Z5175 u78 78),Z1004,Z1004⟩,⟨Z1625,Z6952,Z1625,Z1625⟩,⟨(R u56 Z2796 56),Z7818,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z308,(R (R Z4414 u62 62) u126 126),Z308,Z308⟩,⟨Z1170,Z5353,Z1170,Z1170⟩,⟨Z1996,Z7117,Z1996,Z1996⟩,Z3047⟩,⟨⟨Z499,Z4785,Z499,Z499⟩,⟨Z1315,(R (R Z5596 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2242,(R Z7401 u92 92),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R u16 Z780 16),(R (R Z4989 u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1493 94),Z6750,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u113 Z2517 113),Z7639,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩⟩,⟨⟨⟨Z161,(R (R Z4043 u62 62) u126 126),Z161,Z161⟩,⟨Z1042,(R (R Z5220 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u38 Z1742 38),Z6978,(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u56 Z2847 56)⟩,⟨⟨Z340,Z4520,Z340,Z340⟩,⟨Z1197,(R (R Z5406 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u38 Z2050 38),Z7199,(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z3099⟩,⟨⟨(R u107 Z545 107),(R (R Z4836 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1353,Z5669,Z1353,Z1353⟩,⟨(R u107 Z2278 107),Z7433,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5036,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,(R Z6819 u92 92),Z1572,Z1572⟩,⟨(R u113 Z2557 113),Z7675,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3675⟩⟩,⟨⟨⟨Z189,(R Z4166 u78 78),Z189,Z189⟩,⟨Z1101,(R (R Z5256 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1833,Z7023,Z1833,Z1833⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z364 16),Z4620,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1221 56),(R (R Z5492 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7230,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z606,(R Z4906 u78 78),Z606,Z606⟩,⟨(R Z1411 u92 92),(R (R Z5750 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2327 109),Z7484,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3498⟩,⟨⟨Z941,(R Z5077 u78 78),Z941,Z941⟩,⟨Z1588,Z6884,Z1588,Z1588⟩,⟨(R u56 Z2646 56),Z7717,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26144 ok26144)
