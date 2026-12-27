import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s15669 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 927843783054671916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 565315) (lf 16040911055) (lf 107214598045750)) (node (node (lf 13691363460) (lf 8264979114614571089974) (lf 13691363460) (lf 13691363460)) (lf 8781650092566125297862) (lf 137455329968316) (lf 139646432772112)) (node (node (lf 10478020865789331144716) (lf 882782498349154316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8120901657) (lf 3375433) (lf 123155503644696)) (node (node (lf 1958031) (lf 8781505939988143390732) (lf 1958031) (lf 1958031)) (lf 1990851) (lf 136347495456784) (lf 100066161770526))) (node (node (node (lf 4630585349) (lf 1117009263874179116) (lf 4630585349) (lf 4630585349)) (lf 8412634141899923931268) (lf 7852679219) (lf 109964249595968)) (node (node (lf 10035389073414974177288) (lf 9150539923744552026166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 123709085573325) (lf 8120967233) (lf 15033171984)) (node (node (lf 123705863954585) (lf 6936615357632695353352) (lf 123705863954585) (lf 123705863954585)) (lf 1007643) (lf 3473749) (lf 900806791724777500)) (node (node (lf 66524816023607) (lf 7674611236765148987428) (lf 66524816023607) (lf 66524816023607)) (lf 15369543845) (lf 107212987154460) (lf 9371846796239801221150))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 128106595131529) (lf 17114800375) (lf 1117004870861127756)) (node (node (lf 116558434312338) (lf 954873077803057216) (lf 116558434312338) (lf 116558434312338)) (lf 102762974726248130400632900) (lf 3522841) (lf 139646432968720)) (node (node (lf 125355399856260) (lf 8560226073697495678984) (lf 125355399856260) (lf 125355399856260)) (lf 6241755165) (lf 3162467) (lf 13825064988)) (node (node (lf 1548349) (lf 8781496947082539794470) (lf 1548349) (lf 1548349)) (lf 16712016103) (lf 107212987432990) (lf 109955995140136))) (node (node (node (lf 10403029131) (lf 113263388508236) (lf 10403029131) (lf 10403029131)) (lf 100344237589254090412032012) (lf 2056315) (lf 954846689523597328)) (node (node (lf 10330573028832560971784) (lf 9371954905720602493000) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1777815) (lf 3326247) (lf 10200875032)) (node (node (lf 33538124898341) (lf 6936723446222775697420) (lf 33538124898341) (lf 33538124898341)) (lf 12986944728738600517712) (lf 3359103) (lf 1144026463994478620)) (node (node (lf 12819325111) (lf 8707800054874742849596) (lf 12819325111) (lf 12819325111)) (lf 9224444023324234301610) (lf 1335340) (lf 1144037459110920232)))) (node (node (node (node (lf 1335429) (lf 918844280247222316) (lf 1335429) (lf 1335429)) (lf 1663171) (lf 1958095) (lf 954870335600754742)) (node (node (lf 43431850270727) (lf 7527172402059630149686) (lf 43431850270727) (lf 43431850270727)) (lf 8781650092016033906830) (lf 2089087) (lf 109955994976272)) (node (node (lf 10478164998020038557708) (lf 116009215361044) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 14564368537) (lf 3539273) (lf 9150422813661565763608)) (node (node (lf 102816619585683) (lf 6936723447322287325198) (lf 102816619585683) (lf 102816619585683)) (lf 7047258149) (lf 107212584484888) (lf 112160789856286))) (node (node (node (lf 11074084997) (lf 1144050653250650156) (lf 11074084997) (lf 11074084997)) (lf 98531217785703672605851654) (lf 1675405039932162148) (lf 136352529055808)) (node (node (lf 1543675923) (lf 7527172404258653405242) (lf 1543675923) (lf 1543675923)) (lf 123709085556937) (lf 3350935) (lf 1116992771199516688)) (node (node (lf 15033704600) (lf 8781397851398063046664) (lf 15033704600) (lf 15033704600)) (lf 1810587) (lf 3539287) (lf 4295295004)) (node (node (lf 66524816023577) (lf 7010609514903689986084) (lf 66524816023577) (lf 66524816023577)) (lf 7449927719) (lf 107214597963804) (lf 9371873817837565493278))) (node (node (node (lf 13745036271623) (lf 139650460008506) (lf 13745036271623) (lf 13745036271623)) (lf 8560262142083443769480) (lf 16577880247) (lf 1008922877850550356)) (node (node (lf 1677910035) (lf 1117004865827602496) (lf 1677910035) (lf 1677910035)) (lf 8117540287063797563540) (lf 3473693) (lf 1117004865827602448)) (node (node (lf 31338833174565) (lf 7010429357724455305228) (lf 31338833174565) (lf 31338833174565)) (lf 14832804045) (lf 3228009) (lf 17046683676)) (node (node (lf 35738221912093) (lf 7674692304856976687146) (lf 35738221912093) (lf 35738221912093)) (lf 1117020816129425608) (lf 1008895937332641822) (lf 123151745286184))) (node (node (node (lf 13624270987) (lf 139651667968076) (lf 13624270987) (lf 13624270987)) (lf 130306960629957) (lf 2056435) (lf 102258473926672)) (node (node (lf 972865490711134344) (lf 9372062994310682837068) (lf 972865490711134344) (lf 972865490711134344)) (lf 2023575) (lf 3359031) (lf 900803493190008856)) (node (node (lf 59927477723179) (lf 7674611223571009454092) (lf 59927477723179) (lf 59927477723179)) (lf 1013431976714764448) (lf 13086457872) (lf 1144037459110920220)) (node (node (lf 17114325179) (lf 8781713131959281877052) (lf 17114325179) (lf 17114325179)) (lf 1941733) (lf 13087752250) (lf 13422362668)))) (node (node (node (node (lf 1335431) (lf 1144024264971190316) (lf 1335431) (lf 1335431)) (lf 42336097181701) (lf 1958125) (lf 107214866481210)) (node (node (lf 113810124955787) (lf 7600977392753112088630) (lf 113810124955787) (lf 113810124955787)) (lf 44535523155985) (lf 140204310388927) (lf 136347495268368)) (node (node (lf 10551960982613777399822) (lf 6567671468958578475016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16711885001) (lf 3490125) (lf 9150503878454858579992)) (node (node (lf 93696104730989123407855638) (lf 8707709957593427836942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 878304192119652376) (lf 136350046027806))) (node (node (node (lf 13221601413) (lf 113261912113206) (lf 13221601413) (lf 13221601413)) (lf 8486430125394151096454) (lf 16712114389) (lf 954873085252239432)) (node (node (lf 1220629) (lf 9150503897146556252218) (lf 1220629) (lf 1220629)) (lf 1008921229322191048) (lf 3440913) (lf 918836583665713168)) (node (node (lf 417827) (lf 1044909887320424456) (lf 417827) (lf 417827)) (lf 2056347) (lf 3539291) (lf 360476)) (node (node (lf 94905178124558541550665754) (lf 8707709969688055742500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15503777959) (lf 112163272884252) (lf 9371954882630858309662))) (node (node (node (lf 40134926016521) (lf 14227767360) (lf 40134926016521) (lf 40134926016521)) (lf 13893214411) (lf 2039929) (lf 1117015865977405536)) (node (node (lf 10671562903) (lf 1117009263874179136) (lf 10671562903) (lf 10671562903)) (lf 680007) (lf 3408159) (lf 1144050653250650128)) (node (node (lf 57728185999399) (lf 882793497290637324) (lf 57728185999399) (lf 57728185999399)) (lf 778319) (lf 3342703) (lf 116553870213148)) (node (node (lf 35738356244511) (lf 8707718980185845383210) (lf 35738356244511) (lf 35738356244511)) (lf 7181262891) (lf 1116999920575774750) (lf 954873077803057192))) (node (node (node (lf 24740957921293) (lf 123159530176596) (lf 24740957921293) (lf 24740957921293)) (lf 8707854109071898083468) (lf 17114816747) (lf 86864371630096)) (node (node (lf 1946378259) (lf 9150593983432754987092) (lf 1946378259) (lf 1946378259)) (lf 5973385289) (lf 3375425) (lf 1143997876691894296)) (node (node (lf 59926403915789) (lf 1062926485121597452) (lf 59926403915789) (lf 59926403915789)) (lf 106994141370981130044981282) (lf 1597456) (lf 837756396002181150)) (node (lf 140200551833759) (lf 69826438324303) (lf 14228676692) (lf 17046683692)))) (node (node (node (node (lf 1597579) (lf 1144026463994478636) (lf 1597579) (lf 1597579)) (lf 125908377215173) (lf 1941737) (lf 1116994973108994106)) (node (node (lf 9346855575561) (lf 7822347328837284118582) (lf 9346855575561) (lf 9346855575561)) (lf 53331750395977) (lf 1148553160883421374) (lf 13422362640)) (node (node (lf 8191210140627843104918) (lf 7231754255613330292744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1007709) (lf 3539279) (lf 9371900836136794882072)) (node (node (lf 1107989974220062870) (lf 6936723459416915230756) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906676933) (lf 954870333587488792) (lf 9150422816960100646942))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99135164195684672269221896) (lf 8121147447) (lf 927853686511222860)) (node (node (lf 117108257235091) (lf 9371954898024021098554) (lf 117108257235091) (lf 117108257235091)) (lf 1745107) (lf 3408153) (lf 112155286831120)) (node (node (lf 1466531) (lf 8560136001704948105224) (lf 1466531) (lf 1466531)) (lf 6510321741) (lf 3440993) (lf 12482723868)) (node (node (lf 138001394393259) (lf 846767993437749286) (lf 138001394393259) (lf 138001394393259)) (lf 13282196222757368004648) (lf 136352529055772) (lf 524328))) (node (node (node (lf 109961364447366) (lf 112163608428616) (lf 109961364447366) (lf 109961364447366)) (lf 59928820162629) (lf 136905708437720) (lf 83564762955792)) (node (node (lf 10330428896601853558792) (lf 9371864833728054919240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103367511432038938879508502) (lf 3522847) (lf 86871619387416)) (node (node (lf 57727112224777) (lf 6936714439023520940044) (lf 57727112224777) (lf 57727112224777)) (lf 1827023) (lf 3449251) (lf 927851479636181020)) (node (node (lf 69823350956063) (lf 8707718990081450033212) (lf 69823350956063) (lf 69823350956063)) (lf 16846282987) (lf 13086752808) (lf 1008919572671741992))) (node (node (node (lf 9463480452) (lf 139653010145376) (lf 9463480452) (lf 9463480452)) (lf 100948774286038799349235726) (lf 16846332093) (lf 102258474024976)) (node (node (lf 10671579283) (lf 950340894631034892) (lf 10671579283) (lf 10671579283)) (lf 8120967257) (lf 3506497) (lf 109961363914776)) (node (node (lf 1564839) (lf 8560136003903971360780) (lf 1564839) (lf 1564839)) (lf 1876163) (lf 112163272884240) (lf 927828389891768350)) (node (lf 4362592313) (lf 1648386740300070990) (lf 16644595832) (lf 1116992771199516716))))) (node (node (node (node (node (lf 1106053) (lf 1008908577555300396) (lf 1106053) (lf 1106053)) (lf 581699) (lf 1958119) (lf 900827140072210486)) (node (node (lf 1171471) (lf 9150422830154240180278) (lf 1171471) (lf 1171471)) (lf 8191291231262545068174) (lf 137455329837244) (lf 360464)) (node (node (lf 10478164980977407000588) (lf 1062926485121818636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15101272277) (lf 3408201) (lf 136349643374616)) (node (node (lf 12819193999) (lf 7674728317161321299980) (lf 12819193999) (lf 12819193999)) (lf 1597603) (lf 136352529055760) (lf 102265185058846))) (node (node (node (lf 1409392645) (lf 1144030862041055276) (lf 1409392645) (lf 1409392645)) (lf 8412670170696942895236) (lf 16443662515) (lf 112163272884288)) (node (node (lf 1225023080250851340) (lf 9371900852629469298742) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 14027448525) (lf 3252619) (lf 16643981328)) (node (node (lf 10805821592) (lf 6936714436824497684488) (lf 10805821592) (lf 10805821592)) (lf 104576584825608356753915930) (lf 3539285) (lf 954849988058529820)) (node (node (lf 66524279136281) (lf 8707628904894762926116) (lf 66524279136281) (lf 66524279136281)) (lf 7449944167) (lf 1335324) (lf 9150503881753393463326))) (node (node (node (lf 11208302727) (lf 116560715481146) (lf 11208302727) (lf 11208302727)) (lf 8560262142083443769540) (lf 16712130791) (lf 1144026466477916236)) (node (node (lf 116558232961156) (lf 1008916274136809536) (lf 116558232961156) (lf 116558232961156)) (lf 102762089264516544363790356) (lf 3375389) (lf 954873077803057168)) (node (node (lf 10847144904496058220550) (lf 8781695088973470040072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15101305045) (lf 3309923) (lf 14227767324)) (node (node (lf 35738222026797) (lf 1062942977796014122) (lf 35738222026797) (lf 35738222026797)) (lf 16712016101) (lf 900827138461597726) (lf 112155286831144))) (node (node (node (lf 11476770955) (lf 116561923440716) (lf 11476770955) (lf 11476770955)) (lf 100344827939109294114947084) (lf 8523833451) (lf 1116976278524854288)) (node (node (lf 720660063086346376) (lf 9372062992111659581512) (lf 720660063086346376) (lf 720660063086346376)) (lf 2023647) (lf 3309867) (lf 954846689523728408)) (node (node (lf 24741897609229) (lf 765688906225369100) (lf 24741897609229) (lf 24741897609229)) (lf 123709890896033) (lf 3383707) (lf 1117005965339246620)) (node (node (lf 105015911309471) (lf 8781587031169715273788) (lf 105015911309471) (lf 105015911309471)) (lf 1941613) (lf 1597484) (lf 1144050653250650152)))) (node (node (node (node (lf 1597573) (lf 927851479636181036) (lf 1597573) (lf 1597573)) (lf 1613893) (lf 17114718443) (lf 1008913531129298998)) (node (node (lf 43432789811215) (lf 7600959378354602573878) (lf 43432789811215) (lf 43432789811215)) (lf 1712209) (lf 8523833455) (lf 112155286667280)) (node (node (lf 1302559) (lf 855787288863948860) (lf 1302559) (lf 1302559)) (lf 15101272265) (lf 3375437) (lf 900803493190172696)) (node (node (lf 133603213631667) (lf 6936741461720796839950) (lf 133603213631667) (lf 133603213631667)) (lf 7315693637) (lf 878288798956634136) (lf 113260301500446))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 13893181639) (lf 16712114419) (lf 139651063988288)) (node (node (lf 3422773267) (lf 9150485882748046737466) (lf 3422773267) (lf 3422773267)) (lf 14027432137) (lf 3547567) (lf 1144014369366392848)) (node (node (lf 303139) (lf 6936741458422261956616) (lf 303139) (lf 303139)) (lf 2056403) (lf 3359067) (lf 123151745089564)) (node (node (lf 66524279021593) (lf 7231970443788607258660) (lf 66524279021593) (lf 66524279021593)) (lf 6912794663) (lf 107214866432028) (lf 8265096195010743402526))) (node (node (node (lf 13745036271621) (lf 13422362688) (lf 13745036271621) (lf 13745036271621)) (lf 1663051) (lf 17114783975) (lf 1117009266760155220)) (node (node (lf 2080579607) (lf 1144026463994478656) (lf 2080579607) (lf 2080579607)) (lf 9003002018649834406036) (lf 3490077) (lf 1144026463994478608)) (node (node (lf 22542605918217) (lf 7231790286609372577804) (lf 22542605918217) (lf 22542605918217)) (lf 1810645) (lf 3342697) (lf 1116992771199516700)) (node (node (lf 1548474) (lf 8560136020396645777450) (lf 1548474) (lf 1548474)) (lf 7449976939) (lf 1008913529518686238) (lf 136347495432232))) (node (node (node (lf 13624500363) (lf 116562057658446) (lf 13624500363) (lf 13624500363)) (lf 8707854109071898132676) (lf 2056427) (lf 109955994845200)) (node (node (lf 972865490711117960) (lf 9150539936938691559502) (lf 972865490711117960) (lf 972865490711117960)) (lf 9076798002143725928598) (lf 3359035) (lf 918817891967926296)) (node (node (lf 59926403964941) (lf 8707628891700623392780) (lf 59926403964941) (lf 59926403964941)) (lf 1013431976714698912) (lf 107212987154448) (lf 1144050653250650140)) (node (lf 140200551866527) (lf 1941709) (lf 1335360) (lf 13825065004)))) (node (node (node (node (lf 1597575) (lf 927853678659469356) (lf 1597575) (lf 1597575)) (lf 46734412128261) (lf 1958121) (lf 900827140340645946)) (node (node (lf 10671480967) (lf 7822338321638029361206) (lf 10671480967) (lf 10671480967)) (lf 53331750412361) (lf 1148555360443678942) (lf 139646432804880)) (node (node (lf 10551960982613777367054) (lf 630578718380752904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 14564270233) (lf 3359055) (lf 9371864807339775852568)) (node (node (lf 93696104703966975552176150) (lf 8781496933888400261134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638241477) (lf 107212584779800) (lf 139648580960286))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (lf 44535120437257) (lf 136905641205973) (lf 1008916280780783688)) (node (node (lf 46731190509587) (lf 9371864826031473524794) (lf 46731190509587) (lf 46731190509587)) (lf 696403) (lf 3457297) (lf 1116994970222805008)) (node (node (lf 1351843) (lf 1071931485487300616) (lf 1351843) (lf 1351843)) (lf 9224371956932425629850) (lf 3318163) (lf 100059182366748)) (node (node (lf 94905178124558541550600218) (lf 8781496945983028166692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870068535266164902) (lf 116559171977244) (lf 9372062969021915398174))) (node (node (node (lf 40134926082057) (lf 15033172032) (lf 40134926082057) (lf 40134926082057)) (lf 15772262603) (lf 113643491687329514818043960) (lf 1144037461594194016)) (node (node (lf 12282175639) (lf 1144030862041055296) (lf 12282175639) (lf 12282175639)) (lf 679959) (lf 3440927) (lf 10200776728)) (node (node (lf 57727112241161) (lf 936836692819181580) (lf 57727112241161) (lf 57727112241161)) (lf 1040479) (lf 3482023) (lf 123151745286172)) (node (node (lf 69823350956091) (lf 936852081955274808) (lf 69823350956091) (lf 69823350956091)) (lf 16846266603) (lf 1144003926154002462) (lf 1008916274136809512))) (node (node (node (lf 42333143965709) (lf 136353669906516) (lf 42333143965709) (lf 42333143965709)) (lf 61028331806735) (lf 17114816699) (lf 10603446288)) (node (node (lf 1946378251) (lf 9371954912317672259668) (lf 1946378251) (lf 1946378251)) (lf 8120901717) (lf 3408193) (lf 100065759117336)) (node (node (lf 59927477723149) (lf 7010609501709550452748) (lf 59927477723149) (lf 59927477723149)) (lf 1892581) (lf 107214597963792) (lf 86865713922078)) (node (lf 17114325151) (lf 69826438291535) (lf 15033720928) (lf 918834384642424876)))) (node (node (node (node (lf 1335443) (lf 1117005965339246636) (lf 1335443) (lf 1335443)) (lf 117111478853765) (lf 1941713) (lf 1116999922454822970)) (node (node (lf 44531361898509) (lf 9150512902146787754038) (lf 44531361898509) (lf 44531361898509)) (lf 44535388905489) (lf 8523817057) (lf 13690830864)) (node (node (lf 8191210140627843104910) (lf 8559919828922833928200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 761883) (lf 3375445) (lf 9371954879332323426328)) (node (node (lf 9076653868811560468630) (lf 765702100364902436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906676901) (lf 1008913529116033048) (lf 9371783745845017919518))) (node (node (node (lf 2617319431) (lf 12482773050) (lf 2617319431) (lf 2617319431)) (lf 99135754527527676485877768) (lf 8523800679) (lf 954875282128011340)) (node (node (lf 117108257235077) (lf 9372062984415078187066) (lf 117108257235077) (lf 117108257235077)) (lf 1728707) (lf 3424537) (lf 113254932676624)) (node (node (lf 1351717) (lf 8707709954294892953608) (lf 1351717) (lf 1351717)) (lf 6510321693) (lf 3473761) (lf 524316)) (node (node (lf 9224227824150619963546) (lf 7674692302657953431590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13282128667113555558440) (lf 139651063988252) (lf 15033172008))) (node (node (node (lf 109961364447364) (lf 116561655005256) (lf 109961364447364) (lf 109961364447364)) (lf 44535388872717) (lf 1121531563521933528) (lf 83565836697616)) (node (node (lf 10330573011789929414664) (lf 9150512912042392404040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1827033) (lf 3178789) (lf 8264852997332330070040)) (node (node (lf 10994736873683535806474) (lf 7010501415318493364236) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 2089183) (lf 3506553) (lf 1117002666804314140)) (node (node (lf 34638576148511) (lf 7674728343549600366652) (lf 34638576148511) (lf 34638576148511)) (lf 16040943819) (lf 109964249595944) (lf 1117005965339246632))) (node (node (node (lf 112159649513604) (lf 139654620758136) (lf 112159649513604) (lf 112159649513604)) (lf 100949364644900102929465358) (lf 16443613373) (lf 4295294992)) (node (node (lf 12550660251) (lf 87970326142988) (lf 12550660251) (lf 12550660251)) (lf 6510288921) (lf 3547567) (lf 112160387203096)) (node (node (lf 1368207) (lf 8707709956493916209164) (lf 1368207) (lf 1368207)) (lf 1925351) (lf 123158389325840) (lf 1008893184392396830)) (node (lf 4362575929) (lf 17114718443) (lf 17046986878) (lf 1144014369366392876))))) (node (node (node (node (node (lf 1138821) (lf 1116994970222805036) (lf 1138821) (lf 1138821)) (lf 1614019) (lf 17114718415) (lf 918841538581725238)) (node (node (lf 43431850270731) (lf 9371783759039157452854) (lf 43431850270731) (lf 43431850270731)) (lf 8781650092566125297806) (lf 137454792966332) (lf 100059182366736)) (node (node (lf 10478164998020038606868) (lf 122606285078542) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14564368585) (lf 3424585) (lf 139648178307096)) (node (node (lf 11289920813158002606098) (lf 936836692953399310) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 8929278100447367282850) (lf 139648916504592) (lf 10603724830))) (node (node (node (lf 9463472261) (lf 1117015860944044076) (lf 9463472261) (lf 9463472261)) (lf 8412670172895966150788) (lf 9224480056519836713138) (lf 116561319460928)) (node (node (lf 1225023080250851336) (lf 900822184887844922) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 14027448521) (lf 3293443) (lf 17046683664)) (node (node (lf 123156108132504) (lf 8781388844198808289288) (lf 123156108132504) (lf 123156108132504)) (lf 1810635) (lf 3359063) (lf 1116979577059786780)) (node (node (lf 35737953443865) (lf 846766893926121508) (lf 35737953443865) (lf 35737953443865)) (lf 7047274535) (lf 1597468) (lf 9371864810638310735902))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 7969930299079227113608) (lf 16712130743) (lf 1144026468625399884)) (node (node (lf 116558434312324) (lf 927853678659469376) (lf 116558434312324) (lf 116558434312324)) (lf 102762974726248130400632852) (lf 3391773) (lf 1117002666804314128)) (node (node (lf 12282290311) (lf 6936615359831718608908) (lf 12282290311) (lf 12282290311)) (lf 15101305037) (lf 3342691) (lf 15033171996)) (node (node (lf 35738222026781) (lf 7010609518202224869418) (lf 35738222026781) (lf 35738222026781)) (lf 15638241481) (lf 918841536971112478) (lf 113254932676648))) (node (node (node (lf 13624254603) (lf 123158993305676) (lf 13624254603) (lf 13624254603)) (lf 130305886871749) (lf 8523833403) (lf 1143997876691730448)) (node (node (lf 972865490711134356) (lf 9150512914241415659596) (lf 972865490711134356) (lf 972865490711134356)) (lf 2023623) (lf 3162419) (lf 10200907800)) (node (node (lf 59926403964965) (lf 6936741460621285212172) (lf 59926403964965) (lf 59926403964965)) (lf 123709622460577) (lf 136352529055779) (lf 1117009263874179100)) (node (node (lf 140200551866551) (lf 8707908141265799938108) (lf 140200551866551) (lf 140200551866551)) (lf 1941739) (lf 123158389325868) (lf 12214255660)))) (node (node (node (node (lf 1138823) (lf 1008916274136809516) (lf 1138823) (lf 1138823)) (lf 46734412161093) (lf 17114718415) (lf 1144021519950659638)) (node (node (lf 43432789794823) (lf 7822320307239519846454) (lf 43432789794823) (lf 43432789794823)) (lf 44535523156041) (lf 8523735103) (lf 113254932512784)) (node (node (lf 10551960965571011592206) (lf 6051162634893771505672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16711950553) (lf 3391821) (lf 7822320290746845429784)) (node (node (lf 1089973376418857106) (lf 7674692289463813898254) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7315693605) (lf 13087473688) (lf 116558836432926))) (node (node (node (lf 10000375941) (lf 12214337590) (lf 10000375941) (lf 10000375941)) (lf 15503794375) (lf 16443662549) (lf 918844288233209928)) (node (node (lf 10403094675) (lf 9371846811632964010042) (lf 10403094675) (lf 10403094675)) (lf 15101206733) (lf 3375377) (lf 102258876825616)) (node (node (lf 319523) (lf 846751500763332616) (lf 319523) (lf 319523)) (lf 2056395) (lf 3391835) (lf 136347495235612)) (node (node (lf 1531963) (lf 7674692301558441803812) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 13086752796) (lf 9150539910550412492830))) (node (node (node (lf 22541666230281) (lf 13690830912) (lf 22541666230281) (lf 22541666230281)) (lf 5302231115) (lf 17114783927) (lf 1117009268907638868)) (node (node (lf 3691192343) (lf 1117005965339246656) (lf 3691192343) (lf 3691192343)) (lf 729159) (lf 3522845) (lf 1117005965339246608)) (node (node (lf 57727112241189) (lf 8781316788803793485836) (lf 57727112241189) (lf 57727112241189)) (lf 1810637) (lf 3162479) (lf 1008908577555300380)) (node (node (lf 1564735) (lf 8707709972986590625834) (lf 1564735) (lf 1564735)) (lf 7449960523) (lf 1116979577059827742) (lf 139646432968744))) (node (node (node (lf 1155085) (lf 136353267253326) (lf 1155085) (lf 1155085)) (lf 8707854109071898132620) (lf 2056379) (lf 113254932381712)) (node (node (lf 1269787) (lf 9371954909019137376334) (lf 1269787) (lf 1269787)) (lf 1777753) (lf 3522875) (lf 1008889885857513496)) (node (node (lf 33538124849165) (lf 846753699786588172) (lf 33538124849165) (lf 33538124849165)) (lf 843877) (lf 10939072528) (lf 1144001175226744862)) (node (lf 12819292319) (lf 15906676941) (lf 1597504) (lf 15033172012)))) (node (node (node (node (lf 1204363) (lf 1008918473160097836) (lf 1204363) (lf 1204363)) (lf 97926681079912863791333380) (lf 1958097) (lf 954870335869190202)) (node (node (lf 13892837519) (lf 9150503894947532996662) (lf 13892837519) (lf 13892837519)) (lf 44535523123217) (lf 1148555360443547838) (lf 12214255632)) (node (node (lf 86441664369572064459407374) (lf 6936606350433440595976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16711884953) (lf 3408207) (lf 9150512885654113337368)) (node (node (lf 93696104730989123407757334) (lf 87970862792724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241445) (lf 900827138058944536) (lf 9150404802561591132190))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 57729259970569) (lf 16443547861) (lf 1117002671837872200)) (node (node (lf 46731190542357) (lf 9150512904345811009594) (lf 46731190542357) (lf 46731190542357)) (lf 942163) (lf 3522833) (lf 1144016568389681168)) (node (node (lf 1368227) (lf 7010609499510527197192) (lf 1368227) (lf 1368227)) (lf 1810525) (lf 3375457) (lf 123151745122332)) (node (node (lf 94905178124557991190806554) (lf 8707718976887310499876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1908841) (lf 116561319460892) (lf 360488))) (node (node (node (lf 900803497552822404) (lf 16643981376) (lf 900803497552822404) (lf 900803497552822404)) (lf 8634004080183119200394) (lf 1121531563521933528) (lf 1144037463741677664)) (node (node (lf 12282224791) (lf 8265060189303468556360) (lf 12282224791) (lf 12282224791)) (lf 581655) (lf 3473695) (lf 900803493189877784)) (node (node (lf 31338833158153) (lf 6272631652368769122316) (lf 31338833158153) (lf 31338833158153)) (lf 778271) (lf 3178869) (lf 136347495432220)) (node (node (lf 35738356211743) (lf 1044938474622779448) (lf 35738356211743) (lf 35738356211743)) (lf 15906726091) (lf 1144021518340046878) (lf 1008918473160097832))) (node (node (node (lf 42334217707533) (lf 139652204838996) (lf 42334217707533) (lf 42334217707533)) (lf 61028197556239) (lf 16846315707) (lf 1116979577059786768)) (node (node (lf 3959660571) (lf 9372062998708729348180) (lf 3959660571) (lf 3959660571)) (lf 5973385241) (lf 3440961) (lf 102264782405656)) (node (node (lf 1400999) (lf 7231970430594467725324) (lf 1400999) (lf 1400999)) (lf 1925349) (lf 13086752784) (lf 900806791724892190)) (node (lf 1144019321196298398) (lf 1648386740300103782) (lf 15033983072) (lf 927841584031383596)))) (node (node (node (node (lf 1597587) (lf 1144027563506122796) (lf 1597587) (lf 1597587)) (lf 125908377247941) (lf 1908945) (lf 1144016570873266234)) (node (node (lf 44531361898505) (lf 9371873831031705026614) (lf 44531361898505) (lf 44531361898505)) (lf 53331750395921) (lf 8523817025) (lf 13825064976)) (node (node (lf 8191210140627843072142) (lf 8707493781512778776584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 680011) (lf 3391829) (lf 9372062965723380514840)) (node (node (lf 35737953558569) (lf 6936741473815424745508) (lf 35737953558569) (lf 35737953558569)) (lf 16443547845) (lf 1116999920173121560) (lf 1116979577060065310))) (node (node (node (lf 2617368583) (lf 109963645616186) (lf 2617368583) (lf 2617368583)) (lf 99135754527527676485861384) (lf 8523800631) (lf 954875284275494988)) (node (node (lf 83572884127876) (lf 918844280247222336) (lf 83572884127876) (lf 83572884127876)) (lf 1990867) (lf 3473689) (lf 123151745286160)) (node (node (lf 10773348921001831055364) (lf 8781496930589865377800) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6241820749) (lf 3514795) (lf 13422362652)) (node (node (lf 9224218816401005428890) (lf 8560136018197622521894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13282196222757367775272) (lf 10940039198) (lf 17046683688))) (node (node (node (lf 2885804043) (lf 136352864600136) (lf 2885804043) (lf 2885804043)) (lf 59928820162573) (lf 136905708339416) (lf 10200743952)) (node (node (lf 10330573028832560988180) (lf 9371873840927309676616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1777863) (lf 3162407) (lf 9150296712871999160344)) (node (node (lf 15772115115) (lf 7674584201973245181964) (lf 15772115115) (lf 15772115115)) (lf 1826975) (lf 3187075) (lf 1008918473160097820)) (node (node (lf 69823216705567) (lf 8707746011679214305340) (lf 69823216705567) (lf 69823216705567)) (lf 16846250155) (lf 123156241842216) (lf 1144027563506122792))) (node (node (node (lf 112159649513604) (lf 7379535399074901999670) (lf 112159649513604) (lf 112159649513604)) (lf 100949364644900102929432590) (lf 16443482301) (lf 116553870016528)) (node (node (lf 837756402512576650) (lf 855760900584882188) (lf 837756402512576650) (lf 837756402512576650)) (lf 8120901705) (lf 3178821) (lf 113259898847256)) (node (node (lf 1958055) (lf 8781496932788888633356) (lf 1958055) (lf 1958055)) (lf 1892547) (lf 136347495194640) (lf 1116979577059901470)) (node (lf 1441187619047702584) (lf 1958123) (lf 17047249022) (lf 900822184887795756))))) (node (node (node (node (node (lf 1204357) (lf 1144016568389681196) (lf 1204357) (lf 1204357)) (lf 1630403) (lf 2089199) (lf 954863187500105782)) (node (node (lf 17043571204103) (lf 954863182198341686) (lf 17043571204103) (lf 17043571204103)) (lf 8781650092566125265038) (lf 134156258083004) (lf 102258474057744)) (node (node (lf 10478164998020038606860) (lf 87970863013908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16711885013) (lf 3457353) (lf 6863008534118911098904)) (node (node (lf 11289920815357025861650) (lf 6936714440123032567822) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047258181) (lf 139651063988240) (lf 109961766567966))) (node (node (node (lf 10000343173) (lf 1144037459110920236) (lf 10000343173) (lf 10000343173)) (lf 5302198343) (lf 2007157) (lf 123158389325888)) (node (node (lf 1225023080250834952) (lf 927843783054721082) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 15101206735) (lf 3326211) (lf 918834384642424848)) (node (node (lf 15033704606) (lf 6936723444023752441864) (lf 15033704606) (lf 15033704606)) (lf 2056413) (lf 3424599) (lf 327708)) (node (node (lf 66524816023593) (lf 1062939679261130788) (lf 66524816023593) (lf 66524816023593)) (lf 7449927751) (lf 100066497314844) (lf 9150512888952648220702))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 8560262138234951729288) (lf 17114783987) (lf 1117005965339246659)) (node (node (lf 1237015) (lf 1008918473160097856) (lf 1237015) (lf 1237015)) (lf 9003002018649834406084) (lf 3440925) (lf 1144024264971190288)) (node (node (lf 1035927981061849222) (lf 720657313635139596) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1843421) (lf 3178857) (lf 16643981340)) (node (node (lf 33539064438813) (lf 7231970447087142141994) (lf 33539064438813) (lf 33539064438813)) (lf 16712016073) (lf 954870333990141982) (lf 116553870213160))) (node (node (node (lf 10403045515) (lf 136353133035596) (lf 10403045515) (lf 10403045515)) (lf 114912724033677) (lf 2089211) (lf 229392)) (node (node (lf 972861642219094152) (lf 9150593979034708475980) (lf 972861642219094152) (lf 972861642219094152)) (lf 1630359) (lf 3309875) (lf 837753097467297816)) (node (node (lf 33538124898317) (lf 7010528436916257636364) (lf 33538124898317) (lf 33538124898317)) (lf 1013431976714764496) (lf 107212584452112) (lf 1117015860944044060)) (node (node (lf 12819325087) (lf 8781695117560772362300) (lf 12819325087) (lf 12819325087)) (lf 15906726093) (lf 12483584058) (lf 524332)))) (node (node (node (node (lf 1204359) (lf 1117002666804314156) (lf 1204359) (lf 1204359)) (lf 55530505183301) (lf 16040960233) (lf 102265520652346)) (node (node (lf 10671480971) (lf 9371846809433940754486) (lf 10671480971) (lf 10671480971)) (lf 53331750412365) (lf 115457101795695841518534718) (lf 116553870049296)) (node (node (lf 10551960982613777399830) (lf 6272523563778688778248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15101272217) (lf 3457357) (lf 9371846792941266337816)) (node (node (lf 1499191) (lf 8560136005003482988558) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 878301993096364056) (lf 123155906297886))) (node (node (node (lf 11074117765) (lf 112162400469046) (lf 11074117765) (lf 11074117765)) (lf 15503843527) (lf 16712114405) (lf 927851487487967304)) (node (node (lf 12013707411) (lf 7600977394952135344186) (lf 12013707411) (lf 12013707411)) (lf 15101206729) (lf 3408145) (lf 900822184887795728)) (node (node (lf 352291) (lf 855758700152291336) (lf 352291) (lf 352291)) (lf 1663131) (lf 3440987) (lf 139646432772124)) (node (node (lf 34638710399027) (lf 8560136017098110894116) (lf 34638710399027) (lf 34638710399027)) (lf 16577781927) (lf 109964249595932) (lf 9371900839435329765406))) (node (node (node (lf 40133852274697) (lf 13825065024) (lf 40133852274697) (lf 40133852274697)) (lf 5167996939) (lf 9372063017957968363702) (lf 1144030866671910996)) (node (node (lf 3691241495) (lf 1008922871206674496) (lf 3691241495) (lf 3691241495)) (lf 729111) (lf 3359007) (lf 1144027563506122768)) (node (node (lf 31338833174537) (lf 87970325921804) (lf 31338833174537) (lf 31338833174537)) (lf 794719) (lf 3244399) (lf 112155286831132)) (node (node (lf 35738356244535) (lf 8781496949281563050026) (lf 35738356244535) (lf 35738356244535)) (lf 7449960491) (lf 1116979577060089886) (lf 918844280247222312))) (node (node (node (lf 42333143932939) (lf 139651802185806) (lf 42333143932939) (lf 42333143932939)) (lf 8707854107422429315212) (lf 17114816755) (lf 136347495137296)) (node (node (lf 2080612379) (lf 9372062995410194464846) (lf 2080612379) (lf 2080612379)) (lf 6510288981) (lf 3350935) (lf 1116976278525018136)) (node (node (lf 59927477723173) (lf 855760899175546892) (lf 59927477723173) (lf 59927477723173)) (lf 876647) (lf 1335312) (lf 10603560990)) (node (lf 17114325175) (lf 1957999) (lf 13826023502) (lf 16643981356)))) (node (node (node (node (lf 1335435) (lf 1117004865827602476) (lf 1335435) (lf 1335435)) (lf 117111747322053) (lf 15906709713) (lf 1008913531397734458)) (node (node (lf 927828394254614662) (lf 9371864823832450269238) (lf 927828394254614662) (lf 927828394254614662)) (lf 53331750412305) (lf 1148555359906676926) (lf 524304)) (node (node (lf 105014166282395) (lf 7010393326728413020168) (lf 105014166282395) (lf 105014166282395)) (lf 761931) (lf 3457359) (lf 9371873814539030609944)) (node (node (lf 1107989974220161174) (lf 846764700808478740) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443613413) (lf 918841536568459288) (lf 9371765731446508404766))) (node (node (node (lf 13221798021) (lf 136351656640566) (lf 13221798021) (lf 13221798021)) (lf 57729796874249) (lf 2023543) (lf 1144024269602144328)) (node (node (lf 46731190509573) (lf 8265096210403906191418) (lf 46731190509573) (lf 46731190509573)) (lf 679955) (lf 3375385) (lf 109955995140112)) (node (node (lf 1400995) (lf 7674692286165279014920) (lf 1400995) (lf 1400995)) (lf 6510321749) (lf 3408225) (lf 12214255644)) (node (node (lf 105016045559987) (lf 6936741474914936373286) (lf 105016045559987) (lf 105016045559987)) (lf 66527500509225) (lf 123158389325852) (lf 12482723880))) (node (node (node (lf 109960357789828) (lf 17046683712) (lf 109960357789828) (lf 109960357789828)) (lf 1679437) (lf 136905708437736) (lf 1144050657881211000)) (node (node (lf 1253401) (lf 9150503904843137646664) (lf 1253401) (lf 1253401)) (lf 974871) (lf 3490079) (lf 918817891967795224)) (node (node (lf 57728185999397) (lf 738667308461096972) (lf 57728185999397) (lf 57728185999397)) (lf 1843423) (lf 3252619) (lf 139646432968732)) (node (node (lf 69823350956087) (lf 7674701321951836094524) (lf 69823350956087) (lf 69823350956087)) (lf 15906726059) (lf 107214597963816) (lf 1144026463994478632))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (lf 100949364644900102929465414) (lf 16846250171) (lf 1144001175226662928)) (node (node (lf 3959676955) (lf 630578720192692232) (lf 3959676955) (lf 3959676955)) (lf 6510288969) (lf 3473729) (lf 10201071640)) (node (node (lf 1564843) (lf 7674692288364302270476) (lf 1564843) (lf 1564843)) (lf 1990885) (lf 109964249595920) (lf 918821190502809630)) (node (lf 4362592317) (lf 1648386740300103758) (lf 16644333688) (lf 1008906378532012076)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008922871206674476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8412670172896167502018) (lf 130857723298000) (lf 1144021520219095098)) (node (node (lf 44531361882121) (lf 8265096208204882935862) (lf 44531361882121) (lf 44531361882121)) (lf 53331750363153) (lf 8523620417) (lf 14227767312)) (node (node (lf 8191210140077751713934) (lf 8781280757807751200776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 614427) (lf 3424597) (lf 86864103194652)) (node (node (lf 35737953558553) (lf 7010528450110397169700) (lf 35737953558553) (lf 35737953558553)) (lf 16443547813) (lf 1144021517937393688) (lf 9150485867354883948574))) (node (node (node (lf 4765048839) (lf 112162668904506) (lf 4765048839) (lf 4765048839)) (lf 128107132035269) (lf 16712130803) (lf 1008918479804039244)) (node (node (lf 954846693886673028) (lf 927851479636181056) (lf 954846693886673028) (lf 954846693886673028)) (lf 1744981) (lf 3490073) (lf 136347495432208)) (node (node (lf 15302172834) (lf 8560172030501967134728) (lf 15302172834) (lf 15302172834)) (lf 6241820701) (lf 3539297) (lf 13690830876)) (node (node (lf 9224227823600260169882) (lf 8707709970787567370278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13282196222757233557544) (lf 13087522846) (lf 1144016568389681192))) (node (node (node (lf 9597722763) (lf 139651399532616) (lf 9597722763) (lf 9597722763)) (lf 59928551661581) (lf 136905574121688) (lf 918817891967762448)) (node (node (lf 10330573028832560988168) (lf 9150593976835685220424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 2023641) (lf 3227943) (lf 9371657641756916432920)) (node (node (lf 1053944578863022218) (lf 8707601870102859120652) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843297) (lf 3416479) (lf 1117004865827602460)) (node (node (lf 69823216672799) (lf 8560226102284798001212) (lf 69823216672799) (lf 69823216672799)) (lf 15772246187) (lf 123158389325864) (lf 1117015860944044072))) (node (node (node (lf 13691363466) (lf 7600896327959819272246) (lf 13691363466) (lf 13691363466)) (lf 131405532717199) (lf 137455329968348) (lf 123151745089552)) (node (node (lf 33537051025429) (lf 950363984375562252) (lf 33537051025429) (lf 33537051025429)) (lf 5973286937) (lf 3342663) (lf 116558433779736)) (node (node (lf 1564815) (lf 8707718963693170966540) (lf 1564815) (lf 1564815)) (lf 1925315) (lf 136350381572112) (lf 1144001175226777630)) (node (lf 1597507) (lf 17114718439) (lf 878304194132918326) (lf 918836583665713196))))))
set_option maxRecDepth 524288 in
private def p15669 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a1c249845508de103c0db84808a671f9c4148825093a1fcc41344e789ce12960008533094920a6494892f10521fce23687f2925f127c3f3492989421f9a492c0cb01b91fce0f48a9e8ef31a4c03988188ee71a1403987f285970d2c24182cb038202c4082476f86aa077c4f546e986b60792372c4070925156e0e68a9e8a8b08ac528451383d22a1a163ca17095d04fe163813f0edd12d63be83570f6a0c3c1b38671051629b415382ad0eea1de43bb8051153201cc28480a7087313ec25a413f86ae1ed43f384391442048409f8453834a1b9209fc43906ae288409087e708da114c0f18a7b01aa15143da8347061a0d5c222868301060d9c1458a6d00b2038405284b30aa613dc20a841d083605ec22a8485033610bc0e08139027e07f4289848d0fe1144e4a18925029a24a225fc5630a25114e1a3843906ae0c341b38a2102421f9c23681e7150e114c3da8a6d055a0164070807f082a24bc489893300e6123440c44538f6a196c342869303ae29b402c868900a624ba21cc7e70f6a10e40d387ee88731f9c1a3846d0a4a079c21c8a7b01aa114c1ab87b50a8a05ec0c08a6d0332016407082df125e24cc1b3848d083a20a440883b71261114e1ab86910a8a1ba221cc77306ae29943da834714da0164070892f152a20a437887fb10220c0421c80cd076e037c49884bf083214f423f855b084e114a54ac1d7093a1fe23b9c69106ae2994374c49d0d25038602680510dd1036607082cf01b114961a3847186ae048429242c788da2a543bd82c70ee62a84543847095432a543bd877303d211c624f877e88df110451d845508de11c2163c2c70ee52a7e1ad8a64952b11b43f38a950fda2a7c5438320953f07ac190c49f0fe10c6619083190209108e15c8422953b0a5c19d834f049a2a6c25684b30ac6154c289853b04f20b341b042178572085a54dc0730522028a1d8c2b907612a661db82fd00a2089c14a823a952b1f9c1ae846d152a209454c849d14ca209a54cc1eb152f12744134a9586ba11b454a84a1093e29944144a9583d62a4e2508a91893e20a2170c2e105d21162547c34d07d611fa546c44307821152545c2eb08aa0f1c1184a89869a11fa163c4a10ef9086610c82c6950f0d6c2208494884710c42114a8585ea29a2541c9bf04ba2582540c2a507b529fe0f7849494fb02d40824a7b86ba035407d811e94f301cc0814a7784a20cca53ac42d070929ce19f80b501962892538c0d306120392515c35d145529be159820d058101f6012807c89d3158c2744525861e0da2205c40b088d112e2b1852505b1111e223844b070929b61ab82af06160d9a28bc5530a2d29ae02780de94d302d406e4a6786ae2852532c407092d27c61ae81eb13e1298e222845894c30d14156836694bf0f0c1c28a5d87ca11ac23f4a5b85ee0a7c1b044db8572136a26cc4fb09b1296629c8a578ab212ea52ac443087e0e12529c07305fe013c11388f701be0b6425b85630a4929462028280946f28dc267446f857a11bc2124a4f85720b2a10bc217058d135e27c84d70221293615c82c6949703d40e2810494930414523ca1709711f9607780cb0fca043a522c3ed01b928f60658a2680b70d6c0f98a3c80b30164001805a9487119c1a3848288e30f0c2384a3b88820d6c215842f08ce28ea520c0b5143f0acc50f4a3f88820d6c51ec467092928ee2498a3987f60ffc1c24a378ac614d250dc315143528d61ae81211429289617a82b3144928ce18883c708b915862b18560946302640814a2f88da28b61a683eb090928ae0f180d513e107960f2854494530d5c5104a2786aa074407b810e8a3b1474281c55f0a05147e2ac851e944b0b1406e8a238a3a157c25c4a21861a285250fc2c5143b147c2ac84c7020911c6220835b07820e1423883fb0925286e06980e4943310ac217838489af14f426b4a178abe131250ac34706d1284e267856309e1284607789f30fcb04143dbc4cf0ac6130a393c0d113e1155e18384588a930bec1b043b18692085c16443af87620ebc175454588e61396226849481030c4422c407f80fe001404043658fce1f940ce87b4815f04e4057405d879e01720adc2dd05be0d9202ec05d02b5136e1a182ca895312a426d44df8f721edc0e2872688bf12341fa445788ae0b7c22f42698aae1522132c26904ca0cca260c55d09c912ae06f848789561302240c481064e121a112c2050449011602282ea89bb0e7c099c133027d02be057818c8953157426e44a38946137a1eac371095215121e9c3d307aa0cca0a0c133028109c61a6827088470d2c165418d88460632507c0a5022228362568a0b8ac6133a504c39908fd281e16c84d30ab2149a502c6a30e06013c42e4a0380760e940a1436586ae0d94249832d0501141e2a9850685070d5c150825105050f6e1ac89f687b30f6c1ec8332877f14dc1dec55f0a390db61df836d0779280619f82c3020627fe28f8559098d27f619d810306c227ee262855f0a6d27e6126826093ef08ac14342a986ae0aa41a283668e9b094413543ed899e158c25b40eb862a03a2071c0eb05c2038a1f3c3e707da0e1239ac9f50e9a070c39a49f5838a072440149f386aa03bc4f749f181f604622fbc5f90bee0e124f7c1d513d527b63818855033e20da4f5c0cf021d019619c829d04c1018603080650665) (q (ReplayFast.packedGroup 6 0xd961aa80cb021d0b6e19f80b51495069e05880e4827f11ac234838481c31f9c09f87b5034e038416d82df062a0c1c18683110846144c1b244538ab21412161c2b3016a292c4ff82c288472034401881f0dda0fb602981a50d250d961b281a5093e1bc21b2c3ed093e1dea070c1a701c20c862338441144907d61c28a19087e115207fc3e91035038607087750fce0c843f640e1834e1f9c09f87b503ea114c1b280ff01c2204441386f100a60d5c1a38367055a016403f8779122503863f381a70f6a074c2588691068e1f9c0e287b5034e114c09f835d06ce0a2c15680590846072c34180e103da24d2211c1c5084603840fe84f509ee15642a984bb0966029c03987730dd6202406682ff01bd108e32d86890d161a1417f80530682033434980df0d1e12e4211855f0162131452544b183a60714229880d0dda014c349881f084602c406c84bb0ab213d40fe40ff8fce069c0fa87b5027e114c1b288070dce1ff4401835300a60d5c1a3836705160a9c15680590d0e20043ff807f0682093403988f7014e105425684b10966247c2b185590aa61234245852b097613dc19180d901fe07f21b2c3ed0676127c40886f10ef6014c21180b10bc507d60d387e7064207d43f68357068e0d9c267836483eb1ed409f87e706421b940e281f5104e0d5c1a383670a4a0a2c156877f03a212d20fac13f0fce069c19086e5038a03d41a9846503a61bbc3f68357068e0d9c15382ad03ea133e222841d08b907d603f81f50ce207f42788563099e25bc039877313de1dda338c68d0d0a19c434589ef068209342688a110abe02c4296842306460acc34746ef8fce0c8429287ec8dcb201c401877106a60d5c1a3836701de076415382ad0d0e200440a87fe87db127c40341a78fce04fc3da81a705b60b7c1f6851388ce1b9226bc51303f90fb61f6830b09ad133627d84cc87db0fb45498a6514a20c0c3f5877b093a1bbc407873510411dee378881110461cd60298693867e02d42f1c0d9148e292a1f6c30f09ad069e3f3813f0f6a069c3f583ed0eea1fd42f188030e6a03d43f887f68bc71fd43f5834f0942201407a81c50fe21df40e8893287db1ed43f381a70fd604fc2f1869313d61a4440688030ef61bb417f80530196037c1f68a268d272a4c5288691868e1fba2f1c7f10f6a1f9c0d38a9306ba1fac528834706ce0ab402c807f0bc61a4440b86ef009a01cc48945e380fe127437888110ef2014c1db841d123512d634981fd09ee154c25985e2834f1f9c09f87b5096a1fd440587f90eea200c39a80f50fee069c41247f78eea200c3bd81d106aa119c1ad84070926113440e87f68ff3119c1ad834f094220143be80f5038a0744499819d12861fe2499c77d08ce2a7c0f787f9103b27bc409c4cf0ac6204a40dc3e50709204e27881fc90171f9c25a87f10fe9085e20482168feb135c3bac34714d9135e26b8a911049135e2508a96896b1f9c09f87b5144220741ad84b5101a203c3fe834706ce14940d380f5038a0a9c3ba868910160d540e884d6896b20741ad87e7027e1ed4499834706ce149415382ad096a0d5407787f5100a1a4440d881703a220523fac0ef06aa0a2c0d38a69089a156c3fa89ef099e158c278881303fa071434347f58fea27dc342455b88ce156a534c467144924ce09f87e714421fb23f8c4670fe1207609f87e714422074407849d102120763da813f0fce299407a8a5106ae0d1c1b3852505160a9c15684b506aa0744499849d0d2620744fbc08b13ed2996402849d100d294654b88248ee3200c292877094432a4c4f5c46713d6128440749eb8942288407a8a25089a0cec1a787f9039e1fc43be89eb099e158c29a8a5b0d211fc61ad84070fe128961ad86e4944312844024a1f898e295c06c4a0f888a11724fbc05114a1250e2268a7e89cb0d740f884e48fe307cc24b4501897e140210bc35d012a27da0f2c2b3058506de0398106827f04fc0858217068e06dc0f2830d0fdd07a60f4849483cb07943f987f08fdf0d5c09183688fd7069c0d286ee83cb07943f347e9816a28920f2c49d0fdd06de10b81e50fd206da2f1c8110ef2178602880a6836f0c3c0db87f10bc2178c51d47e98f6a1f9c10b813f03b20c3c1a3835706ce0a2c077835514da0a9c34187e90fd601440458a0e8a27285c27941e5842e0c3c1a3835706ce250c145813f042e0d1c1aa8a6d054e0ab40f28691101e206c40b808b044e09342898a9a83cb085c1a38a6d027e1f9c1ab87b5143e288402888130ac6133c4f981e50116294654c80a50a0a15642584a218fe620420f2c81d03ca1fd2409c0510a0212b454c80a700e6204a50fc7f30d25250e09f87e7042e07641a3835706ce03bc1aa82a7055a1274499c6911036205c40ac08b0222283454d44d78116135c0fe45338382041211dc2270475144e13c840f897e12b2165c34114f1085e09f80ef08da1ed429987e7081e144c37681a50196250c2678563096e130c49982ed05fe0bd4406881f057210c41a58217102a0d04165494381de0d544f9810f0fee07643748826926729a406e881f126302c4497c3070845144e29987e708da127c28987f0881f103c3f64929867e287a414c31508b1103e29987e7062a103c24f81b788da17842f181b70fe111be2208458881f17842f1849f14761fc20dbc35b0882) (ReplayFast.packedGroup 6 0x127c39749fd8cf619fc24f8680934700f41d48142934314d44cec2ef140125ae0a183bb877614be29784e092d30c5422e463b8c7a18ec00f4965812a144a01bc025006d1006183834b08622932117c401045e0a024aec29113f91bbe1c886ee80cf02b4033801e844300ac1c982410441005e004801700f1059e1cc839d090105860b089ad02c625da0b0c16702c225720b6c9c912d205b44d0495f92be25ac4b2816512b125ae0b5899c92bf25ec4d881631399200e401816702da268a401c96b02c2257a3b9c2ef10051cce3b98732952310e429f4a3785de28da52dc073014d0a861508366933b05c44ce4a0994b6134221ac34b086a28245264a65942e04024fdc9fb020d1416030802d00f104261cd81328203040418d810889a70d2c1f4843508fd129e18b836080bf00c401bc05f00f500ce01980370591120e24285050905064e096813103250c7626a851709a60d540458227094e0c7413c432f86060d0c5268a4f006a02f2173c287050a0b9c197811e87630c141d8402d805a00c416447f9827e1212282c46709ee1412223c4470931125e3fc8a8488171254205849681bf0a7c06f411b81f6046a1eac26b065a2a3a18fc2ef067e0a7403983610a7a14dc18f850d077a098c1ea82c4929701cc106894a94bf03345324683816a0bd40778682948b0d1452f47e9867e03343f4436581de0d92503c227140d1a0e0678a450d052a1e1cf814094ff032c522836481bf013c06f4a7b819a037253cc20d03c92996065879494c30a9c1b54a5f855a0daa111c775068e0ab41f5822314591d361f5874c94b7285c0834a37946e2802062c34d07d609aa060c0c5000e030252cc29d00e614f2528c311078e090a518c0cb01de0bd405a833f06d20b1428d852314161334518810c94830934344c4ef09850f56213868880930f54024800094570c941b34a25881228861518284942b00ac1124a0f84120cca501c0510149280619b83608ffb1014140413d81161ff409e41bb82ba06ea4fec08b014127de045810c93df0c3c25d4933892612541f781cd126609ea3b7c0ef0edd27ae077810e928708c4175493581161bc2160c33d13f2148416049338a321364088491b8986282c25f880190020432489c39d043d209e1f5882587d20882411c34b0862205a410c05f00f1207e077810489ef0fa427b481d849a13ba40dc2e901c9205e18a8458902b022c088480f844e09da049c11f011e024c00f474d85461d32406ca3706c1202e233844109250af61f1847e8317062c15e480980e6260a403c29d06c114ee28b853a9007200c162480583ca200e1de853706c1200616a82788fff0a2c1b041db83b603dc34147fd863e04323fcca590ab11fde23387f5889a07bc24a47eb819a068c542467183e204621b4c67105890c2e18583688fcb082c05882c88f6b0cb4137477f84c61df628784c888e707ac239400f80aa003c05e447388e612523bdc51709a9088e196826d04d600c41114779863e09823bbca2301b11dc607d811e802b005405e423d847a1474160427f87b209fc12a4735827e28b2393ca8d027e120a378c22704f11bbe1cb845a8ddb0c341b346eb819603bc08645218a1e1482373c30314cd1b961da845a8d270e74110468f849a09e2346c31f04f11a2e28e82388d130f8c240468788ce125a2a8c341016a2a1410685508a571294295468587260882338ca2301b5158e1a1830306cd0e8601b83a10281157e202855d88ce124a282c505092509de12682768ab30cec3384553806a08822a8ca2303c9153611582428a97009c01582c8843b0874526451186a214422a2c3550fc9150e19f8a408a830acc500453d869e27f222fc3a308bd149e152854489f70d3c52d448f82a6280a088c355022106160988184830f04c40c34143825a050a10ac201042909e61a88278858b0acc16242c185660b0208ac355022904361aa810c82270d54089427d86a6123a13dc35104f909de1a88276827b0d4413d412b825604f2276c4fb09d9132e29e84ca8a1f154c28744b38aa612ca253c559094d13fe2af84fe8a1b157c28644ef8ac6149a275c56309d508a627782288a6313bc2a8452f89de152a1b8c55d06e114b62ae854c86e315041b8452b8a860dc2191c531064514a629783228a4f14ac19144ff8a5a0c8a16cc52905b1129e29382d8845313fc1144001894e0002341c0cf021f0d54087467185f60d861a783608cb70d544f74219869608622f1c315141d085e15282168a93119c54f442586b6285202ec12f00b9063609c818c843f081410f4223840a088a15ec2bd0849051e09a814686d70d5c1b5436986ae0da21b3c35706cd0b2615c82c884ab082412a4221840a0882118c2070461057e09b815e850b0d64142428186b20a02143c359050d0a261ac828889270d6c249449786b6125a075c0d301d504761ae811c82330d7408c411b86ba046a24ac35b092912661ad84988a27078c53d42a986160aa222cc45908ae2a3421f8a5e823f0d7408f422d845a0baa288c10d063e09e206fc2fb069e037c52c854884330ae421a82188a0b10d42168a388a07119c27244f787ca111a27ac4671459133e220805a898b14f428844bb86ae298225ac22713f208e4281850c8963034c07341e986b611cc0f4446b94920362234c1211455108e1ab81210e4d))) (q (q (ReplayFast.packedGroup 6 0x994412446f88620c1c23742c5867e0b12372c07301d212b44ae4103867e02d4081453b862211ba297c34100e6276a28ac1e70ee113fe1a9833f056603d416d84650d1113b60908a0089c703bc03982911235129607484c2870f0e4c22a436986220922020c0d1008108561c382148647050c29783b883d707ac51f42618532267211ec1a5016a014c130423b8132036a0dfc1d503a2220a09cc139026e06fa111c787041a1e3208ac31d0229068e1ad881483330d1c1b3418d844e0d4417f82b3016a0cfc1b480db084e12dc25e844b0a0e10dc372823a82ab0acc16d84cd05b1023640782f7067202320a7c155029e26620a2c9bb029226b208ec29b041a08f208cc2cf156e130a075c33b1421039e50d80eb004e030a06ec2df14d1001e0cc8197031a02bc0a2800700ae039a054c4f708221572046c53b06c10106090830f023a010408c406f819a068c06e405d855a0fac1a384850902088c1968aca80470744126834101de0d54277832309fe130c26c84ed0a2a041c5258acf144e06cc407802300de02a4046805d094a138a2a5ca1715590af62a582bc8d870d0c2a5868487230e4422b467d81aa12a6094811889330714527424588821262098c1310cfa014c02686c2826304c4386418590f6215c2508878825712a40954173801a001402b416992be200c0b9816912a9017e2108184806f017c01b824494eb07642a24a6b833e29ea3bbc2ff14d509863bb877281d312fc50580ef157503961a084db155202c41058261020102b605680fc80cf2a44051404181d20394020802700cd0f761a584d314ea11fa0afc3dd02bd1a36221843f070a28643464943880a202a1d7c3af1285200653c89ec832b10f40ca4713897e282c400439f873e1c4a569c0ad0179044e29a8112823b0344090811c842b08d410a4a7f816a29fa568c0b50a892b3e07b81d102212ad61e385e2951728ec55a431b85560f1c1f5841e8227044c08882cf063504f625f8a0b02790876219830704391dce17887728aa32a3454545058572141218ec295063908f6178823c896b0bd42a8436985ea0da2253c28d09690f8617b829f0116129a129c25307c1268614b8acd1341129e11384a688b70f0c22d4acd852e0b523e8c3c708ad144614b808b05ee13ec1138535094e12fc288467d8cfa013c3e8437186e210a2565c39d04d51a361e1845685ab12fc505808b0226044416a868c8e331c6437b4ac983521c12563c0c701cd283e15d8a0e958b1adc14b88be85270a7c14986ba95870fac155826a958309441424abf84a20a8c1364a77808e039a510c25114410d661ac8a76944b020c13dc251144904f6045813d05aa09ea253c4d51416145c29a84a704f12af614b833906c214d450584bf1575201e19c880686370c6c1b04abb849a200604588009573119c2734a4f838e1f9a162c0b505891a4e03681008037002400d80bc8733071c556422587320892298c7c909361f32270c53109c10af61648693149d086e21382bc81770c4c05d821a885b04e409a819a831710b40c54ab79416289a55ac467151d2ace0e48aac8473089c146823884230844295494f80e6253a558c073041a1502557c317020d0dc61b88554955b0d0403b81068cc3198408841dd81ee0772249c071020d0c96016807a8437086c2a5802d006600e20adc15b080a0a9c192832705020b94249480f851a203a130c24d0efa0982538c0b114e12aae0d48a7e87b30ccc1ec82549237022c126891b020d29e60d081a90de51a3e147868e8ef7022c126877a941b10241538284926b0a9c2b1477b82261dec49a43df87be09524edc29113f1097e4ed825f12ed24d61488278903f0a6c126893489b70c0c26d4719834620b2371c303005a1a12330ca0d0145056e20282a714c2056c1b344e7889a124a227c4e703090b46233881f14d109de12684bf09de0b4413b41b586fa0e0422782ea82631b8c0288660825f04bc09881b48d0b0c0c26d86930dd908fe11f8684873f1c64106870e805f0e7c01743db854a0f6a40fc4f70909206e0218056821b0934045810d0ef609e2175c20705760baa2dac2df103516ce0848133073e11fa2d3c2b3067a13fa00fc5b30b6a007a24ac5a90b4e007a08dc1e702350f6e20483da8817119c24a840b05be10d23b9c33d14f106de1a081b6866f0cdc3b942298676207a101c20304512a4e1ad8aaa85430d14150467181aa19c2293c35b0a4d2016177833710091bb61818a9284ff0d1c3764219860a0862034c33300d209fa555c2bb040e0c5422082ea95530c0c1a18a4c82db0cc4242416182c205b2550c00b003201e20b7c0cf0c1504ee09d895f02de200a40ac44d154118e6236833283bb077440a462f851629440628639051e0a6431746398c720a4c31640c5840a08240624aa7954e128424f8656954f18a424d862a954b0814104834d07d609ba3fec209040e1ff2528c205040e29424fdc33713f62672551c3150576081c2228aa181a60baa51bca37021d2a7e1028400952f188c1068624952b191431b820d0c9d1536152854c95270d0c164454385ea150a500c30f08491f7e20183fd0709123e46988cf093623420dec139026e06f2096c12d091d0e561ca802f805e05023abc49f0fbd151e29685468ea71d4c3aa849b0ead12a625489a291830bdc460472f8e56) (ReplayFast.packedGroup 6 0x2a9c3ba86268467170407b857501b618a40d685ef0422189c17c8aa7157a0d6c23382330c4508462ec85750bde16b406286230a4201443ba8620841f0d6c1a384670a4a03f2044c0850112083c10842d788ce0d1c3f880fc84eb0cec2d64233869a03f20b4c5350cbd030e20080c28277129409d816883df20344f54115840a08ca06dc5ed01b6163408a81ef06ae0b5c13a85ef040a002c00e801900262a8c20084950c1215cc0e2833f09c6031430241158bde0b5c13a81ef06ae03dc0d682050016007400c80130b1e10041a380fd08ce15640458a7b055e18ec322862d05e204522c7c35701ee06b432d858f08c20d1c07e458f855e093412b80f706a2134426a85a7150e145c527881f038a0d0434f82050dda02c4508856883df0b5c13a81ef0b6e071406d859b01ee07442f780190026049c04b857b011604444828a0b154613c430585df0ad706740fe42d783de036c2f7856b05ae17d22c5caa1154915e61a88257049a0d040db807300f6130c47d84ee8ad7166c53d82af017a16242b385970b2a16640e280f5036e083425ec4c90a1e14ba16bc121145109d60f785ef0b96081453d82af0b8a170c2b585a1068201cc0e280f5020e1324287852f041a08ce20085c683df08cc0f7849f064217520f7c1ef03a203dc24f862f04ea0c843274275946e031c54985fc83df036c119858b01ee0744102862f0802127c2cc859f146e28fc06781ef0b1d08ce24f81fb899e17f20f8c0d11525036e2f781fb097a0d7406d80c7059e0b5c06681f10466182c4b18a1506221924319833f0586083431f82db099212cc2618561038a03d42a184270a062a3c552865508c201b40e984ff04fa15ec13a81de846707ec2f784bd01b603340f880c7093e08cc16d8a170a6e18bc4ce423386ba193c22082eb060e140c30440db81b62a7c2f8418f942e2aca06dc5ef03f612f417a8579031e258c18881f105b602d419f8215098e285c16181a514ae14dc06d85df0bb608cc4ce41f18b6e127c0f885ba8af3169410a819f034a175a25ec0d7017a0c344b18a7b055e007c25e85078c622abc30144bd8a0e03340cf84bc8a0f18242b985410c0912f607a81c50016007400c8013042a1a7c31d81b7148e1dda00fc00b003a00640098495003e15a42d885af019a067c17a8777009e083425e850704710abe1578a508ab329ec2bc41fb83f606b4348855906ae0d1c07e84670c9e246c2dd45598ab229d448d85b68ab328f4505853512e2293c317855892e303dc0e880cb12e1197e147865e8d2317bc0fd82050baa119c200835b0b8e06b42d080fd05b60d1c1a68a170b96171429b869083f7035c24f81fb0a5a172a0fdc0d70a5a127c2db81fb14e92a1e1a882050c5a100412685a70c6129ee18684ba8c9f0814200864e94eb08142008648949f0814005801d0032004c200801e83e3002c00e8019002612540f88a3e9463067c10a40bd840a002c00e80bd0dd9283e2368a0e942b0c1c22282ea818b0ab40624a0f86ba03ec50749718c5e28da4b1c44512af0d7406a82ea87f30d2c16443f792ae258c0b2897080cf019c1b0416d865205b21b7c3f706de0fe2504c7b311d2257447747ef80ee01c4365474d858e296a280c227041a093411c850104f1150607a82ff041a01cc05a85408e632a7c1838a4e8dcb025413d4371858a1c341c783708a430a4437241e583ca1484297468b867e0bfc345870c847f10c411f8456894b038439842cb81de12941654243861a29b415783c714660d0c22b82e50485155e153827e83f70cfc05a81d914ea07ec53d403380662a1a27ec427146103761a380dd0fdd10fe19f8a7c87c30d0403980ef1412196a1d7c08b095a2a6a1ceca7b03f6257a121c24306d20e7450a4045808a0eba1c9c19f0fd10026004801b0d09092600e800b017a1a1211fc56309b62aa401a82ad047d08a61e38248821f03bc11487b7021d092618a896905ca115c1218249086210bc50a4385869a1d32089c08b07c22b3408942e388860f0422e402786960ae42008431125e115c2ab8205072600d400d82e3088610fc5698385027e13f2007c027001d11661a5830708621162557c19f019a085616d8a4715090086010821483d311040f44a91829e249a509c1fd142627ca53fc20d094d29ee07782f514fd293e20084310696059c39340fd8032007407e8a0e9403109c521411d80a20cf408e44dd82121374240496b855a158a4afc33f15a125761a084e2831b013c0c6495582461b9a3abc2fd0639120e1a5846709051b5e15785628d230a3c2ac465f86720d82296c30d0d2113f61e9847e88fb127c38243a384ce01fa096c3a30259117e27e852d08bd0e960a983a48777009441043a5874a08d41c5812d877604b2120c14d074a00f44b54173848205ca23cc02502e601e2191c47908fa018403c4141874a0c8a014c0290281196632f807500ee196232fc65f00e21b5a337c66f00e201d43af466f8d9201dc3374713811603bc03880a3095a12bc3898a17155d012e3ab87e28093012c02446718ce20cc427247718252049c06887708d0707540cf868292370cfc05a81d1038a15120efc04f052a02820edc1d10342204c0ed4115819e10f40ef8114902b127c24e88769007126c42a442383ce108a386c0b503c909961a582b9125e10c4200847f006a)) (q (ReplayFast.packedGroup 6 0x6da15dc4d7011906fe3a381c5108d05c60df8795039e1e62075c74710ee1e44075883682d70aec0b8899f02d6256a0b8c17102ca259a15dc97f136a058c4e842b187ee05ac0b8899a812703540f68092855f2aa42a984da851f27fc3b94277917a235424f88d884db0d341364233884e150a00ac233124d0016002801484eb0a5c19b4249867613ea123c8f102421eb2119c9bd02b22662112c31514c501060f68040843f079c049402b8056089210ec2f114dd085617284910501084605e8126841f087c489838683ff155c00c406f860201ba0fdc2f50e1907be18186c2836b162c54541ab85ea0b120d4c34714c1045623a811480d701ac1ef418b869208720b7c7fd003105a600c855082370d4413b410d8522043208ac449031503f61a186e281ef1edc0db40c788860eb44b440a5867607ba046c1c90925015638280b50e9101263038609093e128445188a1151628ec405844111260fbc202808111320a3c046888c8033029402a8049003217bc2d680ef0b16189c311857505f22af2052c0490422015607b8049021600642f78055014a02f414584a5003e15c205ec34706d606641878122814b12743f985ba80ab006402a84a101f901563f980f6809301240638611014a012406380550c2e00642df81150b56164430881a906ba082415d8347017a119c2728615066617fc19f80b501da1fac3f484b9084e285c2998a42822b127430f40c780aa17d40b485be817f0ba423940a58b7e0d7400c845101a2029405f80c7061e11a40da40c7817e015400c80fd0c4d02fe3f885be814b16fc02a80490c2e0c3c09084250092187c00c849d0c21015602a85be812f0d2c50740558032114413a4019803216fc2f685f9014a015400c8357154614b202ac5f9014a01242f780550bfe025c3f9860c812f29ec30282af0c0615cc0ec808b103e146426c85a901de044202ac0a50bf217bc2d289f309a2285c07780550ab22acc252405584fe0a2c252801f83921c4a00cc0970bea04542fc80490bde046c0fd830d12c604840b780bd040a002c00c801f0b2216242cc8a7b055e01ec2cb8595052201cc10680c71305007e05e830d12c6015453d801e80ab0c344b1816f0016007405e80bf040a006402a860914f60abc05a807b0c0a252c3014055861a258c0b780cd033e10f405e8351001600640098a7b055e01ec02a81ab0c7a294c31841ab819a067c21e835105660bd454284b70896089c0b4861282df02f42b9869f0ace15a42ac819f019a0abc25a857682d30d1c507411b945217e200fc2af003d04562fc80a5040a002c00c801314f60abc03d85750c4618842d68073022a04842c980bd00aa013c54b8918822b15d43118073040a1b9c54b8950814b025c2fa40a185ee203c25f8168812f162c2fc811b0026006404b857106be17bc102820702de0ac418883c7048e011c050808b022a171414b85a1133a14fc21c8a5a81430a5c05285c5022a0ce417785a106c201cc29f8439014102961028401052e029452785210c7902964ce853f087202920b7c29714a205bc045898506be049a0b7c205001600642e281150b86083403d88090b41046e2fc858b01ee17bc2b8829706be0814103816f0c460ce420086250b5a0bbc03983610a6e14fc28684390a5e2a5c3108311078e091c02380a10106079c3b8811a82df17e42c58205080215c40b785ef052e081c24f864f0c8a16ec4ce85370a7e143421c852f152a0c441e38247008e296a0b7c1eb01ed044e0588a7681ef01242f440db816a29aa063c363141d031619d8a7c8093031402481ab094203dc06381c501ea036c19f87750c1606840e7857b03fa13cc50b810700e2179206dc77501ea071410282090c1619240d081cf0af607f42798a17036e18fc1a48ac2818f036c25080f70eea044c226835b0b36031c18286491236140c2e540c7860206a407a820505d6255c06385cb042a0744555864901620fe2089c77501fb127432a40f78eea16da06dc2bb040e0c4c0d1849d09421dd432a40c581b60dfc1c0837d06f217da024c1ab01b617bc07b8113009216e40b780c506ae06b41a38467041e03f427285890492007a0b7c49d0b7501260248357035a0b5a024c0c502de012417e80c504660d0407a81c5040a06dc27184c90a1e127429785d5152a1bb418180b1010a28d42cf40858352013c23540498016006403d80f5038a089c1a8820503fe004c2b286410b06195c126828d068201cc0db84e308ca130c2e88579097e13bc13b812104f20ad415b890312020fcc1f880550b3a02141c5804911ed0bf624e864482df0f8c06280f5038a129417e816f0c810bf6126828d06822ab403b877e846712742c3416f893a21a2089c0f70356036c2f786350226127431b41138b5e15dc0e280c50c5a0d0427185c30a4a16542d785030492141a07bc1ab01b608cc0d580db0bde03dc2c181ab094217d207bc1130942127431985cb0caa119c17e8227052a074407b808b022224cc21b844d02de0c72089c6510ba218d414b81d1022508ce119865104eb1fc45534233894212743f886548357036c2f7820500160df41bc80130c5217642ba8233092a188402b83c9052a0edc0288a99128224fc2848453090e14e40d5862704ea13ea0d5c205055a2a5c37386ed024202c42c981ab01b1125611987f101b6) (ReplayFast.packedGroup 6 0x11413f82a70eea29ec055865d00e600e41a9833f05661bd437e80f508ca29041db40ab94f61bea022c27f054e0a2c18683470eea29ec1ae833f094a1964022844501aa144c0088083084e1bec32e80a3095e0ef410e86f8808b29ec1cc86fb0cba00e437c833f041a0b1427c86f303ae15ac3704039867e0afc387839f0e2e015417881e4800300fc13f82a7061a0d1c3ba8a7b06ba05c405a80010072111406a8011084e06ac29184cd05b620fc02280730202137c11e883c808b1abc11e86788023006454684550786105c23f832b027e00440b4403982e200e413f82a70eea011403480ab0a46133416d882a815702d41d0877309fe09344454069955e02aa022c27f054e0a2c186877514f6011441780cd155e22a40c688ae808b1a9c55786b080731dd453d80db0325000605a827f05160d1c3ba8a7b06ba0afc23680fb073201fc25280c1007200040f18513008a01dc47c894900d212344a640458d3601c4053804f009a1f3a000c4a500fe0e6423680b5068e0cfc02280010542040447c84c709920ccc28f850f0496024e0d5821b04c5011605a869b091e01c4053804f111100e615f80c1094a29ec03f839901f611b405a827f054e00641a38775061a0d7410187ef088a03540f188f9041e10b402c85b3008a00e40cd81890125065614d805114b5064e16c88b283230a3c08040db90be08f43de40ab86a60bd41598393019a036c0cf843d03ae113425b84b914ae112c100838f09d215841de8195032602ac0c842a180ee1cca101c0b5067e080c3f78101098e295c28f80db092a07ea101c7fb10220a8440c403f82e200fc170849f04061c02170c7050407080c24f82030392085606c847d042a111405a808104de0b64180885e85b31f5c1f688d884df22cc18088ac81b3072423e80d9042b109c2a180f5109103661f5834d088a0bd419f8a8f01020cb406c82db0586285c10585370ffe09aa06cc0b5067e1efc45681a500a6036452b853909f61ad20e4c2f5067e072423e821501ea2abc1618543112e083421387d1111d085605a888505c222ca0e4c3eb08fa072441c4213884e0f52101c9f5057e03040e580b50252265a0e4c34d016a0e4c06680db033e109c22684b9151e082c50b832d0d2609ba01fc171042a00fc079c49f0e0100fe0b88215093e03ec2298171042a00fc078c1c90fd900fe24b8865106a000617a80b506a60cfc1598393019a036c0cf843d03ae0a8422684b70972121c16c8201071e084c2748561142e06440ca8193020a0c64210803f075603cc078827d000214ac1f88202892f11b45478427072620d210ac70501f6114c10a42e1819a036c0cf844d092e12e412d8a64842b20e41c9842705c20852055c3ab0155125644b820d111d124e41c849187c221a2247c0b501b6291c1c5447d838a2122111c2230e3507de1ce81f701de0cfc08284c714ae0bd42a281f91249118e36f87a505421e821e6c4a5031f063c26842238f62246c45c418784461e22055c42105ea0d4c19f82b306e210a4231855504fa13041e68187015614a21c5c3990716129223ac095079111ce35589f30ced114e0f6867c863b28743b940db85ea036a150c0cd033e12d210ac0fb03ce12a20b8c32102e21fdc41b4171842a0c843f986a302e213b43c8884701ea06fc18784670cb6033c1f0886705420aa4436831d10b9085619087f110ee1e4435180ef0fe606fc423845303a2219c4d0821510d911ae45a895d1161023607789f30f6e023218ec2f104a210dc18e446985e22ac2229c29d00e627ea0b8c7f706421c0c23487f10fe60c8452f817108d6257c229446b864207040e28883033e28043f4446988ce1fd4190870306420afc0608801016a26543f8812488a71e545188798889b0cfc5428a2303f5112605a8702888f20bc418895d0d2911060e28782884b0afc06080b50396265a206c2bf0182049436c80b5132a067c3c044058dde0d1c217847e87f3103400c8a3887ef06743dd41198f1e2114077833f020a046449443e3816212c21d0c33f0e0e21f410681fa809301241d083df8fe203721d0c3a110e50bf61f582fc8743214424e887483b70a8c14d874c809301240ed848f00931fc4024848f03b7076c24e83a111e5076e478849f11e901261ef87f30fee01241bf88f08093012425087ab116e07140ed43df86fe233a1e4c0d10a290ede07a81c5020d0e660e484a48617048c18540498092227a163c4ab0a11046e148811a854703d41cc42518116089c14a8932845f0a8c1c28167045d029e08082c7014d085612882a3080a157c10a868686ff0e1c203880b06fd0126024888685130a2400c43a1876e127c1d043b791a2126c4694387870e21d21d0c8d3094223d21c5c07102010e1e24f885086ff21cc2508850817f02fc4f8437d80e2251a1bdc06b06650dae23e870080970dac0254185830a2054401885285630ac44e183f702c6269a1b9c5310f950dae250849d0fc10d8e1f483eb0802295401a808110490a061038209050200621b0c33d04390d6e20480190fbd0d2614c80a4845f0cb4117813e8037030400d8339827e0f7219bc31505c62864346882880670d2c1d0803314990c4e14e87d68603083414c880485fb109c54442eb86e60dec22340f781ee1dba172ca3b0a750b5e0588ac6858b01cc26584c50ef2)))) (q (q (ReplayFast.packedGroup 6 0x228c0ad8898806b01940648307069610c4497840114ba2a34102803501b2111411280a70102209c00d40d981b20cec06d849f08de24bc05888390bf628440e0873081b7036423780db093e174a06dc401040a116206cc0d90802081449780b1060e10c4546834b14ba17cc41a873106c607041ee8a11027e0d040c5886481b3100410285c908b10326000887106420e1a059c1d51425029e183843308b5029614686f080cb000403280a50a4a009a052c69f0a4a0d1c26780a514f629b44318073014e07b4098805910ea210c0e9807f122d029e34f8a7b10c601cc1a0834714da210c1db84c714ae1bfc419819f019a1ddc42d40a5899e1a7c13f8525068e0c341ae80fb08da079c09c84a500e2029c22280d512ca101453d8a6d002201fc43a813100b210ac052835b091a247a053c69f094a01c40f3846d01f6133c13f834706ba29ec153807f10ea02940eb8832814b23fc199841b00d616cc0b5408782421b9a032c00100ca127c53a88710be61162034c0fb03ce04e410f406580020194034846f004e021c19d892f01621a940528a4b142e14dc27d8431060e2a341a58a5d0802081449785fb10be0d8c10c8338814b1004102861d1045021e034846f004e10041028653104501a6267887480cb000407d806908da01940e081bd0e610196043892f06ba0ae423680fb06960ccc1258401041602c405280a700e601943be8100814f10c404b846d03d62a3c321805e814b025c0f5858500bd021e04b81eb0ca6017a034c1eb10e9017e497843106960ae41ae80fb08da11fc1e98362808b0d7407d846d04c9008e19f831c800300040538069000e036419f82b3014a0d4c0228775017a0a9c0118125038a119402f81b70986131c50584eb01c213bc28f812f03621e9c32388db049e08743b980f70222108405b80b3010e113a02fc0d900be000418784bb10cd008e06c806900be02f41538775014a00040538007061e12ec362857d0b021acc36686c90cea1194011406981b2149402fc0d90002017c0918a45014e032405581a90cc61c243888715038a257202fc0e706a6029c06c8001067e0acc06d805f0cc61c2438880f5038a11940db84c309de038412580f30e29017e19f82f500d2049407a846503a60b6c16184c3040213ac097805e824b029c09240db814e039c06c8001055a12ec17683eb0e0603641a2833f024a0b0c27f820b01b50496000884681cf029c06c800102e222ec38e86d1024a21a42a080e6824b05c405380011176036415488e307da1f8a011c1c5067e0acc070802309860a8a08ec24b0d11032608e80010b9e173436e8799155e017e27f81d308ca03d40e282db098613ac0d983d10a8606c421084c70a3e158419f82f505860e3c1a9842906e2155421d84c104fa017c1d380c902a90476000817111761c7448d87b2814f036400080a7061e108c0cc84a505160a9c3518791003e21b2053c0d900021dd41cc84a50d461c0c224885d140a123c03880ab014e20dc3c8829512ca21b208cc2f1051a1402079c095141903c60eb81d31105039e3ba88e281c30d4440e40db849609aa06cc0a5093e000443b40a5800205c443d404583a607643cc400781de03d43cc40018002001c02280a514f609fc15380d3067e02362528399088e03bc4f9808d09a2152c34d40d381e609fa052ca7b057e16fc2de86730f1201cc3ba827f068e1e1c0c3828b054e0bc43c582c1084e205a022c0a5000e0004069849f13ea011406c8225084e036c08c40d993ea076441a89f3141613c406c40d3814a0004003849f057e03840698189024e039a070c04503b220d44f98a0b09e203c406cc13303f9034e069844503c2065a052c007000205c406c80a514f6090c11285e3084e0ed4352885f0f7a047443440a581b2029423e879301de0894213887905de038206cc0a50f2611f406c40a5867e029453d827f094a0e643f7879301de041c2618a0b13e620e4079c41d0bc5029619f80a5088a089451984270f2603bc43c82ef01e60704517885f10d208741df826081e7089421380e19252036e05881271435029643c82ef0f26036c0e08a2f107221a40ea80cf014a0a2c14c822910bd036e3c980d990721ef40ea89f3033a204a003c00102e2001c06d80d90a5a03ca06dc70501b3036c296891b01b2127c42240d981b6246c05a852d0446072406c8445146609ba06dc52d01c2036c296812508821092070c52d0dbe038410a822281c31e6c36f8aaf0f2d001e0008171000e14b407081d9073a0daa070c52d0089036e24f86da808b127c3c7400788da001c2228a33008a1c143de80db034a21a417e8a72808b001c2228a33057e1b7c3b68045016a069453d80c1024a2652003c0e1000e0d7c20640e18e0a1a0c41c40ab816a07da022c6df0eda1e9411e87a0800f1ec43cb8a7b0486118a000c171000e000201cc0730321001e01c80450a4a001c0ae849f02ba0cfc055813313ea211407a80e0800f034418a844503da0894519800682bb057423e833f10921ef441c80f5033a038615d80e082bb21240e7883882670fdc41a403981f611b401c40ab83ae074c44040458d4a149424f86a08073079c23a813900320cdc1ba83e507fa0574070813304a600e403f803f83f205aa01cc46d066e0dd41f283fd02ba04cc129807f056100060b8803f0002) (q (ReplayFast.packedGroup 6 0xa9c43483990019015601a830f03320a2c003800309760a9c252808d003e0cfc4354035800e042c0918003006a012423680ef068e0c2c53382df01561c1437c8a610dfa094432e4007800e01541ef85250ce6015403581c501ea0f7c292830f00061dd40ad84bb0f16061c073878880d701540358347010e0f7a02ac05501b201540358003011e0cfc1878775097614940cc88690f361e841538073041a1ea425e83b680ab01ac00180350092015435a86650eea1b1c1f6868080ab01ac001803500920cfc000877510be212423e870500aa03d404240d98a4a19da047c5250f5d01ae3f9806b08461e4a035c06b0fe61dd400087050d4a0154564885f0716013c50f406b800600d4035804880f70f9c135406b800614943f987ae8007000424e877500f6000c352856f0ae2036a001c30300d6023c03d80d9038a12ec072810b126a000c074c00d10d10396181808f00f6036425d81c50926000449a8a69086e03941f089f3019e21643ab886081cb20bc4ae883081b30c0c42485e90bce24d425d8483108220fc0e0895c811f01ec03585250f2616f42df80da810f11c43c1400388ce000a03dc00112d61274181834306ce0a2c03d8a6d126a129404386e910d21fbc352828b0f2603bc00f8ab311ba132425985e10fb9021e252807b010e023c07787f30d96063c239408f80f61fcc33b40878732129449a8087003e023c1f08860811f1fcc44e408780f61fcc3c9407b810e01ae000806b12aa01ec281849d159101ee0008a7900d725543f8806b00021274352406b80d60c0c1a184bb14da0004016849d08fa21a403981cb12d9003e00781ee805b0c0c1a1802d00f6001407e406b86060d0c1b3893512aa12ec15c835701f611b4199807f094a00cc035808e81930a4416540ad81de0432052c29101d1022619f81fa81031284000403588a200d2030c80b07f60ffc4a18019143101060a9812c807f0e24120400d92ba21ba004c0610649000e36b815b060612ec1a1835705721ba40d184e707fe08c4001800d0d0a02b41ec4007893a0006000803501920024024830f14ce0e640048001006a0324003803f10c62284024835f048e0f8434f403f93de0122004c0d9019224d400c856307321dd418184bb00820a2c3738343000e00d441b80a5024200244f68081007e022443340a5806a0324003830309760e6406c8837006a1e441f08866808303242b1828b0dce0c0c00380350082029409084bb126a0e6425280e501d60f843c840eb806a1e8c00f88e481cb22543ca895d1135029623680c90dce158c1a183030572001c1ab8035024627b407d8333097624d403584a50a0a00cc047c41b05610226039834101e607f2020c03501920c0c003804108461aa433a84bb01de27cc1e686c8808300d406487f308da1b9c1a18303000e0d5c4f686a90da2048c25d81d703ce1294282866f12dd00fe0e780f11175001e0008035000e03243fb88f500920c3c01f810b01de076425d869f10c602f4039828b054e23ac0458660807f000401a800701920124325864d00821eb2003c00712d60322003c0c9000e07b41a1830305720d5c04480a501f6144c047832508da1294019833300d609541f2803e814b032401a8007010e07b43fb80d510ce0324181834306ce29b401a80d910f601cc1a080c907320a2c044834306060ae41ab803506a60294384871501ea11940e983b7049a039426184ef11fa242c0168322814b01cc0648089006a03ac07680f5023e029445a40eb80e60d041cc80c906860c0c01a81b70992143c07589f904160b24002800f064a211c50281d3122d03ae01a886c81b300d435140a59156020c052840f03bd022604a8409054e0b9a003c007021e02241cc80c906060d0c1b382a7051600d4252871310d9022607781e101920c0c1a18367054e00643fb80350d9215fc36886cd068207641cc846d022a01fc25284d30cde2ab43ef88fd0986260424580e0800f0324181834306ce0a9c53687f70dce048c01a800707320364044811b1412049446b88e5022203aa092c03512ba06dc46d84c9096606543ed411b81920c0c1a18367054e29b43fb80350d921b44366834108ca04942618105022302c415e84b081131e8c2e685cf0cea1ecc3cf87a7068206dc1a98465049a130c264811b09de12fc28783f307e20ad415b80a5011214ba087c0350f2103ce27984f9142e0b143f2810081b31acc23587988193036406440eb83ba022c14a822709a2135450b851714960c5c13c40d980020dfc01a81850fe20362073c4bd036d036606c8127061203cc53482e9034e04440738035037e03aa073c0350222039c3fb8035022206fc24f80350222001c09380d90f661b4453881d1067600d4525810f09860b3c5058acd14b22b3c4778a2511d1039e30c861b01ce127c45d4125941603841698a26807f00fc1584111822200d43f9887a814b09340524111893e032206cc0d901e700d40c240d98fee0362073c6e901b7072c24140a98152106c0b740d98fe2156c01a87f3037e00d438180350f220d9450584f113da07f2064c03510ed029e1038209051102060f9840a80cb10c4497834b14ba11b41b1847e806b00040328035047e14b406980810f1a0e6434f80ef14f6218c07b895d0aae2262040c69f14f6218c1cc808106421eba040c3e112ba) (ReplayFast.packedGroup 6 0x29c03b804a8043237c470849d1185007e00f8021002d007e00a817d02ea05e403b8135002e106c01284a5007a031c4fe8109004a00bc0b0801f005601340ac8237091a261c363827315021b3a01ec03f080e029c01e404b87ca04d401d804b14aa016200fc01f1229012e50c8456803f24ac0b18922802b00542088016802b005c00f8015026e00f4343820903060152020c10f10d2127424f88e6802b005c084801707d6005c1f48077003e0f5c09b841b050200540358456802b1294025801500c6010404340778832005a031c06300f9015e1e38056808302341f5800100ee043a00fc01f0212005a01fc10b0002023201ec4f70ab900ee1cb8390805f26bc4bc8163139500ae4d489c502c625ca010c3eb00fd007e00f817f002e106420d84a500420fac2a4804b08a200bc03d802b13be05844dd89ad071205041dd803b126d00ae1f5803d0bba1f54398829b05221f4c3ec822b06d20c44015854c807b127c189402f8f9219ec3e187cd053a275c24689e2803f005c20c841b003e26244c98987131a263c1d48389029a00bc000807b0e56127c250829706de151c1dc402f8f9200bc33d401f802e106c20c8021008201ec00f89c113ce26cc4f1803f053e0a6c1f587d4803f02044dd89ad1392277c01e83cf0712050424e801e810309cc04087d904f62a043ea829b0fa50206139849f09420a7c1b7854f04d2128c1b689a3137901ee2b6867f093e02a434040418f9219ec01789bb135a27244ef803d0712050424d89e3079e007a017c29d052e1f0c51087c48043005c20c80e8802f005c0ba8020804b026404d40218082005c0be808100f6005c01789e500fe095c252841f13d20e8c15580dd139a0f3c0bc8025021a008449d407b80fe005c09a83ad083a01ea040c01702fa020420f8017094a01fc1d18257055605e4012802f01e6036406e810d02260f2c010c45f004102062528395002e05f4040809d022502060bd817d014e0eb409a802500fe0f14040409d872a005c0bd80ed083a036c04e80d904e610740bd80b3000201fc560866c816705ec03f8a210d7502ae17b834880f72a8403d409f94d2061204cc09f12ee02644c6409f813e02744a2408782362582030c3270f69005e26e848101e204dc00b80b3015613d42338061090a021c19a834b00021f243e587c70f860be433d829d063e01cc05b897b12c225644bb8067071a04ac20a897c815702ac059c0f101ca02cc0bb868681cb104c07440b3802e039c059800101d6107c08883c701ca045413b86b9053e231a059c0eb022203943b080b30e9d039e00b80e701d7107407440e7811a000420f8111021e039c11080eb1506047c0a589b104ba256208fc93b04ba2452088ca2d065a09b2087c8cb118e126c464410b8d7e1b0424d86bc81e3005c020c4dd0275005e00b806300fe28b4517815e802f005c017c02f0901005e02084150806102403f8017003201ee39a8a2d069a0ddc0b3832d00f502ae05580010f71010600b807f094a010420e80f105020f041e18734808301fc20f82ab04ce037423c804081e301fc27a84a5083a043c03f808d009628b41a68001065a09ac018882100f209ec07881730216044c139809d0d75031e0be817904890166063845d06220162072c0e90222107411080e502290096012881a822b05144e940eb81d624da088c111152226e2088c1110296053c4d2411192460524496410b938226cc0a5893c81d303a408589d5029226ba075c9ad029626ea06cc9b302ca273a04dc937122a026c4904041822a03640758041046a24ea075c3a50222248a06ec0dd13b9039607289dd01ca03aa08dc959029a25e208ac0f313c9044e491893b02230594495410b821603a2087c0db13c104364e289a902ca2762085c151029a2692025c04b06e5039e07289e101ce25ea075c25b12f50056075801481fb2ae40bc82eb028d036606c89be81e726bc0b289ca81d703ac0a68153124501064f489e5136224ec4df8389008103c64c880ed930e05944c540eb935e24e40a589bc81d326f44cc81571371039e12d89dc81cb097c12e825912e903764d58165138d036e4e48165135903664cc8165136d02ce24f875c81571cbc394408f8b76127c2d6408d8ea60234250849f0ed502363b3849d0ed1021e396872909421caa042caa70caa189c24e865081030d343fc406b9432295422e82dd07650156103828880530e6c0144053800201c403b86b8809b26cc4be8163139d00d6497885080130ae4004402381ea008a001c0030cf6014c35b4003809e01343e040018102000424e80030fee00d2001c085000601ac41a800313ea0152035c00300d61e3a042c0030fe621e2035c001093a02043f88035800621e200fc3a9028613841fa400380021274001400d867e0d044314007854e02f2001c00d003e1fdc3ba815b14d210dc00080030d3e0bcc159800706aa1a5434c869d13e6033c503401f8d4a003600f87f7001a001c085847d017a0a9c15680e8803f003400380ef0216000c01a80bd051612941cc801f00aa1dd406e8a69054e0ab418782e910fe224444c888b03b6044c2344055800206840594035801a001c085883908fa02f41568490801b003401a86e90d4900d6001800d0d3e0cfc01a830f000e12ec0cc82a70119003601a830f0332015437480070976))) (q (q (ReplayFast.packedGroup 6 0xc3c780170f0a127c25087930f22202c00e81b512860fbc3c3878901421e2a008c0110e71002e001800a804702941d740098012019200ec00905c9006e00480fe803300241684013801204fa006c85300021d12005c009090200ec1a3830d0e4d002600c820907020e0c1bc858b001a002c29383f908ce1a1c27381cd004a002400080070c02188c31085c1019e02aa004c0090b7212842d6400b8016003600c82a70035002e0428009801207fc0124009801200644a1862b000216ea004c49f0012170400385ac8013002c17d8205093e15d4200858b0c4a188c40380090b59002e005859300021622005c01d0016004c00685b501c6015c4b4401d803a07c40908025000e023a00ec1ff024d006e2048280802f17ac00085a2802b25ac01840098a72295c29b8a170a6a282c07780b501961bac11d8102800f00ac3f9800110ae0d7c2448185000e005c1a5801b0176005418480d106ba100449782050172002423680688013000430780088037000400380150912005c1af8185008a183c00e4017800e005c011801b00560f2410b8083153a00a2011c48906be06141bf82ef002e006c00a80070676000400880230792085c3f38083007a2312011c0210791005e01580010046006c003833b00021f9c03883c908ea020c00b80668057005400840298002213a010c181063500761a58431080229741028336802b0d7c00a401b80021a5a00ac1ad0396126400a400984320d2c15c83c7125e10c4004800d14ba07d200bc2931589003600e820501850026221822c800f0d7c000812906ba0cec34b85ed0dee17ac0068467017e19c441d882d01ea033400d88550052037c42580070696120c18281c1002e02c41d8884d0012253a003c00101822144003899480370bec00085eb006a06d452c884c801b00042f586f70d2e0d7c0948185006a006c07d846d005603044288909001a0d345478359084e09d4427401b80021bdc1af8185006a0bec2f68697107603d452c8033069a0fac0108307086224bc0c58a8d14ba006a010c00110ae1bdc1af8185006a0bec34b883b01ea296401983eb069a1194094835d018221444848907007e0084372884f052e14f401c8804804303d419d834f00420474199403f87d60cc40b68a8f038208ca01ec29700e2019a010c00100421f9a01ac001016202d401a4021838e008201cc20b00da0182017c02f145900a640080288063000c02e402f8b1608ba015c09700bd009e23b81ba804303d419d810512620082012c5b70002189a011c2ef118100861bf80f50189005e524806e8023000441d400383961fcc001400d80fe0df425240038022000442b801100021a5c0018011001a00f40e08021000220b400b8784804328a40698122801b000c00885250eea009c01e85250062003413f828b068e07041538021000e0104012802f004600aa012c007056600040398039007e040445f88a508c200942614041868e000401881c108da00fc02987e6807f0004003819102021c2c45f84c70992093428f850f012500f6018803380022132010c00110a1007e178802080231d24333873b0022000c13f82a70516007c01e86d30a4a08fc3a084a500ea00fc39181d901160b542568032807f0cf410682f10042276c028850b00861c7a01ec27f054e1dd414586d50eb2149439081d901160b5425684a5006701d405140118cce1cec0018a2901ae048c00f8041004e09fc15380110e8600cc027820d0e821cdc066803e802309fc1538347061a0d5c22280d50022109c3a1804f05fe08341b0803d0e8101063ba873c807f0bfc16382388067067c39b401f80621cfa003c001016a1bda001c0070002000c34b40078e8e00fc39d400380620704001801f006623243aa85250f3a257400388cc8067007c00180010ed600cc3b285250e4a0764187819905161dd449a875b0ec6022c16a84ad14061cb2019c0010a4a1c940ec830f03320a2c018875f0e4a0c3c3ba80070eb61d8c113808b05aa1dec08c851b019e011c3b983e30e95007e0018525008200c40e0873b109a1e144ae8007109d005e07780f68007012437b80170092000c01881c10e7600cc00f8775001e00b441d80f5126a012c2328856809706dc26180730682212c02788f701c2213a019c7750095009607a80e0802f0124018884c8007012437b8049038200c43f3884d00ea01fc236834706ae1dd439d804b003e0ae41818435006624d44aa800f055e03ec23d80250006005a025c0b50072212a024c00100821d1a018c9ef0061010e09e848d05a900c653d834509760fac1568a4505ba08440218385157e0a0c018809100f1010e15684bb06060d1415481c10086007c39d80490dee0fac05a804b0a46133421f810101ea01b445288a704e2082c3568227009e0a54345404b87d602240d5820b0425012600f83eb08da1f9c54484270dee02d40d58523099a040403886968087010c000874680872914156821109760b7c02d8041800200fe24e8748807b147411c402f8d5a0004334402b8d6e000433540298e3227b2012c1b906f5008619e8a7e803f01243a84017921a24740b2890e802b00540bd801502fa04d400f80a7008603f400b802902ea05e4012803d08360fac252804100fe01d44bb802b009a0a4414e829b091a008454088ec804b005c00f801502fa) (ReplayFast.packedGroup 4 0xc00280010e76214c003812704ae0a74039800b054a08ac1ed8953006e0b7c188809e8017000439d8003000a214c19d884b09f614fc21c8073053a17843dc4005800a0a9c00580bc800b000400a884d0e76000c4278775000a003c0118784801f0ca4000884b0e76000c00a884d00e60d04004847101f603e437b883b009e0bfc2a084a710a2082c373802d001e0cbc3768117122a02bc48b81af12210016000884f002a213439d884b000a0c3c00885250f09004611380030a420324056804705ad0016000884b109e1cec0018015109a01cc1a080090dee013c17f8521003e129c3c2885104160ae41a1802d001e1bb448a8005002600442524013801200541ab81e7004e095431c40038d2e000600080250e8a000c00b8009068e0062001c0010e92127c001874480170a9c04a801a8007000c000849d0e8d000e00b830d00060d1c005842b085e0b8c009401b88120072009c01b0026121200ec287050a0b7451540118022071c0e1873a801b282c29a84d50a2e197c166868e8013000c0068003039600c4015801d005203bc19d80250d2e072c00b81c1094a01c408384c3142e282c29b824910960c440f488570ede20b40048ab5078e111442886f709fa1152018c7f3030900ae00380298e76009600084a10e8e0c8424f8748803b)) (q (ReplayFast.packedGroup 2 0x1cec0028853000e1e14077800b109e022c004884d157a003416789f68013000439d800510a6001c3c280030016213c0458297024e0024007884b0556261427a80210309003e000873b000a214c00387850006002c4278297067613ec2888535019e20b43fb804310ad002e0008009002e002c017884c8017) (ReplayFast.packedGroup 0 0x30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15669 : (runProg 6 (evenMask 217) (s15669,get4 s15669 0) p15669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15669 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5457 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u49 (R u1 Z1688 1) 49),(R u120 Z2819 120),(R Z4476 u96 96)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z5658,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2043,(R (R u126 Z3206 126) u128 128),(R (R Z4798 u72 72) u84 84)⟩,⟨⟨(R Z692 u16 16),Z6073,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u43 Z2252 43),Z3652,(R (R Z4986 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z7013,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u113 Z2518 113),(R Z4039 u72 72),(R (R Z5235 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5496 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1780,(R u49 Z2902 49),(R Z4556 u96 96)⟩,⟨⟨(R Z375 u16 16),Z5695,(R Z375 u16 16),(R Z375 u16 16)⟩,Z2077,(R u64 Z3283 64),(R (R (R Z4833 u26 26) u72 72) u90 90)⟩,⟨⟨Z810,Z6739,Z810,Z810⟩,(R u45 Z2311 45),Z3712,(R Z5064 u78 78)⟩,⟨⟨Z1420,Z7417,Z1420,Z1420⟩,(R u113 Z2558 113),(R Z4124 u78 78),Z5284⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5601 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1879,(R u107 Z3031 107),Z4640⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5755 u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z2176,Z3439,(R (R Z4867 u72 72) u96 96)⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z6869,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R u45 Z2338 45),Z3765,(R (R (R Z5120 u26 26) u78 78) u90 90)⟩,⟨⟨Z1519,Z7536,Z1519,Z1519⟩,(R u120 Z2659 120),(R Z4216 u96 96),(R (R Z5373 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5625 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1965,Z3105,(R Z4745 u72 72)⟩,⟨⟨(R Z591 u16 16),Z5810,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u107 Z2230 107),Z3506,(R (R (R Z4939 u26 26) u84 84) u90 90)⟩,⟨⟨Z1100,Z6950,Z1100,Z1100⟩,(R Z2457 u16 16),Z3880,(R Z5171 u78 78)⟩,⟨⟨(R u87 Z1609 87),Z7783,(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2731,(R (R (R Z4318 u26 26) u86 86) u90 90),(R Z5411 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5473 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u113 (R u65 Z1723 65) 113),(R u120 (R u87 Z2823 87) 120),Z4492⟩,⟨⟨Z307,Z5672,Z307,Z307⟩,Z2048,Z3211,(R (R Z4804 u72 72) u86 86)⟩,⟨⟨(R Z697 u16 16),(R Z6170 u16 16),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u107 Z2272 107),Z3660,Z5009⟩,⟨⟨Z1292,Z7086,Z1292,Z1292⟩,(R u49 Z2526 49),(R Z4052 u78 78),(R (R Z5239 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5507 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1807,(R (R Z2968 u26 26) u62 62),(R Z4580 u96 96)⟩,⟨⟨(R u1 Z408 1),Z5717,(R u1 Z408 1),(R u1 Z408 1)⟩,Z2086,Z3328,(R Z4846 u72 72)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z6803,(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,(R u109 Z2317 109),Z3724,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩,⟨⟨Z1432,Z7453,Z1432,Z1432⟩,(R u49 Z2588 49),(R Z4144 u78 78),Z5297⟩⟩,⟨⟨⟨Z146,(R (R Z5607 u26 26) u90 90),Z146,Z146⟩,Z1888,(R u107 Z3041 107),Z4676⟩,⟨⟨(R u43 Z516 43),(R Z5765 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2203,Z3455,(R Z4880 u72 72)⟩,⟨⟨Z991,Z6909,Z991,Z991⟩,(R u109 Z2360 109),Z3795,(R (R (R Z5126 u26 26) u78 78) u90 90)⟩,⟨⟨Z1533,Z7599,Z1533,Z1533⟩,(R Z2678 u84 84),Z4234,(R (R Z5377 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5631 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1986,(R u126 (R u109 Z3137 109) 126),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨(R Z616 u92 92),Z5836,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u107 Z2240 107),Z3572,(R Z4957 u86 86)⟩,⟨⟨Z1104,Z6965,Z1104,Z1104⟩,(R Z2484 u128 128),(R (R Z3980 u72 72) u78 78),(R Z5186 u78 78)⟩,⟨⟨(R u87 Z1613 87),Z7791,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u126 (R u120 Z2771 120) 126),(R (R Z4428 u26 26) u90 90),(R (R (R Z5434 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5480 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1744,(R u120 (R u88 Z2870 88) 120),(R Z4516 u96 96)⟩,⟨⟨Z341,Z5680,Z341,Z341⟩,Z2053,Z3255,(R (R Z4810 u72 72) u86 86)⟩,⟨⟨(R Z748 u16 16),Z6720,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2276 107),Z3677,Z5033⟩,⟨⟨Z1383,Z7141,Z1383,Z1383⟩,(R u113 Z2549 113),Z4080,(R (R Z5244 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5591 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1833,(R u126 Z2984 126),Z4600⟩,⟨⟨Z459,Z5729,Z459,Z459⟩,(R Z2097 u72 72),Z3394,(R Z4851 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6843 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2327 109),Z3741,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90)⟩,⟨⟨Z1489,Z7457,Z1489,Z1489⟩,(R u113 Z2617 113),(R Z4160 u78 78),Z5306⟩⟩,⟨⟨⟨Z160,(R (R (R Z5611 u26 26) u90 90) u96 96),Z160,Z160⟩,(R u109 Z1918 109),Z3052,Z4700⟩,⟨⟨(R u107 Z545 107),(R Z5776 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u43 Z2216 43),Z3462,(R Z4902 u72 72)⟩,⟨⟨Z998,(R Z6925 u16 16),Z998,Z998⟩,(R u45 (R u43 Z2393 43) 45),Z3825,(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z1575,Z7608,Z1575,Z1575⟩,(R u49 Z2700 49),Z4244,(R Z5384 u84 84)⟩⟩,⟨⟨⟨Z261,(R (R Z5638 u26 26) u90 90),Z261,Z261⟩,Z1995,(R u109 Z3145 109),(R (R Z4769 u72 72) u86 86)⟩,⟨⟨(R u45 Z625 45),Z5854,(R u45 Z625 45),(R u45 Z625 45)⟩,(R u43 Z2244 43),Z3614,(R Z4965 u86 86)⟩,⟨⟨Z1114,(R Z6997 u92 92),Z1114,Z1114⟩,(R u49 Z2505 49),(R (R (R Z4000 u26 26) u72 72) u90 90),(R Z5211 u86 86)⟩,⟨Z1617,Z2801,(R (R Z4448 u26 26) u90 90),(R (R (R Z5442 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5487 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1771,(R u120 (R u88 Z2879 88) 120),Z4542⟩,⟨⟨Z354,Z5687,Z354,Z354⟩,Z2060,(R Z3262 u128 128),(R (R (R Z4829 u26 26) u72 72) u90 90)⟩,⟨⟨Z773,Z6724,Z773,Z773⟩,(R u45 Z2300 45),Z3688,Z5046⟩,⟨⟨(R Z1411 u92 92),Z7402,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2554 113),Z4100,Z5265⟩⟩,⟨⟨⟨Z87,(R (R Z5597 u26 26) u90 90),Z87,Z87⟩,Z1859,(R u43 Z3009 43),Z4624⟩,⟨⟨Z489,Z5746,Z489,Z489⟩,(R u109 (R u107 Z2129 107) 109),Z3433,(R (R Z4860 u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6851,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2331 45),Z3760,(R (R (R Z5116 u26 26) u78 78) u90 90)⟩,⟨⟨Z1501,(R Z7522 u92 92),Z1501,Z1501⟩,(R Z2650 u56 56),(R Z4180 u78 78),(R (R (R (R Z5342 u26 26) u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5617 u26 26) u90 90),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1955,(R (R Z3101 u92 92) u128 128),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R Z586 u16 16),Z5795,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u43 Z2225 43),Z3467,(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z1005,Z6937,Z1005,Z1005⟩,(R u109 (R u107 Z2419 107) 109),Z3861,(R Z5158 u78 78)⟩,⟨⟨Z1582,Z7772,Z1582,Z1582⟩,(R u113 Z2718 113),(R (R Z4276 u84 84) u96 96),(R Z5398 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z5646 u26 26) u90 90),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2018,(R u126 Z3191 126),(R (R Z4788 u72 72) u84 84)⟩,⟨⟨(R u109 Z657 109),Z6034,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2248 43),Z3618,(R (R Z4982 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z7004,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u113 Z2509 113),(R Z4020 u72 72),(R Z5215 u86 86)⟩,⟨(R u64 Z1632 64),(R (R Z2812 u23 23) u56 56),(R (R Z4460 u26 26) u90 90),(R Z5451 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5459 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u120 (R u87 Z2820 87) 120),Z4480⟩,⟨⟨Z300,Z5660,Z300,Z300⟩,Z2044,(R (R u126 Z3207 126) u128 128),(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90)⟩,⟨⟨(R Z693 u16 16),Z6085,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u107 Z2269 107),Z3653,(R (R Z4988 u26 26) u90 90)⟩,⟨⟨(R u87 Z1188 87),Z7016,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u113 Z2520 113),(R Z4040 u72 72),(R (R Z5236 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5498 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1781,(R u113 Z2928 113),(R Z4560 u96 96)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5697,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u120 Z2078 120),Z3322,(R (R (R Z4835 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z6784,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,(R u45 Z2312 45),Z3715,(R Z5067 u78 78)⟩,⟨⟨Z1423,Z7419,Z1423,Z1423⟩,(R u49 Z2576 49),(R (R (R Z4138 u26 26) u78 78) u90 90),Z5289⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5602 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1884,(R u107 Z3033 107),Z4646⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5756 u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z2177,Z3451,(R Z4870 u72 72)⟩,⟨⟨(R Z959 u23 23),Z6875,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z2356 109),Z3773,(R (R (R Z5121 u26 26) u78 78) u90 90)⟩,⟨⟨Z1521,(R Z7593 u92 92),Z1521,Z1521⟩,(R u120 Z2665 120),Z4220,(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5626 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1967,(R u45 Z3119 45),(R Z4748 u72 72)⟩,⟨⟨(R Z612 u92 92),Z5815,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u107 Z2236 107),Z3524,(R Z4946 u84 84)⟩,⟨⟨Z1101,(R Z6961 u92 92),Z1101,Z1101⟩,Z2476,Z3881,(R Z5175 u78 78)⟩,⟨⟨Z1610,Z7784,Z1610,Z1610⟩,Z2734,(R (R (R Z4320 u26 26) u86 86) u90 90),(R Z5416 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5474 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1731,(R u87 Z2828 87),Z4496⟩,⟨⟨Z309,Z5673,Z309,Z309⟩,Z2049,(R u64 Z3213 64),(R (R Z4805 u72 72) u86 86)⟩,⟨⟨Z724,Z6569,Z724,Z724⟩,(R u107 Z2273 107),Z3671,(R Z5012 u96 96)⟩,⟨⟨Z1293,Z7098,Z1293,Z1293⟩,(R u49 Z2528 49),Z4056,(R (R Z5240 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5587 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u107 Z1815 107),(R u126 Z2973 126),(R Z4588 u96 96)⟩,⟨⟨(R u1 Z423 1),Z5722,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u120 Z2087 120),Z3339,(R Z4848 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2323 109),Z3733,(R (R Z5083 u78 78) u84 84)⟩,⟨⟨Z1433,Z7454,Z1433,Z1433⟩,(R u49 Z2591 49),(R Z4148 u78 78),Z5298⟩⟩,⟨⟨⟨Z152,(R (R (R Z5608 u26 26) u90 90) u96 96),Z152,Z152⟩,Z1890,(R u107 Z3042 107),Z4682⟩,⟨⟨(R u43 Z519 43),(R Z5767 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2204,Z3456,(R Z4882 u72 72)⟩,⟨⟨Z992,Z6910,Z992,Z992⟩,(R u126 (R u109 Z2361 109) 126),Z3800,(R Z5135 u78 78)⟩,⟨⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),Z7600,(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96)⟩,(R u49 Z2682 49),Z4236,(R (R Z5379 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5632 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1990,(R u126 (R u109 Z3139 109) 126),(R (R Z4759 u72 72) u78 78)⟩,⟨⟨(R Z617 u92 92),Z5840,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u107 Z2241 107),Z3589,(R Z4958 u86 86)⟩,⟨⟨Z1105,Z6967,Z1105,Z1105⟩,(R Z2485 u128 128),(R Z3984 u72 72),(R Z5191 u78 78)⟩,⟨Z1614,(R u126 (R u120 Z2774 120) 126),(R (R (R Z4430 u26 26) u90 90) u96 96),(R (R (R Z5436 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5481 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1749,(R u120 (R u88 Z2873 88) 120),Z4520⟩,⟨⟨(R u87 Z343 87),Z5681,(R u87 Z343 87),(R u87 Z343 87)⟩,Z2054,(R Z3258 u128 128),(R (R Z4812 u72 72) u86 86)⟩,⟨⟨(R Z749 u16 16),(R Z6721 u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2277 107),Z3680,Z5035⟩,⟨⟨Z1384,Z7142,Z1384,Z1384⟩,(R u113 Z2551 113),(R Z4084 u96 96),(R (R Z5246 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5592 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1850,Z2986,Z4604⟩,⟨⟨Z466,Z5731,Z466,Z466⟩,(R u45 (R u43 Z2103 43) 45),Z3395,(R Z4856 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6845 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2328 109),Z3756,(R (R Z5090 u78 78) u86 86)⟩,⟨⟨Z1490,Z7458,Z1490,Z1490⟩,Z2626,(R Z4166 u78 78),Z5311⟩⟩,⟨⟨⟨Z161,(R (R (R Z5612 u26 26) u90 90) u96 96),Z161,Z161⟩,(R u109 Z1924 109),Z3076,Z4706⟩,⟨⟨(R u107 Z548 107),(R Z5778 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u43 Z2218 43),Z3463,(R (R (R Z4908 u26 26) u78 78) u90 90)⟩,⟨⟨Z999,(R Z6926 u16 16),Z999,Z999⟩,(R u45 (R u43 Z2394 43) 45),Z3830,(R (R Z5152 u78 78) u96 96)⟩,⟨⟨Z1576,(R Z7735 u92 92),Z1576,Z1576⟩,(R u113 Z2712 113),Z4250,(R Z5385 u84 84)⟩⟩,⟨⟨⟨Z262,(R (R Z5640 u26 26) u90 90),Z262,Z262⟩,Z2006,(R u109 Z3147 109),(R (R (R Z4771 u26 26) u72 72) u90 90)⟩,⟨⟨(R u45 Z627 45),Z5856,(R u45 Z627 45),(R u45 Z627 45)⟩,(R u43 Z2245 43),Z3615,(R (R Z4979 u26 26) u90 90)⟩,⟨⟨Z1115,Z7001,Z1115,Z1115⟩,(R u113 Z2506 113),(R Z4004 u72 72),(R (R Z5212 u86 86) u96 96)⟩,⟨(R u87 Z1618 87),Z2804,(R (R Z4450 u26 26) u90 90),(R Z5446 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5491 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1772,(R u120 (R u88 Z2882 88) 120),Z4544⟩,⟨⟨Z357,Z5690,Z357,Z357⟩,Z2062,(R u64 Z3270 64),(R (R (R Z4830 u26 26) u72 72) u90 90)⟩,⟨⟨Z774,Z6726,Z774,Z774⟩,(R u45 Z2301 45),Z3707,Z5050⟩,⟨⟨Z1412,(R Z7413 u92 92),Z1412,Z1412⟩,(R u113 Z2555 113),Z4104,Z5267⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5598 u26 26) u90 90) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1862,(R u43 Z3016 43),Z4626⟩,⟨⟨Z500,Z5751,Z500,Z500⟩,(R u109 (R u107 Z2139 107) 109),Z3434,(R (R Z4861 u72 72) u96 96)⟩,⟨⟨Z883,Z6852,Z883,Z883⟩,(R u45 Z2333 45),Z3761,(R (R (R (R Z5117 u26 26) u78 78) u90 90) u96 96)⟩,⟨⟨Z1516,Z7533,Z1516,Z1516⟩,(R Z2651 u56 56),(R Z4188 u78 78),(R (R (R Z5347 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5619 u26 26) u90 90),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1956,(R Z3102 u92 92),(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R Z587 u16 16),Z5799,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z2227 107),Z3488,Z4932⟩,⟨⟨(R Z1065 u23 23),Z6938,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3863,(R Z5162 u78 78)⟩,⟨⟨Z1584,Z7776,Z1584,Z1584⟩,(R u113 Z2719 113),(R Z4280 u84 84),(R Z5400 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5651 u26 26) u90 90),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z2020,(R u126 Z3202 126),(R (R (R Z4789 u72 72) u84 84) u96 96)⟩,⟨⟨(R u109 Z660 109),(R Z6037 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z2249 43),Z3620,(R (R Z4983 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z7005,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u113 Z2511 113),(R Z4032 u72 72),(R Z5217 u86 86)⟩,⟨(R u64 Z1638 64),(R u120 Z2815 120),(R (R Z4466 u26 26) u90 90),(R Z5453 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5461 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u120 Z2821 120),Z4484⟩,⟨⟨Z304,Z5662,Z304,Z304⟩,Z2046,(R (R u126 Z3208 126) u128 128),(R (R Z4801 u72 72) u86 86)⟩,⟨⟨(R Z694 u16 16),(R Z6108 u16 16),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u107 Z2270 107),Z3654,(R (R Z4990 u26 26) u90 90)⟩,⟨⟨(R Z1278 u26 26),(R Z7062 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2521 113),(R Z4046 u72 72),(R (R (R Z5237 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5500 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1782,Z2942,(R Z4568 u96 96)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5708 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u120 Z2081 120),Z3325,(R (R (R Z4837 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z6790,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u109 Z2315 109),Z3716,(R Z5070 u78 78)⟩,⟨⟨Z1430,(R Z7444 u92 92),Z1430,Z1430⟩,(R u49 Z2579 49),(R (R (R Z4140 u26 26) u78 78) u90 90),Z5291⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5603 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1885,(R u107 Z3035 107),Z4648⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5761 u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z2178,Z3452,(R Z4873 u72 72)⟩,⟨⟨(R u87 Z979 87),Z6892,(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 Z2357 109),Z3774,(R (R (R Z5122 u26 26) u78 78) u90 90)⟩,⟨⟨Z1522,Z7597,Z1522,Z1522⟩,(R u120 Z2666 120),Z4224,(R (R Z5375 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5627 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1975,(R u45 Z3121 45),(R Z4750 u72 72)⟩,⟨⟨(R Z614 u92 92),Z5820,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u107 Z2238 107),Z3553,(R (R (R Z4953 u26 26) u86 86) u90 90)⟩,⟨⟨Z1102,Z6962,Z1102,Z1102⟩,Z2479,Z3962,(R Z5180 u78 78)⟩,⟨⟨Z1611,Z7787,Z1611,Z1611⟩,(R u126 (R u120 Z2762 120) 126),(R Z4352 u86 86),(R (R (R Z5431 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5476 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1742,(R u87 Z2833 87),Z4512⟩,⟨⟨Z318,Z5674,Z318,Z318⟩,Z2050,(R u64 Z3220 64),(R (R Z4806 u72 72) u86 86)⟩,⟨⟨(R Z746 u16 16),Z6716,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2274 107),Z3672,Z5023⟩,⟨⟨(R Z1305 u90 90),Z7139,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2529 49),(R (R Z4072 u26 26) u90 90),(R (R Z5241 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5588 u26 26) u90 90) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u107 Z1818 107),(R u126 Z2978 126),Z4592⟩,⟨⟨(R u65 Z437 65),Z5724,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z2089 120),Z3392,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6839 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2325 109),Z3735,(R (R Z5085 u78 78) u84 84)⟩,⟨⟨Z1466,Z7455,Z1466,Z1466⟩,(R u113 Z2605 113),(R (R Z4152 u78 78) u96 96),Z5300⟩⟩,⟨⟨⟨Z158,(R (R (R Z5609 u26 26) u90 90) u96 96),Z158,Z158⟩,(R u45 Z1892 45),(R u107 Z3044 107),Z4684⟩,⟨⟨(R u43 Z522 43),(R Z5771 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u43 Z2212 43),Z3458,(R Z4886 u72 72)⟩,⟨⟨Z993,Z6914,Z993,Z993⟩,(R u126 (R u109 Z2363 109) 126),Z3818,(R Z5143 u78 78)⟩,⟨⟨Z1572,Z7601,Z1572,Z1572⟩,(R u49 Z2693 49),Z4241,(R (R Z5381 u84 84) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5635 u26 26) u90 90),Z247,Z247⟩,Z1993,(R u126 (R u109 Z3141 109) 126),(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z618,Z5846,Z618,Z618⟩,Z2242,Z3596,(R Z4961 u86 86)⟩,⟨⟨Z1112,(R Z6992 u92 92),Z1112,Z1112⟩,(R u49 Z2490 49),(R (R Z3986 u72 72) u84 84),(R Z5207 u84 84)⟩,⟨(R u87 Z1615 87),(R u126 Z2777 126),(R (R (R Z4432 u26 26) u90 90) u96 96),(R (R (R Z5438 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5483 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1754,(R u120 (R u88 Z2876 88) 120),Z4532⟩,⟨⟨(R u87 Z346 87),Z5684,(R u87 Z346 87),(R u87 Z346 87)⟩,Z2056,(R Z3260 u128 128),(R (R (R Z4826 u26 26) u72 72) u90 90)⟩,⟨⟨Z750,Z6722,Z750,Z750⟩,(R u107 Z2278 107),Z3682,Z5039⟩,⟨⟨Z1385,(R (R Z7178 u16 16) u92 92),Z1385,Z1385⟩,(R u113 Z2552 113),Z4088,Z5255⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5593 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1853,(R u126 Z2989 126),Z4612⟩,⟨⟨Z472,Z5735,Z472,Z472⟩,(R u45 (R u43 Z2114 43) 45),Z3399,(R Z4858 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2329,Z3758,(R (R Z5097 u78 78) u86 86)⟩,⟨⟨Z1492,Z7464,Z1492,Z1492⟩,Z2628,(R Z4168 u78 78),(R (R (R (R Z5314 u26 26) u84 84) u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5614 u26 26) u90 90) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1939,(R Z3099 u128 128),Z4708⟩,⟨⟨(R u107 Z557 107),Z5791,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u43 Z2223 43),Z3464,(R Z4912 u78 78)⟩,⟨⟨Z1003,Z6933,Z1003,Z1003⟩,(R u45 (R u43 Z2395 43) 45),Z3842,(R (R Z5154 u78 78) u96 96)⟩,⟨⟨Z1578,(R Z7736 u92 92),Z1578,Z1578⟩,(R u113 Z2713 113),Z4252,(R Z5392 u84 84)⟩⟩,⟨⟨⟨Z263,(R (R Z5642 u26 26) u90 90),Z263,Z263⟩,Z2012,(R u109 Z3150 109),(R Z4781 u72 72)⟩,⟨⟨(R u45 Z628 45),Z5861,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z2246 43),Z3616,(R (R Z4980 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z7002,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u113 Z2507 113),(R (R Z4012 u72 72) u96 96),(R Z5213 u86 86)⟩,⟨(R Z1621 u96 96),(R (R Z2809 u23 23) u56 56),(R (R Z4452 u26 26) u90 90),(R Z5447 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5493 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1774,(R u120 (R u88 Z2885 88) 120),Z4550⟩,⟨⟨Z360,Z5692,Z360,Z360⟩,Z2064,(R u64 Z3271 64),(R (R (R Z4831 u26 26) u72 72) u90 90)⟩,⟨⟨Z775,Z6727,Z775,Z775⟩,(R u45 Z2306 45),Z3708,Z5055⟩,⟨⟨Z1418,Z7414,Z1418,Z1418⟩,(R u113 Z2556 113),Z4112,(R Z5274 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5599 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1863,(R u43 Z3018 43),Z4628⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5753 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u109 (R u107 Z2140 107) 109),Z3436,(R (R Z4863 u72 72) u96 96)⟩,⟨⟨(R Z907 u26 26),Z6853,(R Z907 u26 26),(R Z907 u26 26)⟩,(R u45 Z2334 45),Z3763,(R (R (R Z5118 u26 26) u78 78) u90 90)⟩,⟨⟨Z1517,Z7534,Z1517,Z1517⟩,(R Z2653 u56 56),(R (R Z4202 u26 26) u90 90),(R (R (R Z5351 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5622 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1959,(R (R Z3103 u92 92) u128 128),(R (R (R Z4738 u26 26) u72 72) u90 90)⟩,⟨⟨(R Z588 u16 16),Z5801,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z2228 107),Z3498,Z4934⟩,⟨⟨(R u87 Z1083 87),Z6940,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3866,(R Z5167 u78 78)⟩,⟨⟨Z1588,Z7778,Z1588,Z1588⟩,(R u113 Z2725 113),(R Z4294 u84 84),(R Z5402 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z5654,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z2021,(R u126 Z3203 126),(R (R Z4793 u72 72) u84 84)⟩,⟨⟨(R Z665 u78 78),Z6069,(R Z665 u78 78),(R Z665 u78 78)⟩,(R u43 Z2250 43),Z3632,(R (R Z4984 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z7006,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u113 Z2513 113),(R Z4037 u72 72),(R Z5219 u86 86)⟩,⟨(R (R Z1646 u16 16) u24 24),(R u120 (R u87 Z2817 87) 120),(R (R Z4468 u26 26) u90 90),(R Z5455 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5463 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 (R u87 Z2822 87) 120),Z4490⟩,⟨⟨Z305,(R Z5666 u96 96),Z305,Z305⟩,Z2047,(R (R u126 Z3210 126) u128 128),(R (R Z4802 u72 72) u86 86)⟩,⟨⟨(R Z695 u16 16),(R Z6169 u16 16),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u107 Z2271 107),Z3656,Z4991⟩,⟨⟨(R Z1279 u26 26),Z7073,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u49 Z2525 49),(R Z4048 u72 72),(R (R Z5238 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5502 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u43 Z1789 43),Z2946,(R Z4572 u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5710 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u120 Z2083 120),Z3327,(R Z4841 u72 72)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z6797,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,(R u109 Z2316 109),Z3719,(R (R (R (R Z5075 u26 26) u78 78) u84 84) u90 90)⟩,⟨⟨Z1431,(R Z7449 u92 92),Z1431,Z1431⟩,(R u49 Z2587 49),(R Z4142 u78 78),Z5295⟩⟩,⟨⟨⟨Z141,(R (R Z5605 u26 26) u90 90),Z141,Z141⟩,Z1887,(R u107 Z3037 107),Z4663⟩,⟨⟨Z512,(R Z5763 u96 96),Z512,Z512⟩,Z2202,Z3454,(R Z4875 u72 72)⟩,⟨⟨(R Z986 u84 84),(R Z6901 u16 16),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u126 (R u109 Z2358 109) 126),Z3793,(R (R (R Z5124 u26 26) u78 78) u90 90)⟩,⟨⟨Z1527,Z7598,Z1527,Z1527⟩,(R u120 Z2671 120),Z4232,(R (R Z5376 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5629 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1982,(R u126 (R u109 Z3134 109) 126),(R (R (R (R Z4755 u26 26) u72 72) u78 78) u90 90)⟩,⟨⟨(R Z615 u92 92),Z5829,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u107 Z2239 107),Z3560,(R Z4955 u86 86)⟩,⟨⟨Z1103,Z6963,Z1103,Z1103⟩,(R Z2482 u128 128),(R Z3976 u72 72),(R Z5184 u78 78)⟩,⟨⟨(R u87 Z1612 87),Z7788,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u126 Z2768 126),(R (R Z4426 u26 26) u90 90),(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5478 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1743,(R u120 Z2867 120),(R Z4514 u96 96)⟩,⟨⟨(R u87 Z340 87),Z5679,(R u87 Z340 87),(R u87 Z340 87)⟩,Z2051,Z3237,(R (R Z4807 u72 72) u86 86)⟩,⟨⟨(R Z747 u16 16),Z6718,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2275 107),Z3675,Z5028⟩,⟨⟨Z1360,Z7140,Z1360,Z1360⟩,(R u49 Z2530 49),Z4076,(R (R Z5242 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5590 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u107 Z1827 107),(R u126 Z2983 126),Z4596⟩,⟨⟨(R u65 Z440 65),Z5725,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z2092 120),Z3393,(R Z4850 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6840 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z2326 109),Z3737,(R (R Z5087 u78 78) u84 84)⟩,⟨⟨Z1467,Z7456,Z1467,Z1467⟩,(R u113 Z2616 113),(R Z4156 u78 78),Z5302⟩⟩,⟨⟨⟨Z159,(R (R (R Z5610 u26 26) u90 90) u96 96),Z159,Z159⟩,(R u45 Z1899 45),Z3047,Z4692⟩,⟨⟨(R u43 Z531 43),(R Z5774 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u43 Z2214 43),Z3460,(R Z4888 u72 72)⟩,⟨⟨Z997,(R (R Z6922 u16 16) u92 92),Z997,Z997⟩,(R u45 (R u43 Z2383 43) 45),Z3821,(R (R Z5149 u78 78) u96 96)⟩,⟨⟨Z1573,Z7602,Z1573,Z1573⟩,(R u49 Z2694 49),Z4243,(R Z5382 u84 84)⟩⟩,⟨⟨⟨Z256,(R (R Z5637 u26 26) u90 90),Z256,Z256⟩,Z1994,(R u109 Z3143 109),(R (R Z4765 u72 72) u78 78)⟩,⟨⟨(R u45 Z622 45),Z5851,(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2243 43),Z3613,(R Z4963 u86 86)⟩,⟨⟨Z1113,(R Z6993 u92 92),Z1113,Z1113⟩,(R u49 Z2495 49),(R (R (R Z3998 u26 26) u72 72) u90 90),(R (R (R Z5209 u26 26) u86 86) u90 90)⟩,⟨(R u87 Z1616 87),Z2787,(R (R Z4444 u26 26) u90 90),(R (R (R Z5440 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5485 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1768,(R u120 Z2878 120),Z4536⟩,⟨⟨(R Z348 u72 72),Z5686,(R Z348 u72 72),(R Z348 u72 72)⟩,Z2058,(R Z3261 u128 128),(R (R (R (R Z4828 u26 26) u72 72) u90 90) u96 96)⟩,⟨⟨Z753,Z6723,Z753,Z753⟩,(R u45 Z2299 45),Z3684,Z5041⟩,⟨⟨(R Z1409 u92 92),(R Z7179 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2553 113),Z4092,Z5257⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5595 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1856,Z2999,Z4620⟩,⟨⟨Z477,Z5738,Z477,Z477⟩,(R u45 (R u43 Z2115 43) 45),Z3432,(R (R Z4859 u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6850,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z2330 45),Z3759,(R (R (R Z5115 u26 26) u78 78) u90 90)⟩,⟨⟨Z1493,Z7492,Z1493,Z1493⟩,Z2648,(R Z4172 u78 78),(R (R (R Z5341 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5616 u26 26) u90 90) u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1943,(R (R Z3100 u92 92) u128 128),Z4728⟩,⟨⟨Z565,Z5793,Z565,Z565⟩,(R u43 Z2224 43),Z3465,(R Z4913 u78 78)⟩,⟨⟨Z1004,(R Z6936 u92 92),Z1004,Z1004⟩,(R u109 (R u107 Z2409 107) 109),Z3854,(R (R Z5156 u78 78) u96 96)⟩,⟨⟨Z1579,Z7770,Z1579,Z1579⟩,(R u113 Z2714 113),(R Z4268 u84 84),(R Z5396 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5644 u26 26) u90 90),Z267,Z267⟩,Z2017,(R u109 Z3151 109),(R Z4783 u72 72)⟩,⟨⟨(R u45 Z634 45),Z5953,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2247 43),Z3617,(R (R (R Z4981 u26 26) u90 90) u96 96)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z7003,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u113 Z2508 113),(R Z4016 u72 72),(R Z5214 u86 86)⟩,⟨(R u64 Z1629 64),(R (R Z2811 u23 23) u56 56),(R (R Z4458 u26 26) u90 90),(R Z5449 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5494 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1778,(R (R u120 Z2887 120) u128 128),Z4552⟩,⟨⟨Z366,Z5693,Z366,Z366⟩,Z2067,(R u64 Z3274 64),(R (R (R Z4832 u26 26) u72 72) u90 90)⟩,⟨⟨Z776,Z6728,Z776,Z776⟩,(R u45 Z2310 45),Z3710,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨Z1419,Z7415,Z1419,Z1419⟩,(R u113 Z2557 113),Z4120,Z5282⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5600 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1875,(R u107 Z3028 107),Z4632⟩,⟨⟨(R Z507 u78 78),(R Z5754 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,Z2155,Z3437,(R (R Z4865 u72 72) u96 96)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),Z6864,(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,(R u45 Z2336 45),Z3764,(R (R (R Z5119 u26 26) u78 78) u90 90)⟩,⟨⟨Z1518,Z7535,Z1518,Z1518⟩,(R Z2654 u56 56),(R (R Z4204 u26 26) u90 90),(R Z5372 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5624 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1962,(R (R Z3104 u92 92) u128 128),(R Z4743 u72 72)⟩,⟨⟨(R Z590 u16 16),Z5808,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u107 Z2229 107),Z3501,Z4936⟩,⟨⟨(R Z1093 u86 86),Z6942,(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2435,Z3875,(R Z5169 u78 78)⟩,⟨⟨Z1591,Z7782,Z1591,Z1591⟩,(R u113 Z2726 113),(R Z4296 u84 84),(R Z5409 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z5656,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z2038,(R (R u126 Z3205 126) u128 128),(R (R Z4794 u72 72) u84 84)⟩,⟨⟨Z677,Z6070,Z677,Z677⟩,(R u43 Z2251 43),Z3651,(R (R Z4985 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z7012,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u113 Z2516 113),(R Z4038 u72 72),(R Z5221 u86 86)⟩,⟨Z1678,(R u120 Z2818 120),Z4472,(R Z5456 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15669 ok15669)
