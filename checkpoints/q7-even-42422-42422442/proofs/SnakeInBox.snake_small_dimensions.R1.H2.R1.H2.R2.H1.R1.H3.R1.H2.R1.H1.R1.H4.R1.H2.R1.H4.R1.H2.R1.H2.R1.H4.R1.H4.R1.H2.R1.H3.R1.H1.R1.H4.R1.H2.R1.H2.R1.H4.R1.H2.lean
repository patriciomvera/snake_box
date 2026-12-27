import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s27251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561319952468) (lf 90117) (lf 90117)) (node (lf 15906218155) (lf 6346391613663047041048) (lf 15906218155) (lf 15906218155)) (node (lf 61028197556239) (lf 9372026958916594040896) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946225) (lf 8707691955289546227748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7379454317793767399558) (lf 1008913530189774888) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825508373) (lf 9371702681051725103134) (lf 3825508373) (lf 3825508373)) (node (lf 134154915848402) (lf 1004403883784994864) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443449529) (lf 8707800059272789360708) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 7822239234749645635624) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 15972810772) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 26940786663461) (lf 927828394321231902) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7379535399074901999670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 107763951239216) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490145))) (node (node (node (lf 1597587) (lf 878301993096364056) (lf 1597587) (lf 1597587)) (node (lf 12819243151) (lf 7084324427007554584600) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 9371900865823608832078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 8560118003799113007142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13758734481) (lf 1008900885470511148) (lf 13758734481) (lf 13758734481)) (node (lf 135802505339063) (lf 7822239229252087496734) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728711) (lf 90169080578056) (lf 1728711) (lf 1728711)) (lf 8523833459)) (node (node (lf 972878684850667656) (lf 954875276826345539) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114341567) (lf 8265096200508301541416) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668568) (lf 828759092217905172) (lf 140752589668568) (lf 140752589668568)) (lf 3457325)) (node (node (lf 31339370061833) (lf 918828891647868972) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 7600977392753112088630) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 107764488110136) (lf 7449960491) (lf 7449960491)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 878294296917508126) (lf 10134560903) (lf 10134560903)) (node (lf 62125695672361) (lf 7379535382582227583000) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 11006533668) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 1153019372953288752) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480971) (lf 1008906383028650038) (lf 10671480971) (lf 10671480971)) (node (lf 4362543145) (lf 8855301933377975222302) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 8707601867903835865096) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 999903581552427150) (lf 1008922871206674499) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047669808) (lf 7379535393577343860780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 91270471270436) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 101716168319113) (lf 900822189719748666) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9371810782835944980538) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 134154378182736) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 92919001325703) (lf 1080953531370700830) (lf 92919001325703) (lf 92919001325703)) (node (lf 8855301943827363070096) (lf 8855355973274968883224) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855378520966094717072) (lf 15839518828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 8707718984583891894322) (lf 2089207) (lf 2089207))) (node (node (lf 3422724115) (lf 1008908582051905594) (lf 3422724115) (lf 3422724115)) (node (lf 34638576050203) (lf 9371900839435329765406) (lf 34638576050203) (lf 34638576050203)) (node (lf 1007691) (lf 90169483231246) (lf 1007691) (lf 1007691)) (lf 141304358904001)) (node (node (lf 1026913085091496068) (lf 819738704729260056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 9371846803936382615596) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 101166210285606) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 11611234443) (lf 927853683088670796) (lf 11611234443) (lf 11611234443)) (node (lf 59929625468997) (lf 8855337980866691924032) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735787) (lf 6567806592340562624548) (lf 140203907735787) (lf 140203907735787)) (lf 94568939913260)))) (node (node (node (node (lf 1138821) (lf 131951059927107) (lf 1138821) (lf 1138821)) (node (lf 1450157) (lf 9371657641756916432920) (lf 1450157) (lf 1450157)) (node (lf 100949364644900102929465358) (lf 8855392028460266979400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 8707718976887310499876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1400971) (lf 1144006675268616232) (lf 1400971) (lf 1400971)) (node (lf 1387172460663029796) (lf 7379472335485979164702) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 729111) (lf 140752455090226) (lf 729111) (lf 729111)) (node (lf 15638143161) (lf 1153051260938453072) (lf 15638143161) (lf 15638143161))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 7084387486198430908456) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 792723697592205332) (lf 1827023) (lf 1827023)) (lf 3408159)) (node (node (lf 31339370061863) (lf 1144001176435408926) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302198343) (lf 8264979114614571089974) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 134152230699056) (lf 16175145191) (lf 16175145191)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 16040419495) (lf 7822194189957278826520) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434573) (lf 9372026976508780085344) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314353) (lf 6789194546121779052586) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891648376964) (lf 1080971124496269356) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 7010591510958326464662) (lf 7084387480700872769566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 97865662087176) (lf 2023647) (lf 2023647)) (lf 17114816699)) (node (node (lf 2080595979) (lf 1080976068271767587) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866551) (lf 9371954888128416448552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925349) (lf 1062947375842476052) (lf 1925349) (lf 1925349)) (lf 3408183)) (node (node (lf 97318121824421) (lf 1080958478233501740) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 7822347328837284118582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 878301993499017246) (lf 13356032135) (lf 13356032135)) (node (lf 11879686289) (lf 8264979098121896673304) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595473) (lf 14161330214) (lf 132505178595473) (lf 132505178595473)) (node (lf 958579) (lf 7674701315354766327856) (lf 958579) (lf 958579))) (node (node (lf 13892837519) (lf 1080971125167358006) (lf 13892837519) (lf 13892837519)) (node (lf 106115288719529) (lf 8265042151815214858270) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368537) (lf 1153012773199069192) (lf 14564368537) (lf 14564368537)) (lf 141304358985967)) (node (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 175926222979120) (lf 7379562415175108132908) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 101166076067876) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 128105521225897) (lf 1008908580776837178) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 8265060181606887161914) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994218402152652) (lf 134155988795496) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539327))) (node (node (node (lf 110510650499205) (lf 774711505823563816) (lf 110510650499205) (lf 110510650499205)) (node (lf 133603213631667) (lf 8855392002071987912728) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 1004399484933111844) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 9003074055346641010738) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704425491) (lf 1080966176089964602) (lf 5704425491) (lf 5704425491)) (node (lf 12819325099) (lf 6715389554328785485864) (lf 12819325099) (lf 12819325099)) (node (lf 1827019) (lf 129751902421006) (lf 1827019) (lf 1827019)) (lf 1157564758318907584)) (node (node (lf 10847144904496058220550) (lf 927825095786348568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 8855355984270085161004) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 17181229094) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063)) (node (node (lf 8633913990596238000266) (lf 1144026465202847820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285802504260) (lf 8265060184905422045248) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203907735759) (lf 6567833613938326896676) (lf 140203907735759) (lf 140203907735759)) (lf 100066498052150)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 1941677) (lf 7084306412609045069848) (lf 1941677) (lf 1941677)) (node (lf 114912858267791) (lf 8265096220299510841420) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 8707908128071660404772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624500363) (lf 878304193461829676) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 8264916051025648255006) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 1099000916973879352) (lf 581655) (lf 581655)) (lf 1108019664322756792)) (node (node (lf 10330573011789929414664) (lf 927851487487967304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 9371783751342576058408) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 1098968476816801812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 57728185999399) (lf 918826692624613416) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 7527136373262611120182) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 107764085456946) (lf 15638241481) (lf 15638241481)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 927848735823216664) (lf 13221568645) (lf 13221568645)) (node (lf 855780697633505422) (lf 6863008534118911098904) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395977) (lf 1728532) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445818464107210014896) (lf 9002839863767970807850) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1216014781350232070) (lf 878304194132918326) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9076653869361651826838) (lf 8264979101420431556638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 127552476479496) (lf 2023575) (lf 2023575)) (lf 1711434936395595868)) (node (node (lf 10551960982613777399830) (lf 1144026468625399884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7379517379178834346028) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1098979471933243412) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 97318121824393) (lf 900819990696493110) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 130854635290686) (lf 16846250155) (lf 16846250155)) (lf 3391869))) (node (node (node (lf 40133852209157) (lf 878307491057238046) (lf 40133852209157) (lf 40133852209157)) (node (lf 16174686377) (lf 7527136356769936703512) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 14966718512) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443547861) (lf 8707908134668730171440) (lf 16443547861) (lf 16443547861))) (node (node (lf 14026940559) (lf 878307492936286266) (lf 14026940559) (lf 14026940559)) (node (lf 12416639145) (lf 8855355976573503766558) (lf 12416639145) (lf 12416639145)) (node (lf 1777865) (lf 7010591485112017682440) (lf 1777865) (lf 1777865)) (lf 9445881521099734106334)) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 127554355527716) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 8560081976655523119240) (lf 918839886764146752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 8265096210403906191418) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 17181802604) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107214866432035))) (node (node (node (lf 92919001391241) (lf 878304193193394216) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089973376418857106) (lf 9372026936926361485336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 1004403882979688484) (lf 1728659) (lf 1728659)) (node (lf 17249001717) (lf 1153025970560024632) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237015) (lf 1144021520219095098) (lf 1237015) (lf 1237015)) (node (lf 16845856939) (lf 7527046293573482151976) (lf 16845856939) (lf 16845856939)) (node (lf 137453853360330) (lf 11811553300) (lf 137453853360330) (lf 137453853360330)) (lf 3293443)) (node (node (lf 11342766215) (lf 1143997877900525592) (lf 11342766215) (lf 11342766215)) (node (lf 117111747322053) (lf 9371873825534146887724) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 107763548586026) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 59926403964965) (lf 1144027564714475598) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 8265069192104676802624) (lf 15906480331) (lf 15906480331)) (node (lf 17114718443) (lf 8707655926492527198244) (lf 17114718443) (lf 17114718443)) (lf 107214867136570)))) (node (node (node (node (lf 1204363) (lf 774708756306296856) (lf 1204363) (lf 1204363)) (node (lf 16040468651) (lf 8855193843688383250456) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297862) (lf 9371954907919625748556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107185) (lf 6789194543922755797030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1679499) (lf 918841537910636588) (lf 1679499) (lf 1679499)) (node (lf 105015777091763) (lf 7084369466302363254814) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 140752455188542) (lf 1827033) (lf 1827033)) (lf 1040507)) (node (node (lf 119309428007049) (lf 1144024269602144328) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 9371810772940340330536) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1062942977795899412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162411)) (node (node (lf 57727649128485) (lf 1144006673993547816) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 130853829984306) (lf 15638012073) (lf 15638012073)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 1080953530968047640) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731336846) (lf 8264961083723387158552) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858317001) (lf 122607894986772) (lf 114912858317001) (lf 114912858317001)) (node (lf 1990771) (lf 1153055656434892842) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 918841538581725238) (lf 9731956871) (lf 9731956871)) (node (lf 3825655833) (lf 7527136360068471586846) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (lf 1711434936395595868)) (node (node (lf 122056462221454) (lf 1144027565989544014) (lf 122056462221454) (lf 122056462221454)) (node (lf 9371810785588751548574) (lf 8264961094718503436332) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990891) (lf 1098986069003108372) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 128104447402121) (lf 1008906381753581622) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 7600923351756606799930) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194661) (lf 129755526299716) (lf 7584194661) (lf 7584194661)) (lf 3506557))) (node (node (node (lf 79791760605869319544422404) (lf 954852741804097566) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132503030833321) (lf 8855301930079440338968) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178546321) (lf 14161526846) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800679) (lf 7010591508201761865778) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 927843783054745658) (lf 14027202705) (lf 14027202705)) (node (lf 12416524441) (lf 8855364983772758523934) (lf 12416524441) (lf 12416524441)) (node (lf 1007709) (lf 7674728314962298044424) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 125905424130181) (lf 1144046259834699888) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 7600959372857044434988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 17181212708) (lf 15638241477) (lf 15638241477)) (lf 3490125)) (node (node (lf 1400875) (lf 1080969473349779520) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9371954898024021098554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 7674593222366639472676) (lf 69826438324303) (lf 69826438324303)) (lf 89620802043934))) (node (node (node (lf 6198790635083801870468) (lf 918841537642201128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7852204083) (lf 7084306415907579953182) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 1099000915631702052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577798329) (lf 1153055657374416952) (lf 16577798329) (lf 16577798329))) (node (node (lf 10268893331) (lf 918841539252813888) (lf 10268893331) (lf 10268893331)) (node (lf 1581229) (lf 8855211866882985787432) (lf 1581229) (lf 1581229)) (node (lf 6241820749) (lf 13153894420) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 15503646887) (lf 837756401773658142) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 17181261866) (lf 15503777959) (lf 15503777959)) (lf 3375457)) (node (node (lf 1351139265060642852) (lf 1080987065535823968) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 15906480325) (lf 8855392024062220468288) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762366017742) (lf 8707664933691781955620) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 112163273441356))))) (node (node (node (node (node (lf 90119) (lf 123156242235488) (lf 90119) (lf 90119)) (node (lf 15906218155) (lf 7084261376612771282968) (lf 15906218155) (lf 15906218155)) (node (lf 61028197523471) (lf 7822338331533634011208) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 9002839860469435924516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7379454317793767399556) (lf 1080956277062172707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7852204069) (lf 6715389548831227346974) (lf 7852204069) (lf 7852204069)) (node (lf 134154714497220) (lf 1044957720908464176) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248887001) (lf 9003056057440805912656) (lf 17248887001) (lf 17248887001))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 8264961092519480180776) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 16375513108) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 31338833174565) (lf 954849992085504030) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 7527109351664846848054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040680) (lf 127555160834096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 837753097467224088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583345) (lf 7379472332187444281368) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 8855446078252865290324) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 1153022670817132582) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1417349) (lf 1008913530458210348) (lf 1417349) (lf 1417349)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 91268592222216) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 972878684850667656) (lf 954875284275494988) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200686117023) (lf 8855392010868080934952) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564909264) (lf 1062946276330831892) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424565)) (node (node (lf 57728186064937) (lf 927836090902626348) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 7822338321638029361206) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 7527109335172172431384) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858284177) (lf 14161313828) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 8560118009296671146032) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 1008906378532118582) (lf 13892706443) (lf 13892706443)) (node (lf 4362543129) (lf 9371810767442782191646) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 1153011673687425032) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 7822257251347178405932) (lf 175926223028280) (lf 175926223028280)) (node (lf 1597603) (lf 93469494558756) (lf 1597603) (lf 1597603)) (lf 3522881)) (node (node (lf 128105521160357) (lf 918836588229263418) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 7822320309438543102010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873101) (lf 17181573200) (lf 132507057873101) (lf 132507057873101)) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 1080971123556745246) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 9371864807339775852568) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 2097363) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023655) (lf 9002866889763781591090) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1008908577555374138) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 8855446048566051340318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 614427) (lf 91268994875406) (lf 614427) (lf 614427)) (lf 17248952545)) (node (node (lf 1026915284114751620) (lf 837753103238774808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 7600977387255553949740) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 104464745218086) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 15772000427) (lf 954875280852942924) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 9371846814931498893376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194347) (lf 6789167521225479897124) (lf 16175194347) (lf 16175194347)) (lf 94567664214060)))) (node (node (node (node (lf 1204357) (lf 131954482741360) (lf 1204357) (lf 1204357)) (node (lf 15906250925) (lf 6346436649659320827928) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929432590) (lf 9371900862525073948744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 1153025969217847332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1663115) (lf 1144021519011135528) (lf 1663115) (lf 1663115)) (node (lf 1387172460663029780) (lf 7527046288075924013086) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 974931) (lf 1004407182856798264) (lf 974931) (lf 974931)) (node (lf 1153056760913527000) (lf 1153055660864077932) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 6715326495144419672198) (lf 1144019869408149568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148511) (lf 7527109343968265453608) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 801730896981164052) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 26940786663433) (lf 774711504548495400) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912860231) (lf 8855274924974350483510) (lf 6912860231) (lf 6912860231)) (node (lf 15638257865) (lf 17181311024) (lf 15638257865) (lf 15638257865)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 878307490654584856) (lf 4630683653) (lf 4630683653)) (node (lf 16040419471) (lf 8264916047727113371672) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 1004392885984198664) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789224625) (lf 9002803834970951778346) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 7379535385880762466334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 101164197019656) (lf 1826967) (lf 1826967)) (lf 16846315707)) (node (node (lf 3959676955) (lf 1080976071694614604) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 1098976173398310932) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 101716168335525) (lf 1144008873016803372) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 8265096208204882935862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 17181376568) (lf 16846282987) (lf 16846282987)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 837759151492251678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686381) (lf 8855274908481676066840) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 14161362986) (lf 123709085556937) (lf 123709085556937)) (node (lf 958565) (lf 8707718983484380266544) (lf 958565) (lf 958565))) (node (node (lf 7600770206283894702214) (lf 1144014371850010678) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115288719513) (lf 9371846796239801221150) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 8560081958509419560968) (lf 15101272265) (lf 15101272265)) (lf 141304358985919)) (node (node (lf 1368227) (lf 1080987063388209187) (lf 1368227) (lf 1368227)) (node (lf 12953575609) (lf 7527136367765052981292) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 104464611000356) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 128104984289417) (lf 1080966174814896186) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 9371864826031473524794) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152620) (lf 17181769832) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107212987195422))) (node (node (node (lf 92919001325701) (lf 878296496611885096) (lf 92919001325701) (lf 92919001325701)) (node (lf 837769598262853778) (lf 9371900836136794882072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 950357388916310052) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 1153051258925187122) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677893637) (lf 1080966172667043898) (lf 1677893637) (lf 1677893637)) (node (lf 16845889723) (lf 6862963506918730334248) (lf 16845889723) (lf 16845889723)) (node (lf 1728715) (lf 11006148628) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 88859811120682653817520134) (lf 954846693550620696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 96768432144426) (lf 7449944167) (lf 7449944167)) (lf 3424599)) (node (node (lf 1417261) (lf 954876380364570702) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 8855355995265201438784) (lf 14027432139) (lf 14027432139)) (node (lf 17114734831) (lf 6789194542823244169252) (lf 17114734831) (lf 17114734831)) (lf 100065222352950)))) (node (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1204359) (lf 1204359)) (node (lf 11879669927) (lf 7527028270378879615000) (lf 11879669927) (lf 11879669927)) (node (lf 131405532717255) (lf 8855392030659290234956) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312604388730732592) (lf 9003074047650059616292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187979) (lf 864785697394393132) (lf 1187979) (lf 1187979)) (node (lf 93694038668630720082395158) (lf 8855211861385427648542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 1062965523287736382) (lf 974871) (lf 974871)) (lf 1153056760108089528)) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11732417495893935570974) (lf 7822284270745919422504) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12986944728738600517712) (lf 140748494503956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559)) (node (node (lf 57727112241161) (lf 954855489643642920) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 7822284278442500816950) (lf 15503843527) (lf 15503843527)) (node (lf 15638241449) (lf 114361155321906) (lf 15638241449) (lf 15638241449)) (lf 3342697))) (node (node (node (lf 1351813) (lf 954870333587488792) (lf 1351813) (lf 1351813)) (node (lf 1071961176731369638) (lf 7084369463003828371480) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843418185) (lf 1826836) (lf 62127843418185) (lf 62127843418185)) (node (lf 8892402629997261095088) (lf 1153022671085568042) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87420906365067) (lf 864791194952532022) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 8855274911780210950174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 129751499767816) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 208915397509228)) (node (node (lf 10551960982613777399822) (lf 954876383787122766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 7527091331768779194412) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 140749836845076) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 128104984289447) (lf 918834389206007862) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 134153170223166) (lf 15772246187) (lf 15772246187)) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 900827138461597726) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953460881) (lf 7600923333064909127704) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 14161428530) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615636) (lf 9003074054247129382960) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114908697059465) (lf 900827140340645946) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639129) (lf 9371864810638310735902) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1153022668803866632) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 3020234789) (lf 1144037461594194016) (lf 3020234789) (lf 3020234789)) (node (lf 12953526449) (lf 8855301941074556616748) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 129753378816036) (lf 7852564549) (lf 7852564549)) (lf 3375437)) (node (node (lf 8560118005452542083208) (lf 927847086018904128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214411) (lf 8855392020763685584954) (lf 13893214411) (lf 13893214411)) (node (lf 1080994217999302828) (lf 17181868148) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 139651063988259))) (node (node (node (lf 110511187435657) (lf 864783498371137576) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061901273685835922) (lf 6346436652957855711262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 1044951123033391140) (lf 1744981) (lf 1744981)) (node (lf 16577896633) (lf 1153049060304551992) (lf 16577896633) (lf 16577896633))) (node (node (lf 2080579607) (lf 900825489529700416) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078634) (lf 7600833269868454576168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 11945787412) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 15503532199) (lf 756691608480841758) (lf 15503532199) (lf 15503532199)) (node (lf 112713432342661) (lf 8265096202707324796972) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 127554758180906) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 59926672416805) (lf 1008922874427998292) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 8855365002464456196160) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452495) (lf 9002803831672416895012) (lf 140203773452495) (lf 140203773452495)) (lf 105564056191040)))) (node (node (node (node (lf 1335435) (lf 774702703288090648) (lf 1335435) (lf 1335435)) (node (lf 12819243175) (lf 9371702677753190219800) (lf 12819243175) (lf 12819243175)) (node (lf 8191291231262545068174) (lf 9372026965513663807564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363537) (lf 7674638259462424887334) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187973) (lf 927848737165393964) (lf 1187973) (lf 1187973)) (node (lf 101717107957927) (lf 7379517371482252951582) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 140753326932051) (lf 1777863) (lf 1777863)) (lf 1007731)) (node (node (lf 101165338640520) (lf 927853686511222860) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691372703) (lf 7822338313941447966760) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441489) (lf 1098971775351734292) (lf 141302345441489) (lf 141302345441489)) (lf 3244331)) (node (node (lf 31338833158153) (lf 819749699845537836) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 7600959378354602573878) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855486620552901755048) (lf 134152364916786) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342703))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176328683662) (lf 8855256894083166552088) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573325) (lf 116011227922452) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395719213236274) (lf 6789203556619568693296) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671497359) (lf 927848737836482614) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558569) (lf 7600923336363444011038) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 6493992579054663139336) (lf 5973385241) (lf 5973385241)) (lf 208914994790492)) (node (node (lf 122058542669974) (lf 1144027568137027662) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581121) (lf 8855256905078282829868) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062963868517138452) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 101716705222821) (lf 1080963975791640630) (lf 101716705222821) (lf 101716705222821)) (node (lf 119310502109321) (lf 7822284280641524072506) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194637) (lf 134153572876356) (lf 7584194637) (lf 7584194637)) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 954870333990141982) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030833297) (lf 9371810764144247308312) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 14966833214) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 8707691962986127622194) (lf 8523800631) (lf 8523800631))) (node (node (lf 114910844559497) (lf 927848738104918074) (lf 114910844559497) (lf 114910844559497)) (node (lf 864792845495894168) (lf 9371873817837565493278) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761883) (lf 8560226073697495678984) (lf 761883) (lf 761883)) (lf 17249067249)) (node (node (lf 774711505958748292) (lf 711652313672171544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 93469628776486) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 10994736873683535806474) (lf 1144019868133081152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 8560036937906308562980) (lf 69826438291535) (lf 69826438291535)) (lf 107212988088350))) (node (node (node (lf 7379382255801213173892) (lf 927848736896958504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3422855189) (lf 7822176178857304195102) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 140752454975524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985321) (lf 8781713133058793504830) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671562903) (lf 927847087293972544) (lf 10671562903) (lf 10671562903)) (node (lf 12886425772) (lf 9371720700947792756776) (lf 12886425772) (lf 12886425772)) (node (lf 761941) (lf 13959299092) (lf 761941) (lf 761941)) (lf 3293455)) (node (node (lf 127005875298439) (lf 864777999537930270) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 9371954890327439704108) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 97868346441776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 11611234469) (lf 1144037460319125600) (lf 11611234469) (lf 11611234469)) (node (lf 1062963875027697860) (lf 9371900858127027437632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 9002812838871671652388) (lf 1974385) (lf 1974385)) (lf 116557896908835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389719136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686309) (lf 8264852997332330070040) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 7822347338732888768584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 1153022670682914852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885804043) (lf 1080956277062393896) (lf 2885804043) (lf 2885804043)) (node (lf 7852204053) (lf 6862963501421172195358) (lf 7852204053) (lf 7852204053)) (node (lf 729159) (lf 1062965522348212272) (lf 729159) (lf 729159)) (node (lf 17248886969) (lf 1153049061915164752) (lf 17248886969) (lf 17248886969))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 8855256902879259574312) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 2097172) (lf 778271) (lf 778271)) (lf 3522841)) (node (node (lf 22542605918217) (lf 1008893187614048286) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7600896327959819272246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 129754184122416) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 837759151089598488) (lf 1409359877) (lf 1409359877)) (node (lf 16040468623) (lf 7527046284777389129752) (lf 16040468623) (lf 16040468623)) (node (lf 44535523156041) (lf 9371954912317672259668) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347121) (lf 8560226090190170095654) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1679493) (lf 1080958476085461027) (lf 1679493) (lf 1679493)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 93467615510536) (lf 1728663) (lf 1728663)) (lf 17114816755)) (node (node (lf 118759605084296) (lf 1008918477656555596) (lf 118759605084296) (lf 118759605084296)) (node (lf 12819325111) (lf 9371900844932887904296) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 1098975073886666772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506485)) (node (node (lf 57727649128457) (lf 954857688666898476) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 8855355989767643299894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 127555697705016) (lf 16846266603) (lf 16846266603)) (lf 3424627))) (node (node (node (lf 13355786375) (lf 878296495940796446) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 7600896311467144855576) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 11006631972) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056519836713138) (lf 8707691961886615994416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 1008913531129298998) (lf 10671480967) (lf 10671480967)) (node (lf 3825541145) (lf 7527172388865490616350) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 8264979109117012951084) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 96768029491236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 128104447385737) (lf 927843787484020794) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 9371846811632964010042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 129757942218856) (lf 132507057823949) (lf 132507057823949)) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 1144003926154002462) (lf 84122371432581) (lf 84122371432581)) (node (lf 3959873587) (lf 7822347312344609701912) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 2097375) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023607) (lf 1153025970157371442) (lf 2023607) (lf 2023607))) (node (node (lf 115460667523219) (lf 1008913531397734458) (lf 115460667523219) (lf 115460667523219)) (node (lf 11585104751532957843482) (lf 9371954882630858309662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007643) (lf 93468018163726) (lf 1007643) (lf 1007643)) (lf 17248952513)) (node (node (lf 1368103) (lf 864774701003046936) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 129753513033766) (lf 16443547813) (lf 16443547813)) (lf 3473749)) (node (node (lf 12550758539) (lf 1008918476381487180) (lf 12550758539) (lf 12550758539)) (node (lf 12249052440094493458500) (lf 7600977398250670227520) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735783) (lf 9002776810074652622884) (lf 140203907735783) (lf 140203907735783)) (lf 107213927612460)))) (node (node (node (node (lf 1335429) (lf 139648916652158) (lf 1335429) (lf 1335429)) (node (lf 1417381) (lf 6715371531134182948888) (lf 1417381) (lf 1417381)) (node (lf 131405666967755) (lf 9372026963314640552008) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510992432) (lf 8707745998485074772004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 878301994438541356) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 778263) (lf 1044957721445335096) (lf 778263) (lf 778263)) (lf 1153056760913526968)) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 7822257249148155150376) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 828752495148040212) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 57727649128487) (lf 837761899331797032) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 9371783759039157452854) (lf 13893181639) (lf 13893181639)) (node (lf 15638257833) (lf 101167015591986) (lf 15638257833) (lf 15638257833)) (lf 3178857))) (node (node (node (lf 1122437) (lf 900827138058944536) (lf 1122437) (lf 1122437)) (node (lf 12819161231) (lf 8855211858086892765208) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434569) (lf 1004399483054063624) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419117745) (lf 8707664936990316838954) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 43432789794827) (lf 1144021519279570988) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651925142) (lf 7527109338470707314718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 104462731952136) (lf 2023623) (lf 2023623)) (lf 16846250171)) (node (node (lf 1302559) (lf 1080976068271767619) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 6863008545114027376684) (lf 17114325179) (lf 17114325179)) (node (lf 1876163) (lf 140749434142740) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 92919941079177) (lf 837769595913191478) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 8855392018564662329398) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 127556100358206) (lf 16040943819) (lf 16040943819)) (lf 3219847))) (node (node (node (lf 1122313) (lf 878304192522305566) (lf 1122313) (lf 1122313)) (node (lf 12953460905) (lf 9371783742546483036184) (lf 12953460905) (lf 12953460905)) (node (lf 132505178579145) (lf 14966669354) (lf 132505178579145) (lf 132505178579145)) (node (lf 958549) (lf 1153025970023153712) (lf 958549) (lf 958549))) (node (node (lf 9731956873) (lf 1144021519950659638) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 7822338308443889827870) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 8707655911099364409352) (lf 1843417) (lf 1843417)) (lf 141304358887615)) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 12953575601) (lf 7600923344060025405484) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 107763145932836) (lf 7852630117) (lf 7852630117)) (lf 3375433)) (node (node (lf 6789194545579406164104) (lf 1144016569598197818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 7822347331036307374138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855504637150434525356) (lf 130857722298476) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107213658325027))) (node (node (node (lf 110511187370117) (lf 819747502097350696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089973376620322978) (lf 8855446045267516456984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 1004400584444756004) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 1153055656971763762) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704458261) (lf 1080971125435793466) (lf 5704458261) (lf 5704458261)) (node (lf 12550824107) (lf 7084324435803647606824) (lf 12550824107) (lf 12550824107)) (node (lf 2056403) (lf 11140382740) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 10847144912192639614982) (lf 1008889889079164952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 7822347323339725979692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 97867943788586) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 26941055131685) (lf 1008919575893114958) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 9371864829330008408128) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 7674638258362913259556) (lf 16175194319) (lf 16175194319)) (lf 107214598701110)))) (node (node (node (node (lf 1335431) (lf 878294296514854936) (lf 1335431) (lf 1335431)) (node (lf 12819243179) (lf 7822176175558769311768) (lf 12819243179) (lf 12819243179)) (node (lf 113813078204559) (lf 9371900864724097204300) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 1153051257985663012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758505099) (lf 878307491996762156) (lf 13758505099) (lf 13758505099)) (node (lf 93696104730989123407855654) (lf 9371720695450234617886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038938879508502) (lf 1098994320306765886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153055660596461752)) (node (node (lf 10330573028832560988168) (lf 1008916280780783688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 8265006128515753967656) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 792726996127137812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260711)) (node (node (lf 31339370061861) (lf 1008898685172187176) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 8265006136212335362102) (lf 13893165191) (lf 13893165191)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161)) (lf 3162479))) (node (node (node (lf 1613957) (lf 1008895936929988632) (lf 1613957) (lf 1613957)) (node (lf 1071953479747289230) (lf 7600878297068635340824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192781) (lf 116009482878996) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 9003074050948594499626) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9731956875) (lf 878307492667850806) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 134149546344456) (lf 1777753) (lf 1777753)) (lf 208915397509212)) (node (node (lf 10551960982613777367054) (lf 1008919579315667022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 7600878308063751618604) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 1062953972912341012) (lf 1892547) (lf 1892547)) (lf 3277119)) (node (node (lf 101716168335497) (lf 927841588460765238) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 9372026953419035902006) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 17181425726) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))) (node (node (node (lf 9740061028098481635332) (lf 918841536971112478) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817457) (lf 7822284261949826400280) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 14966734898) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 1153051258790969392) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 918841538850160698) (lf 11879456905) (lf 11879456905)) (node (lf 12953526441) (lf 7822347315643144585246) (lf 12953526441) (lf 12953526441)) (node (lf 1777817) (lf 8560145008904202862600) (lf 1777817) (lf 1777817)) (lf 9445881521099197104318)) (node (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 9371810775139363586092) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 130852890460196) (lf 15906709733) (lf 15906709733)) (lf 3391821)) (node (node (lf 8560118009301034123400) (lf 954868683783176256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772262603) (lf 9371900854828492554298) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999)) (lf 89620399390744))) (node (node (node (lf 110512261177481) (lf 878307491728326696) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825623077) (lf 6715371534432717832222) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 1044957720103157796) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001705) (lf 9003074058645175894072) (lf 17249001705) (lf 17249001705))) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 1581243) (lf 7822194198753371848744) (lf 1581243) (lf 1581243)) (node (lf 6510321741) (lf 12348489748) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 100616656707719) (lf 774706006990356510) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 8855392013067104190508) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 1351106279510458404) (lf 1080980468466057300) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 9371873836529263165504) (lf 14027432133) (lf 14027432133)) (node (lf 17114718439) (lf 1153018272636338212) (lf 17114718439) (lf 17114718439)) (lf 107215269789760)))) (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 11879637135) (lf 6715389545532692463640) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297806) (lf 8265096221399022469198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363505) (lf 8560081975002093977638) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1417361) (lf 954857689941966892) (lf 1417361) (lf 1417361)) (node (lf 135802102669491) (lf 7527091324072197799966) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023641) (lf 140753327874156) (lf 2023641) (lf 2023641)) (lf 1007723)) (node (node (lf 118757524684936) (lf 954875276826345507) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200686117047) (lf 8855355982071061905448) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564909264) (lf 140748897206292) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309867)) (node (node (lf 57728185999397) (lf 864785696119324716) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 17181327410) (lf 7449976939) (lf 7449976939)) (lf 3375473))) (node (node (node (lf 2617368583) (lf 1144003925751349272) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 9371765728147973521432) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 134155384815636) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846332147) (lf 8707664940288851722288) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124972175) (lf 954870335600754742) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558553) (lf 7822284265248361283614) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 7010501413119470108680) (lf 6510288969) (lf 6510288969)) (lf 2089087)) (node (node (lf 122058542669966) (lf 1008922871206674467) (lf 122058542669966) (lf 122058542669966)) (node (lf 35738356228145) (lf 9371765739143089799212) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 1099008059235991572) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 97318121808009) (lf 1144014370574942262) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194605) (lf 127557308317776) (lf 7584194605) (lf 7584194605)) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 1008895937332641822) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751733905) (lf 9371846792941266337816) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906966728) (lf 15570985064) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7986798647) (lf 9002839868166017318962) (lf 7986798647) (lf 7986798647))) (node (node (lf 936845489248256136) (lf 954865386523361338) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1531963) (lf 8265096195010743402526) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 1153035862943596552) (lf 680011) (lf 680011)) (lf 17249067233)) (node (node (lf 1026915284316102818) (lf 756688309945958424) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 96768163708966) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 10994736881380117200906) (lf 954873081829687368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 7527172407557188288576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584177088541573222) (lf 8707610890496253411364) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 107213659177000))) (node (node (node (lf 7379454313395251101828) (lf 954870334661230632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852154917) (lf 8264898036627138740254) (lf 7852154917) (lf 7852154917)) (node (lf 1098997070630109380) (lf 1004399485067329574) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248985273) (lf 9003074061943710777406) (lf 17248985273) (lf 17248985273))) (node (node (lf 10268893319) (lf 927848738507571264) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 6863008542915004121128) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 15570108436) (lf 761933) (lf 761933)) (lf 3326223)) (node (node (lf 8486322021408760414342) (lf 900806796556959774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311429) (lf 9372026947921477763116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 101166881374256) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 130303739125925) (lf 1144046256412147824) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1153019372147982372) (lf 62129856946281) (lf 62129856946281)) (lf 116559172468820))))) (node (node (node (node (node (lf 1106053) (lf 131951059927075) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 8855148807692109463576) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 8265096218100487585864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 8560145024297365651492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171595) (lf 1080971124227833896) (lf 1171595) (lf 1171595)) (node (lf 7852040213) (lf 7084324430306089467934) (lf 7852040213) (lf 7852040213)) (node (lf 974937) (lf 950363986925699122) (lf 974937) (lf 974937)) (node (lf 17248755897) (lf 9003074071839315427408) (lf 17248755897) (lf 17248755897))) (node (node (lf 12282224791) (lf 1080969474624847936) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 9371765736944066543656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 765702099425329172) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 57727112241189) (lf 1080950781652107294) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 130853695766576) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 878304192119652376) (lf 2483101701) (lf 2483101701)) (node (lf 11476983951) (lf 7600833261072361553944) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412365) (lf 9372026969911710318676) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419314385) (lf 6567833617236861780010) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1679533) (lf 1080958476085649452) (lf 1679533) (lf 1679533)) (node (lf 105015642841255) (lf 9371765731446508404766) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 96766150443016) (lf 1827015) (lf 1827015)) (lf 17114816747)) (node (node (lf 2080595987) (lf 1008918479804039244) (lf 2080595987) (lf 2080595987)) (node (lf 105015911309471) (lf 8855446054063609479208) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 828760191729549332) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 57728185999369) (lf 1008900884195442732) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 9371864823832450269238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 819744752982736926) (lf 11208417415) (lf 11208417415)) (node (lf 11879686313) (lf 7822257240352062128152) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 14966620196) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 1153022671488221232) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 35737953443865) (lf 7822320294045380313118) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 8560036922513145774088) (lf 1777877) (lf 1777877)) (lf 14093884494345342271550)) (node (node (lf 352291) (lf 1144030864524427348) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 9371783753541599313964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 97867541135396) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 101716705222793) (lf 954865385248292922) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 7822338323837052616762) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 130857453863016) (lf 132507057627309) (lf 132507057627309)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 1144021518340046878) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816619585683) (lf 8265096191712208519192) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855446076609772716176) (lf 1004393987374891044) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114783987) (lf 8707800049377184710706) (lf 17114783987) (lf 17114783987))) (node (node (lf 46730922074131) (lf 1080966172666970147) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819325107) (lf 9372026940224896368670) (lf 12819325107) (lf 12819325107)) (node (lf 104576584825608356753915930) (lf 97866064740366) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248821441)) (node (node (lf 10846928731713944436742) (lf 918817896531591192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 134151559610406) (lf 15369543845) (lf 15369543845)) (lf 3490133)) (node (node (lf 15772115115) (lf 1080976070419546188) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285802504266) (lf 7822338327135587500096) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175194343) (lf 1153014974101405732) (lf 16175194343) (lf 16175194343)) (lf 100065222246435)))) (node (node (node (node (lf 1597573) (lf 139651064135806) (lf 1597573) (lf 1597573)) (node (lf 15906218149) (lf 6862945483724127797272) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 7822347340931912024140) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 8560226089090658467876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 837764099630121004) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1062950674377629752) (lf 974919) (lf 974919)) (lf 1153056760913395896)) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705567) (lf 8264979106917989695528) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 1062939679260966932) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 31338833174537) (lf 864783497096069160) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 7379562420672666271798) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 104465550524466) (lf 16175145189) (lf 16175145189)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 918841536568459288) (lf 11074084997) (lf 11074084997)) (node (lf 16040583311) (lf 9371720692151699734552) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 1004403881100640264) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107210014928) (lf 8707691958588081111082) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 43432789794823) (lf 837769597188259894) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076626847213796245654) (lf 7822257243650597011486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 114358336749576) (lf 1630359) (lf 1630359)) (lf 1144052310303654074)) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 7084369473998944649260) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 1062950674377408532) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 101716705222823) (lf 864791193677463606) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147973) (lf 9371900852629469298742) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 129755123646526) (lf 16040943787) (lf 16040943787)) (lf 3375485))) (node (node (node (lf 22541666164743) (lf 864780749256523806) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653521) (lf 7379562404179991855128) (lf 11879653521) (lf 11879653521)) (node (lf 114912724066449) (lf 14161412144) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 8560226095687728234544) (lf 16443662549) (lf 16443662549))) (node (node (lf 11879456911) (lf 864793393975787578) (lf 11879456911) (lf 11879456911)) (node (lf 101717107875993) (lf 8265060166213724373022) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 1153018270757289992) (lf 15101272217) (lf 15101272217)) (lf 140204578889919)) (node (node (lf 1466531) (lf 1080987063388209219) (lf 1466531) (lf 1466531)) (node (lf 17248559295) (lf 7822284272944942678060) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 114360215797796) (lf 7315693637) (lf 7315693637)) (lf 3408201)) (node (node (lf 8560118009301034123428) (lf 900825488254632000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9371873833230728282170) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 134156257230956) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 107214597963811))) (node (node (node (lf 110512261111941) (lf 837761900606865448) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089971177395601554) (lf 9371954879332323426328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 950360687451242532) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 8707718987882426777656) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425477) (lf 1144016570873266234) (lf 5704425477) (lf 5704425477)) (node (lf 16845856947) (lf 7379472340983537303592) (lf 16845856947) (lf 16845856947)) (node (lf 2056395) (lf 11408850964) (lf 2056395) (lf 2056395)) (lf 3195139)) (node (node (lf 12282306727) (lf 1080947483117223960) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115943859833552900) (lf 8265069181109560524844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 101166478721066) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 59926672416811) (lf 1080977169931173966) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980293) (lf 7822347334334842257472) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485263) (lf 8560081973902582349860) (lf 140203773485263) (lf 140203773485263)) (lf 102265521307706)))) (node (node (node (node (lf 1597575) (lf 774702701744513048) (lf 1597575) (lf 1597575)) (node (lf 11879669903) (lf 8264898033328603856920) (lf 11879669903) (lf 11879669903)) (node (lf 131405532717199) (lf 8855446073854818779212) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363565) (lf 1153055656032239652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1417355) (lf 900827139401121836) (lf 1417355) (lf 1417355)) (node (lf 93696104730989123407855638) (lf 6863008537417445982238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 140751649882174) (lf 1777875) (lf 1777875)) (lf 2056315)) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117051) (lf 8855301938875533361192) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348688) (lf 828755793682972692) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326247)) (node (node (lf 26940786647049) (lf 1080956279210246184) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 8855301946572114755638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145129) (lf 129754318340146) (lf 16175145129) (lf 16175145129)) (lf 3211631))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731369614) (lf 7822239225953552613400) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 122606552645652) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818463007429755056) (lf 1153051258388316202) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87420906365063) (lf 900827140072210486) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543159) (lf 7379562407478526738462) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 17180983304) (lf 6510288981) (lf 6510288981)) (lf 208915397443676)) (node (node (lf 86441664369572064459407374) (lf 1080977173353726030) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 140750239547412) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 128105521160359) (lf 954863186225037366) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 7527136375461634375738) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 9740205152082650513412) (lf 927848736225869854) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174686353) (lf 8265006119719660945432) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 14966784056) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800691) (lf 1153055656837546032) (lf 8523800691) (lf 8523800691))) (node (node (lf 14026940553) (lf 927843783054671907) (lf 14026940553) (lf 14026940553)) (node (lf 12953526425) (lf 8265069173412979130398) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 1153025967338799112) (lf 761931) (lf 761931)) (lf 9445881518900173848766)) (node (node (lf 95119098552453) (lf 1144046257687216240) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559281) (lf 7527172396562072010796) (lf 17248559281) (lf 17248559281)) (node (lf 16443580645) (lf 134151425392676) (lf 16443580645) (lf 16443580645)) (lf 3457357)) (node (node (lf 8560118009301034107016) (lf 1008911879311720512) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197963) (lf 8855446063959214129210) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574799) (lf 6789149506826970382372) (lf 69826572574799) (lf 69826572574799)) (lf 107212585435160))) (node (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825623061) (lf 6862945487022662680606) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 1098994318561935396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001657) (lf 1153051259327840312) (lf 17249001657) (lf 17249001657))) (node (node (lf 3691241495) (lf 918839888039215168) (lf 3691241495) (lf 3691241495)) (node (lf 1532077) (lf 8264916056523206393896) (lf 1532077) (lf 1532077)) (node (lf 794717) (lf 12751192084) (lf 794717) (lf 794717)) (lf 3227913)) (node (node (lf 12282290311) (lf 819742003264143390) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 9371900847131911159852) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 134151828045866) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 11068532859376786292772) (lf 1144030863249358932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15906513101) (lf 8265096213702441074752) (lf 15906513101) (lf 15906513101)) (node (lf 17114718415) (lf 6789203550022498926628) (lf 17114718415) (lf 17114718415)) (lf 109964250185800)))) (node (node (node (node (lf 1335443) (lf 819744752580083736) (lf 1335443) (lf 1335443)) (node (lf 16040468647) (lf 6862963498122637312024) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125265038) (lf 8855392031758801862734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 1153018272770555942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1679505) (lf 954870334929666092) (lf 1679505) (lf 1679505)) (node (lf 105015777091735) (lf 7600878300367170224158) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 9126969352) (lf 1777815) (lf 1777815)) (lf 1007675)) (node (node (lf 118759605084310) (lf 954875282128011340) (lf 118759605084310) (lf 118759605084310)) (node (lf 12953575583) (lf 7822347321140702724136) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062288) (lf 801737494051029012) (lf 123709958062288) (lf 123709958062288)) (lf 3391789)) (node (node (lf 57727112224777) (lf 900814493138354220) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 104465953177656) (lf 7315742763) (lf 7315742763)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1144021517937393688) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 7084387477402337886232) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858316945) (lf 17181696020) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 9002812845468741419056) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 1008906378532012067) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 8265006123018195828766) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 8560027915313891016712) (lf 6510288921) (lf 6510288921)) (lf 69826975227967)) (node (node (lf 999903581552427150) (lf 1008922875703066708) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047669808) (lf 7084387488397454164012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 140753863868436) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 128104984289445) (lf 864793392700719162) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 8855301948771138011194) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722466349) (lf 129756331606096) (lf 62129722466349) (lf 62129722466349)) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 1008913529518686238) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607889) (lf 7822338305145354944536) (lf 132504104607889) (lf 132504104607889)) (node (lf 8265082710607389065360) (lf 15839420524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023667) (lf 1153022671622438962) (lf 2023667) (lf 2023667))) (node (node (lf 1204243) (lf 1008908577555300387) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 8855392005370522796062) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 9529622542) (lf 679963) (lf 679963)) (lf 17249067201)) (node (node (lf 8412490009117514285188) (lf 774702708455473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 8855337969871575646252) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 97867675353126) (lf 15906676933) (lf 15906676933)) (lf 3490127)) (node (node (lf 12550774955) (lf 1144024266179592264) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 7822320312737077985344) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995278) (lf 1153012775078117412) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 94567664025635))) (node (node (node (lf 7379454317793297612932) (lf 1008898686447255592) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852154901) (lf 8855193846986918133790) (lf 7852154901) (lf 7852154901)) (node (lf 118761551708356) (lf 1044957720237375526) (lf 118761551708356) (lf 118761551708356)) (node (lf 16443580601) (lf 1153052359242137662) (lf 16443580601) (lf 16443580601))) (node (node (lf 12282175639) (lf 954868685058244672) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 7084369471799921393704) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 15838576660) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 1384489) (lf 918821195066474526) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7084387493895012302902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 104465416306736) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 1417387) (lf 6198817661073102192664) (lf 1417387) (lf 1417387)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 8560118002699601379364) (lf 62129856946257) (lf 62129856946257)) (lf 116557896908867))))))
set_option maxRecDepth 524288 in
private def p27251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bd47aa82fb1e6e29cc32784c70c8e21a443586651eae2bec35483291eba1b627abcaed1ebe2bdc28f85211ec21ef43df87af1e1213f47ab8af09ec32bb418485050af22bcc223898a9ebf0c242828f5989ee3c2479c87b1090e1ecc3bd85149eab3cdc53985051e162bd4263864710d221ac17a8f4915d62bdc34f812b09ee3d445748f5515f60c3c35a87b10f5e1ecc3df87090ef61f043b786c50d8617542498487091604dc28884e701560ffc21183cf083a2bca7aac2cd0cca193c26386df063a1a4c36b85711e493d46095869f0a0a03dc132830b05c61cbc3d9870902613cde7858af50c9e131c32388691eaa12c407d8101020e282c1378ae905723d647a88aed05ea3d245758af704ca3cdc7af8afb061a39941aa8e589ebf193c434886b0dbe1b5c7aec5f51e493d4619d8f5105f604f47ad8afb0d521b6411582f29eb7196c1838f389eb313f427b8af115ee147c7abc45313153d567858af5098e191c09d8f3715ee3d247a9c32b05f53cde17e84ff09ee3d4457682f506360c8c5758ae915f61a7c32d8f369ea30bf419d82fb065e0c9c57d8ae90cb63ce2785c4fb1e153ca65748a731e2b041c09d4f0b88d2191c7a887b30ec21ec478a847b01da282c26a8f0b1e522bdc795c5070a413ca67a887b30f6211a43b086471e523c5423d80ed14163c2c7848f2b05f6319457d832f1e0d3c2e26a8f290c8e19f408f8f0901f62bec7958f0a9e2b12d425b8af70a0e148436e8f149ea33ca457684690c8e1dec7488af70a0e1334290851f0cfa1b7457d8f090f721e0c3b38f5108f6121c25d8f3914160bf41848f0714e53d460768a0b0236035c4c54f4f9d561ad27a6c7b30f613cee25d846909e63cea7a3c505060204ac0984f299e520bd4575869f09f611a43238f4d096a13547a34f2985ea2bac34f84fb08d2191c286850714e62bdc79484b71e8f3d1c5054f4d89f60bd457584690c8e3d2457b84b71e9629cc7948a0b1e7703b479d4f4b9e922bdc7a58f3f14153d2e25b869f09f611a47a3c0ed1e8d0a2e132828a9e931b9c2904f4788f63d163b387830f721ad23a7c7b30e9d3d0e35a8eab1d213d0626a8f3f85ae3cba3b1c7a90ec53cf623484b71e7711ec7578e909e73140c34c8f379e121b0c79ac7b10f661f02380c47b02261d843d987009e6704c424986c29e630cb436943178d52198428586df062e1b4a797c0fb023d3aae75587b09e5b198428585890a8a1a9c2f086d09e530b5c26a864705ea2bac7948afb0cc23cb2794c69f09ee141418786b50f621ecc3e086c30cb63ca2796c2f515d61a7c09584730a0a142c36f86930aae194c35286d305fa0c74574826505c61cbc3d987091d1d3cae53984d515da3c747918f2995d23c9e07f811e9e4b11ac3288eb10a893c8e27b86471e3f0c1478f8f21856e0d0a78fc5050e721cec3df87b30e0e1ec474984e50d693c7628284d5056a0b4c574830506861ce439d87410f7e1ecc3c187070f621e047498e9109b6139457a8f1b88d6120432386b49e331e0c3854f1784ca363278acf0915f53c4e1a18f118e0e3c3e3df87389e1b03fc33682ac9e171b7457b4f098d321ad2783c0fb02753b162838ec49e0b131c3474f03898a11fa752c37108fd15e637186dd15f22bec2eb86990d890f5e1eb8ea48aef15e42bb84b29e031aa433686d28093052c2bc80489dff053404481ff03d1080e2d48089040607a277ec55d0ba13bee29c85ca9df30d5c17d4ef789aa19843484ef58cca13442cc86909de7053c31f826e8e971ddc3a54ef18e221c3a777c3f109e13bb61f784f09dd70e440114ee986ba11d41b64695898a12ca024c04902f91a36346849d0d291c1630b85ca8ddf156c0b146eb8dd600122a9c6ef00090dbe1ae855308ea0dba1f6c3ed09e11bd608a86f50e0905860a4855b02c13b9e0a48160870b0d7c1c2415b829200cc106815a9dcb15940aec14902b93b1e0a48ec68e231eac3884edb829207ac76d4ee3829200dc2b381608ddb1bb43884ee18b923b7e2d285a709e105ee2a2802302f61514011866f1dbb042415846ed8dda1e342c14edb8066056a76cc5651daf052476b41638292058a76bc03302c53b561af80370ace0e02769c1490ab6057238cc7ab0e313b4626284809d9f18fc1384ecd8292056a765c149006e159c0af4ec98b6602440f44ec784d609b4005852b02c53b16261851e8ba708442e7c5cf0a52174a761c147007a05a2760c7bf0e0d3afe01d856d02d13af628384cb08ae147a75dc0b702713ae6283846b098612ca65fc18d030232fa75bc507099a3ad637185208773141c21d83d308350ebe1dc83af09651ab675885f8879b1ab43558544878f0f3424d83c69d6705242b381629d6316b42d584f09d5f1dec756c7b30ec13aae3d9877a87cb0f441f2475f9a9a06ec6c046cf8a1612cc36784f0891b139427184930922123436186f38bae1f1c20286f30ebd3aa6249848d0d853a9e284838d07a610e420d4ea5871a141c220841a9d471aa436a4ea18a0e112c28e4e9f8d52190c1384e9d8e0e1efc37f4e9b85a613540914e998d863a5e38587830f8d04962d984f08237049424f811a8b4315ac2d085de8b9b027c04e85cc9d2b0adc17f8265052d3a4e1828e8e9d2313fc25b84f30a293a3e07b81309d1b12fc2884155811613c20a1c14302a9) (q (ReplayFast.packedGroup 6 0x3d8c3608a730bae1434579c13d01922bca7d9cf0b1ba6318c3268af5098e12027d8c2970e571ea43954faf8efa3eb63d487029f53198c32f85449d3b0cf457d85031e163a747b187bd0f8e1efc3c187790e163e5c26d8e8e9f3713347ca4f998f7e3cca7c5c6a31b7a3c7674b8f629e273c4c098486b8f661ec435b46f395da0cf457d86f314e60c2443586871e3a2bdc2bcc5070af2147a78ec33d15f60c2415a85031e3a282c07984bf06863dee39c87410f7e1e0c38387810262136c28a4e9d867a2bec2818f0b09ca13647478f7b1f2d21ae57686f314e60cf457d83091b6a21ac7858dd30532367413f8d0490d70b6c576833d15f60ad41698ae90d323d2a379caed067a2bec2868f8b1d3a21ac57b851f0de604ec0838ae9060e15e2379c2fd0af3262c21186e315f20cf457d8503088e3af42298af315de2bc42bc838907a21bca7c5c50d056a0cf457d8503093e12d426384cd02762bd457b82fd09e63dd428a4f4b860e3d2a787cf0f0f7921ae2868aed1f16282c435813b020e0b6a435c4bf056a0cf457d8f0b05fa0cac57586a306861ce439e87bf0f521ef43818ea910d6044a7c5caed0a1a0ad407d82d302762ba417e8343067a2bec78587390e821efc3c187bd0f023d9c26c8f969e0f14347834e9d95da0ad419e8afb1d3a0bf41958aeb0d463d741988ae89ebb0cf457d8f4b9eba3d9a74ec50d1d3a04ea783c32b02753a766da8107060e2ba2434c50d08fb0cac783433d9e16198419e8aed0dbe0c5c575847d15e221a4347849b093e135426384cd09a2282c57a8af715de13cc7a584ff1f563a74539812b01e604c47bd8e8c9e97142c211843708562be457983d30bd2106274ecfab14e6142c17e830b0dae0d647c58ae890d30cf4576831715d61b7c330850b1e160ad416b82cd14162ba4434868b093e131c2668af515ee03b474e8fa914e53a7607a8e9c90d33c2c19e8aed05ae282c344886b059a2ba407a82b5062e2bac7a4886915ee29cc74ec30b1d3921ae0768f9a90d30cf4576831715d61b7c330850b1e1621a443583231f322bd43268f4a9f57142c7d4c32302753e9e21a843115f216545774f7b9ef61c1a74ec4bf09fe04ac74e813088fb0cf45768f4915ee13d436f86610a163c2c434886b064211f436986d715de17d42688fa30b221a2a7d1c6a70d4a1512276c46f0d4a191223ec33d15da1b7c330850b1e160c8436986d709da17542f585f715f22bcc2dd84330a020f441c484050eb61efc3a983e306ca0d9c57a84c708f93e763858f7106893e6e7ca8af49f23142c354832f0db13cee3268f3a8c230f441f3433d9f221b7457b86db0cc20cf43084f2986e211f2308cf290c213e5e27f8e910a2a2bd425a8f9588d61202794cf9705fa2be434f833315d231743df87071f3636f607b8f4698bb13dc27f87390ef21ebc1a285170c121ada308caf90a161b6434b86a90d4e2bac6de84f709fe36c430883450e761d043d987830f621e0435b85ff0a2d184630086031b5e36b41cdc5550b950cf67c886dd15ee13fc27b86db15f2262c36685f715e610bc28b87810f061e8c3bd87b30f621de43df875b0be231742ea86611e1618441cd833d1e521a446d684d10c0e2bbc35b838909c21012794caf90afa3ca4305439b95f20e6c794c5bb013e2bc2308cf910dba2bdc27f84f70a2e1e043c187a30e821b6c57c86611e160d24308857d0d2213541618a0a8737368c57c8da70d6e182c2e785cb0abe13842278da1080a0e6c5774dbd86020bfc7944c5d9f221b7457b84ff09ee142c3668f95141612fc28a87810f061d043bd87b30f621de43df875b0d0e1a1415a86c90baa1b6c57c898b1e160d242f885f715e610bc7d18f9d0b76181c5788c5d1b7a113c2788aef079e0e242024f9d98be373c3268f9c9f4716dc2e5855f0d76193457a8fa188d611f27cacf071e3a29ca7c8c6610a163c2c7ca868f056a3e8436986d11f463e4457b8af909ee13fc17e85f715e610bc1a18f730a2d3e963c187809f233e547c84fa38cc2142c7c18fa18d523e7e19d82fa9f3b120457a4f9988d6142c36986d70d4e1a942b8847d0ab2151274ece9d02253e5626a8a0b0cc2127c2638af5099a2bdc74887790f7e1c1c7ca8f991f370cdc5394f9981e63d1c7cbc32d15d53e5628586d30d522bac09d8a731f2703cc7a34f918a161482041c50b066e17ac36b40818102001c0414f8f8d520bea796c58f1e593e3624485149f17087c1584f898c9e19447c3c5f10bea15127c2c0ed08f53e0e2f586d09f031a7c35a4f7f89aa047a7bec2b9052d3de62818f789ef71efc3bc4f338a063cca18dc50d06363c527bcc5150ef21efc799c7070f7a3cca793c4d51e4d3d662818f589d77041475d4701897611a43804f779d223dd61a18f738f023dc63c187409edf13442ca86929e93141c2668f489edb1a647488f631ed71de47b4c7bf0f793d9e281865b060e1b0a7b2c7791d213d8e281865b06221b0a7abc1e70a893d561938f149e6f136c35a4f0b8c8e3c2c28684ab0a0e142c2548a7315ee2bec27b86991ebe1ad457687af0f7e1cb417a8aeb02560c3c7a882e315d2098c166831905593c8e25f85149e173c2c57a84c71e6e29cc2828f5515da3d5c57482b7060a3c8c57b85210dba2bec34c865b1ec31b0c7aec7bd0f7e1ce41a14f579e16) (ReplayFast.packedGroup 6 0x13fc27b85150ef61ecc3bc87bf0d3213441558a870af22cbc33290031f090aae23484bf09fe14543bd87b30ec21de43df84d101e60aac8088b2f009a19941e3869106ca191c23b413f89a22d4419e8481027e2d3c162846b16a63a945a585cf0b7639da09fc4bf067a3a443be87a90e060b14076813f0f7b3fe4089478181e6403a240cb5316a20cf43c08b4f058a1ba43de84bf09fe13dc28a877b0efa1ecc3d487550e0613dc23584d1097e045402684811e063a9433d90168f030cf43c08a8716a22d4c7ec86e9167e2cbc15f8da3089e2d2c80dc5cf203316ec6d342ab8cb60c44155478196a62d4437880f3067a1e0416290108f033a443be87a90e062d4c25f9019067a3a443c087830f4604fc0d381a10c2616ec8045019867a03cc59782bf201f03b408947bd81e603d45438b3f165d15e63de850d0cb61b0c17e8578894f2d4480784f7056a288425f84ff067a14543be87a90ea21c0c16d8665027e2d3c23584a71692014c08a849108fe0d941d38431133a402604f8b4a894f2d4451084bf09ee13fc28a877d0f521c0c3bd87b30eaa403c80c899d08d60ad425f84811d4a3c0c33e8b4b06ca129c02683b1022a03c407990090965129e32784590b2a224c44a844307962d34253838f07a2109c79283e30b6e18ba80ccb51133a2d4c23584bf09ee13fc28a877b0f661d542408ea51e06406433e8b4b0b9e0edc744c4350b763a2280cc46b09ee12047528f030cfe405e5a58365088610d480b44e3825e138c203501588862d341e583c9089e0d9480a8b4a88870e3422183ca8de310bc37880bf16993f662178fd90de1405e5a690158b760f441f1501381ea3a3625f84ff022a3ebc7465011897e1bd4748500f898e2d3c51082b5027e0b6a37ac6f50f0904fe25f84ff1d2203b43bc877d0f7e1ea43de87030226124c0798a87133a2cfc780813f16a9403605d8f15865604f6286813c967f142c19a8f14827f04fc59f500b805a01e27c2c7611f0904fe3518fdd0d862cbc083813ea013143454350078126008a575c11515d61c0a802c509071a12ca801c6470d21400608f811b09620134348857d075502de2858661016d3ffe39787089ffb0e241e885d707523f5c2024ffb8a0e112c28f4ff981ea2cba7fbc6dd16a93fd63dc87598f061d627f9c7670f711476283851c8e9f1d3c3aa4ff18cc21b6c798c50b016f1aa479840b3816602dc0114fef89fe14527f6c45900e6047425783ca9fd7141407981309fd310ac7e94fe79f5a04527f2cf0f068d3f8e39c83449ee31ea43a8470b8e163dc419f4fe1890e3c727efc0fb00e604727c1c50b1f053f763518503061a196c3614f799ef212242438e989fb7199416986929fb302f45a64fd78eb61d3223cc46908f104fe28682fd017604fa7eacfc506913f4e1c483a89fa30aec12283469f9f198434746f1886a10dc2178b4b16923a9c5a64005800a1ddc3784f238a0a3c8a7e6c0f302253f2e12b845901b93a3e28283111d1d3a762858e9c9f9312bc08e47678f061d9a3adc7bf0eb53f1e12289a888fb141c23e44ed8d1613b47964fc582263eb439e4f2988d63ca27e0c46b1d493ece3c2874306911e7e3d0879e9f4f127c7cbc4b10d1d3c4e2828f129ed70c040798f6186863c447a34f559e9a1cea799c30f1d33140c74c4f1d8a063d824c5c50d020e0502383c4ff09ee1a644c542ab8e0e1ef409884e50d850aa615484b105553a6674c81309e1703fc264811e9e0314347aa4ed18172037274ec3291e012bee787834495f3019402d802295ef143409c80d302392bd62358ed095e7134c08f4729852e0b8c394872f8f661cba578c46906ce11da393c7bf0e4d2bbe2f886668ed31efc3b484948ccf199c335854495db13947b14aeb8f521df428a47438e8a1d0a574c7c50ebb1e843ae4a738a0a0c4478e498b8d863dac28a4579817604f21a8c50d065e04ea19ec35115ee3d24576833d15f6262c53983090af1262e4c58ae906a22bdc505c5071eb9262e19e8afb06a22bdc7a48aed060e15e67d984cd0af10d461a8833d15f63c2c27b8f970ef21efc34c898b14e6282c17a8aea82230a140884a0b861e04ac799498b9e163ecc1a884f71f2e1de43df87bd067a2bec34c86e515f22bcc18d8ae88a2312f421b85108de70b0c1a1435195da0cf457d86f314e60c2474e8ae91f82282c0798351098e2bd474887790f7e1c1c7a38aeb064a3c2c3268db286a31bcc5398fc1141603cc25f8fb315da0cf457d83091d3a2ba4332850f06a2140c78586910dd21a6427b86270b2a18a47cb8aef0ef21df43df87a90e0e1ef43a881350d8602ac247898b0afa037404f804d15e23e9c1d44fc382aa008a7e0c6f314e62bb419e8afb06123a7457483511e4d3efe279864d1e791bce28686f31ebb041c198813a8de72bb41a8833d15f62ba41838fbf14160af47ae8d9f0d461bca7dfc3511f7b13547974fbb8a0e1334290441f8892107a7dcc6650d1d3ede34c8f628a3b114428e4af38a1a140c32d86c30d820bf42eb8af29b6f0d9c6db43158a1a0c5278ec6991e3a3a3a18ac31502753e3639c87410f7e1e0c38387811f1a04c2791cf2301e61e14098870d8e8a1c327dac4530a3d1bce1958aea86a30cf457d85031e161bcc1668ae90cb63d2457b8fb30dca0d4457c869909ee3e5c3bc87bf0f7a))) (q (q (ReplayFast.packedGroup 6 0x403e16e82faa01300c403d4375898a19441ba8fa0a007193423d500182563ed27fec3371ff71aa43694ff986623b727fbc4e50d853a3e0aa80a895db3b047b48aed1d1d148e26185229fdb00b4054801100f5105e758841707b13e3604c802280cf019c4ce4f3d81ea0ae408a4f338712101a3b9c5830ee61e3a796c03106fd3c962ae86908f5b15742e5413f87aa13c2033c06708461eb4711813e8f5b04fc0338f2516962d4c2198ebd1691042608487ac9e4b04fc757c4cd1d45388e26686e30a4536de05f841c94433abc23b413f96a213dc09f80671c462d4c2cb8a211b6e2d32711c437085e2d245a6807580ea13442cc84429b6f36dc5a48431201136de03a84d10885288651084bf00ce108c09f842b084e2d245a580751e4a3cb41b28b4f1b6e11e4756877b1fdd36de09f807500ce108c7968f3c8ecb0d9c23c83e30eaf1d5c3b240d19c460344049809b1e651d3e1d2874f07c5019e6db806708b62d4c2298b4b0b9e16ec67f80671b6e116c2298a211f1a3fb408780d71fed3e362668a2101da2d3c7c68f2a9e6704e477cc10100450eb634c86c280cf2d4403383ac8f7b127c09c43ad9b6e035c1d687bd144212fc09f84f30a261dec756847b08f2191c1b28ef916920d9c8044ef989a2166479983c88f7b1ef41d6c3ad169d019e5a8813f1df22d3c26383ad00ce01d47ef4ff796962d4c2e785bb19650eb6263847f1b6e027c06c83ac9fdb2d2c80d8b529b6f36dc67d4dc38afa1a426dbc13f1442370c0878caf00ea019c6db8b4f098e3f7e23f8f95013e3f6e2b183809b6f33ec2398dc3027e28840878caf00ce01d45a4809f1b6d3f6605583890815370e7e38dc29b6f2d2c1bf8db69f8f133428f4fb58d460c2c74c4dc39b862d427c6c67d1f291ef651084bf09e603b42898faf0f79370e510813f1b460b4459780f5097e13dc289877d1f5a044c0768b4f098e3e5433e8dc2800b00143ba4f858ab20e027bdc5d51ebb05bc11c4edd82de0ac20bac1751db93d0e1e884049e7b3be45a74f33895a1a423dec13f14420ad416887bc8e0702ec3814f2d86e23c92794c16f05513c9e2eb84049e4b16641e343ad94422d2c27a8ec90ef61d543bc875b098e04fc1b283ad16923b547928b530b2e11240eb8b4d07120f4420283e31f2a17542db867d0c613c9627a8ec90ef63d343aa85bb1e070f8c27086b6875b131c09f84590b320eb480a8b529df303b45104ebf871a0f0a15fc2bf20253ace018847e997f04243dfc04509651ece2dd8dbe8f5b040c01147ab885216ec1f184050eb61d4a3d4c4d520011e9e3278f2489c7140427147a589ee3d0a27fc4ff1ef51e8627f8f8c8f37134c7f647998db63cb23cac4f31e791e4e0198eb28f1708fc7e3441f8a12107a3c4c20b1df11e0e0c58cbe8e8b064c75f41338a0a04ca0b3c14502cd146627f851882d305140b4416d828a05b20edc14703b507760a381dc86d70d741b5436d86ba0db2203c501080d11ee234847a88ef11a423b451789fe145a361c5030d8504de2828136825f141409741358a0a04d2362c5030d891b0628186c08817140420544058a021012204c50108111cce3a287328ee31e0c3b8476d8f061db237bc7a70ded1dce3d687728aa71eb42a947498f5a1d223abc7a10ead1c863d087208c771ea431d44958f521252391c7a90e451dae3d9876a8eab1ecc3aa471f8f661c7a3b7c7bf0edd1cb63df872c8e6f1cdc3cd47778e6e1e4a37dc7770df51be63bb86f88e6b1e6439a45258f561492375c7ab0dd51e1e3d587948c771e9431d45258f0e14923bac78b0a491dce3c4852489cf1dcc27347718eea139a3b7c76f09cd1dae3b884e6892b1dac24a476d8eda125277ac6a302563cca0b5c14502d5144627f85109d9f03dc098c50502613b2625f851389fe144a75dc01904e13ad62628f289d4b03ec09d46c78a061b1a749c5051d253a8e2838fb49d4313547ed4e9f89a63f7a74dc2d31e4d0dbe015836e9ce70b4477a4e238a1a3aea575c14f1d9d262e2858ea28f63053c74f438386be0e0a322c46f0c89039623880e482bf05240af417d829605f228fc5070a3d120e235848288ff11ac23f43d986c60f621bfc35f06fd0e061af83808837142420d45238a0e148a1cbc361072d07a60a681e8883b142420e44198a121062210c50908411b6628586d88da3142c36846d58a161b52138c14f04e109ce0a7827284df053c137426b829e09aa136c14f04d91d8607f8e9a8273143409c46d38a161b4a36bc50b0dad1d462658ffa8e070c9c4c54203829a080a378c14d1d9115e62658ea08a43026c04984a7804603e408e44818de22d4a09fc13f0a0e133475a8a21067a2d4c4ce84cd0a0e14847fb85030a0e147c2118fb51d7a111c5a58b49169a1304029857f1ff904fe2538a21027e2672155c107066205062868140827f2d4419e813f1692014c1558b53058a36ac25f84ff0db62d5427b848115d514562868f5c890312fc078849301e61c1c54382fd0277143409d42ab80a612fc27f84370afe14643be87a90ea21c0c1d48491058a045209fc33d1126134409f859508b20aac34984ad0cca198c1e583c3165e017c76582bf02fa381473981871c450aae22c859509a22d4425f84ff0db62d5427b86990a2a1dec3d987b105563c6c5a742ab96a20cf41628469097e) (ReplayFast.packedGroup 6 0x335626a8692997b32f4641819d18d132f60ca81a318e90a9e153819d03363352153ce07034e32f214ac2e7054e09b2149c29509260a4a85ec4d109aa01fa013c1ed004e050a85dc31f212142e62678ea2a16f0e242158406a16b0a0413b8de8a16742cc14082771bf142ce700827b1cb542c62d185c8a15f34146ac82811b550fa625c83e8a15b15542ae868aa15712f42158512a04312f428c4e5d885e175c71386c1090e123c289902d0809389e3e287c70eba3e9420284850a2510ce2eb84330cb640826e3c4c908fe3e542b1809b013e024c1c08073202a04726c3cf751fdd33162c98690997337346c386071b8d07f60fe90a892a325440cc818d034a32e24a8c951033e061c66249519c4e32ea48bcd471abe061c6ca4915922a254448b8435121d254621b8431125d24564a88915085a24d22d7c5af1dfd37966f28e1303de37ca720c27d1a7d38b60f88cfe9c4f064c6ea4dfb9b3e09d46a54df7837a3b326f0ce411bfa07cc7354d279a4e378471e81ed1bf137860f781f11bd1349e7168e2703e63782685cd271a5637ec1428d0a9a570a0c1408d2a9a4f397469382871bed42a62b0815ca14f13d428950a589ea10d428950a3829605240e850a1806e11fa825d04b1fdd12561e885d707ce1254360464184da190c32086d29f8305cc2bd44c5898a3f022d3c5a707b1427e01a847e81673c9c059813ca13b199c36b509b8716001283ac0b50172008a082c13b1e4e127c082813d08fe021c01a802295df00cc83a46d58da62bbc36a5099897e3fba84bc49f095e0f2284aca4b086a290c04f8962a127196c3834fff9ffe0b8a803c09b200d3c9e080813a88130f44204470181da1c0277cc1051df110ce21983d107123c9a848c0bb0279423e18f908d81760502845c3230da542262dd869f0d6d421e064813ca0b303b482c508587b213c27dac65b1f690fa627c836707d11dc63b887b88e0313ec3804f459e8a11ea841c1e904561a9c36c5081897613ec326900320ff1d8c3da8f808e4b170435b428b8e4a0a2a83ec459078d41ee2b28162a0cf419c089507989b23fba83bc5f9046941d62b0820f02c541ce07a811288f30d9c23c50719fe63c2282cc4fb20b11c963b38724a0df132c7954fb19fba196c1868fb10f8541b618280f720d713fc1a15069859a19947b750679f5a1df4748506589a216541e1505981ea193482c4f7b81563dea831c00900f541862668fb9859a3ee23b2c4b90ec9417e7a686b4a0bb0324210505b8cda407282cc2b90e01415e07690558572044a825caed0ef140fe021900aa063006400580a8a03f0d8c278501d8bd61b5a7b7c6e51edd4006279851299a70b146694fdf8c9a3e026dac3210bee1b5a5aac5711f4505d60b781750552099c0114b53859a2d3e36986d70eea2d3634986a70d4a15c42ab854496973e8c3684b4982560c3c3518f78965f05bc0e74a878aba168c2a247758dbe3f3a399c7750e960daa2f9c31d1f461b4a2f7c12b203d019e2f985ef0a89018603380610e6640fc267847f1f2a158c7958ec5203a0edc4cec67d023522561cb84b29127133c76283f508fd1cce0338061099e1ccc795475781ee4002399c0670e662a1c07d903f00c2133c09c851f15ee047401690128e672d3c39984b911262d22399c06700c2133c28f8423169e193481f8b4b09f21ccc5a68441088a2d245a983670b760fa623b875707d11cce5a7903f169613e41e887329127018475e899c8e67019c03084cf0a3e108c75b8e9b0dba2d4c5978b550b763edc1f384958eb21f1a248c69f0edd120607b8fb70cb612543e143b9892204ba063c395018e0ee21bdc2e30e661eea1bbc6dd1f9d01860338481112622541bd83770992018423f8f950ac60b6408d811f00d603e47c68380894f3e947f7437b80ce1204264837706f6046c08f8eb31b6a03f403e437b86ee120403384c91f2a11ac1bd84a7022e36d403e80450ce619f463284b29b6b13247ef437b9f2a11fc2b1837b20390dde033904b0902019c264847f06ee40c4253c48100ce13247ca846b1126225408e84ab01fe03f407d8b2f094e2a1c17d81550d520bac33e8b55062236d2829c6a90db1074e0b781d2a0a303fc091504f871a1062030c06101fa0472826c7b91f4a145a819c06101fa40ca825c99d0cbf01cc08d46458cbe1912824c03506fd40f6258811e96a30e247a140c589aa165c16c8692818303040628022890312045a48b51169e13cc25b903f169610c41b385130ef63ab481e50478db61984349441f8bda107a822c2d9208701c408d50418cc21b4281fc09f133940f63268476a07709a432250398cb60eb281bc5930a8940d61e98420a067135416c8120a04f159c1c2448180ce1204813903180e62672817c4b1024540b63ae877ea05703ec09144918922101a814c4271e85409e81384591339409e03384d3023a12bc2ca83caa04b0c2c0958ecea02b03f42534481969e2d44240899c95ef03ec57b448189022d4c033807309a613cc25b85130ef61d5404f811d02362d2c2e784af0b76405433f86850c9a3a2a811c46b09e211fc01a83ef1d1d40863ae87c50d8d407e1878feaa03b11fc80dc03507011db628180f50cb61db43e386c0a02f17b420c4ae9880a2ba43605013810e02a2808c4550996147a1d4cf710751400e27d80ed2005)) (q (ReplayFast.packedGroup 6 0x19b41949052a33343e41af8dc6a32f08fc1a0472589fa1c92732c4fd1f01382e27e8f089a6f399469b827b1c1544ae121912aa32b3e047aa83428b6716cc1ec5193809a07428c8c30522f13bae1b08eeaa31f3d34359518d84860d228c5c4c3213e45a28c4c66d06661b628c3c66d066640728c2c3650c8e44328c1c36507c546062238ec49e8b03b47a2517f8d321a7c5e0514789fa451a8bec309060a2eca8bdc23f069145e627e85c122ef0d0c78991758e76139443551738f5e11a42485171864a08e28b7c16f049e08c28b6d16d177a0c245ec516d86020c3c5ff50779c2e34fc13d8e6c86f70dec7c05027a12e04722bbc57702f9331e0a59076991314fc29d8363198d31ee892807d008608c261fcc7b187e09ec6444037806e409a8b5c5290a561aba8b4c4c31f2a3f6c8825167876e3acc1c0516585f2173a7c2d0b31a5d0ed61da8f84a2c70be42e78dcea2c317045be515f893a127c15650dba1b60c3c18889aca2bb00fc03c515b9b4e33fc0878cb2a2b305bc8abc2a90562040c1385155a16634bc687915384ea34a28a8c66d0dad453e5758f948a0b15742af84828923141424850a7884e429a8a6c0890151452e2b28ee68c8319047324db783be08da34ac4490bda36da1c6c509071a1a528a4ceab1f01451e34f8724a0b70c8480e46e1863a1b8482d51458b820f9a8a1c42717e5450646388c9004544fe76e8b269443010c03e443188620d9c5108512a2771074210838d08cd3ac62788eb1227544f62e086b2a27717dc1ec406380c6148289cc647078b13247ca439187220f12361d0e10d853ebe7d79098a26f127424f90e4a26b1e7c39f4ef581e63bd2867c30506022e32844d0cf21122ad2899c3411eaa1aca743cf5506892576122895c9d030914121833c9a773a1c69d84751d0144c62dd86b283c3091c0b7810903c208c283bc537029a14f483b512f83d214a40b1512d86c211b42595085803211c4842512b8b7e183a80ac21f04361b62729d0f9099238d67ed8f949c57127c80a4de59bca38ac0f981ed1c6938ae72981f11c5544a607c80e4892f125c252811ea07b127481e5127829e052c1574fc989363f22844c30121110f161e583c50ab20e1288fc4c9223d449601f802d00f927b621a842913d9448e3e0872f05c51dae23484f90ed512460958490a24303fc03882cf02453b76199866d01fe0b3c76e4849908e2124011406381fa018c08e511fa1f23e542b1909f0701447626780d70a3d446e26584410a3d446622387bd8f7a147a23cc4f908f1422617f8303154d1c063268700a10713f4844408d811a420a3d2c64d0f492aa61838aa8804f065c0134d2b84ea34aa889c50b2225445e34c8f66a07f06c481f4df7805e37da830c6e720c10dde2668376a00712ec801431581f60c52882c4c308fd3de634c83091ef11cc617187310e5e3c643e09104a22b144421b877f0f3e184a34ac46b0d29105e21583890809023e04784168f570f4427e87aaa16f0f4485b511388da0d8426a8661096539763518e5ca22312fc25d89429f2f0d7c87c853f0a6a14b432984d50cbe410c7cb811f0b3612c43484f9789aa1b947cb507f84ca342a7a2c64d1e8911ee27984b70c9a41fc23d510fa21e16ec2e088a8a21f24bc2de8898892b10a424a510d89863e8220dc36306c2111c05f841aa2170d7c1b1845307f53e5e7cb8f7ea2130b5c33086df19a9332e22790f6998f1abc278477585ae13543ba49519a1634c413a8d108b9b14ec29685cc8f07254466587831bb6065c663510788da0d843408673096544160959103861e440636190ff892604c287ec59703a938be7228e2f03e638a2722c1ed03e23912877c66d21dd43ee87d84270862244287dc91b0856243a87cc4c908fd43de1af836100e6134c1e24ccb92a2332c6f781851c3941961af836120c943d60df8ed2a1e7131c23f50f189aa11b41b0866521df03fc25950ed85ae3dfa875ccf304fa33aa874c93112320d9c4a450e78db64102858d0b10b92169436850e582de40de19282b0969b163481b45ab8ae216ac2a246bb899a1b7433083770dae2d3436946b38d66136435d50e38b7a183a870c4d909ca3c8a2f3c007002202a22f1c5e70bc6151286fc16f055d43763bd9000a1b7273418589bc8e8b05143a2503f81aa40fa86ccc4718a207b46264ef1988e31840f98c5082cf3bc40b34c838b2e1ba2640c55b038a00bc0af4c7d837231f2617c2ed046d30b66418c5a98570f4434c8e5c833730bc6158c69033630b2615c1a1032a30aa617cc8118e2065c61750d7808600fc11a50d5957a0d9c55b50cb86022732641c50b0a1a432c6418aa9218f431c5614c83a196142c2868a99173231fe1878b7e98fb15cc021817c83b7167c0ed4c7587fe1682633cc7d18ea319c0cc8c7e98eb06340c08c7498fb31a4641818718f9015e01c80568eaf196c3ab50d382e6073a868c4f71691432e28690cb219f0c241838303152d432e285850d21962e341808aa6a197142c28682ff060a2ad2862c50b0a1a4314285850d219629e4866c30f1631432e285850d060243261818a8095530c441868aa8a18f0c2c5e0463b807a4302273c63b09cd43165848a7706122c42861c03d02d143062b78168a00312dc80050bf8b0a32f63bb8716991b32f46468c81033231c2703c4cf1e55) (ReplayFast.packedGroup 6 0x381a78fc30501ee0adc1a18f1320da1ce43a084db090e12f476087271f4a145c4ee8135052e02ac78f827f1a0a1b6c4fa8dc3086a3a9c4f1529f866e3a9294ec4cf0a3d4a6e91289b6a0f31ce483c87a11ed23fde2438ff6864f0c9c7525299820e04ea94bc31b13053d2e15e8f4a9e1f3c3c7ee4f73858612fc7b98342a52b0adc3858ece8b8b17142a251699d6645a2399c35d0e654a4e33086d6a523264c02989dc873f0f7c1cf836a8547127c1518046a51f09ec13f8d56a51b316c62c84b280934a1c6ac4047809205f402384b2a5170044004807c8e3b457401f8ea501951bee05886fb0e39459e15e9260a0e70af48395087863e421a219c31108651ca632d80f702561a8c13287289d8b0f1487c85630992046c8b38ec4a5130cc47524e1f9c3e0a0413d8e5e9c3f34cc13a8d2c830b06140cb8e1ea50f341413d8d9ca50b006c00680a8a4e709ac071811c9cbb0f4472e5271a4e249ca941c0fb1f554a0618f8358a4ff18fc136527d8a961d141b587490e2516c62d881e8a4f7143480f51f98ef21e14396874305c60d0c13191f8a1cb199416890e49d2f0c2434c86c51d2e3faa93cc2c30e013c2e1658f0a96a70c7433686df098e2d4a93bc4d50d1d49d6879865282c300bc0b04dff9bd637fc0c68dd6a4e735146a481a31aa13436686827f1c0549c69388199032a3692938cd83033a35f2937cd5719d611d46a6516b8496178c3184ebf8c7a45ac32947a388723afa26bc79d0f461d6c7d285170a32135c24284049a7f34fc73c82811c2d49ae235926aa4db40141c6926b88de194a934c66d0db1446605e9118a3df17b48f746d18d521b42933c00b00120bb40fd81e90a7209c266ac2d719a949961838afb222d498e3a1926185fe0d0a92fc45b1c454976266925b8dba3caa062c6610db6031292cc3090de516ae36f877522121b4c36b863f0aae16aa92bc30902654956459912781fe199489352538c8e3e02926c6df0cc236d2893c2d3224d2f3e92690008b233e8c8dc458b8b22162c7d141339ed23b040994bb997720c3c1808bf497732ee41848bcea4a33a8434785572495493e3bc91ed89ee145a8f5c4f723d50de63288378a19f0b0c7b55089a19e422281dc4b723d919a6334903a88f312e423c5125819a44920bac32502e93de627b8f788903140c24045f38cda17ca82dc6610dbe416a1f9c63507e618c2926c77b1e9a3f7a8a4c4f7229246ba925c63f0ca5492627b8eaaa20704ac7b48ec10d46440a923c3090bae489a922c30506122eba8fac661245d426e2a7909a9b87145c74891f493d71dfc3cf87850e861dec7a689eb134a10bc6e14f218f0a1d0c79052438cc249062fb922ea47f3a443bc8ec11d2613943d2523d856e0d1a90fcaed243d48ee2c786909f330c247cc4133826604d42728ea8a47308fc1608348a46f0e3c1e15235856e41b2919c4c7096548c62ea922f865a414a916c42f2355370e12185bd1f3a46343098647056a370a82fcf130686139482f873aa45717ac87352298b2e1a4a913cec11ed21b1436384e521fd41e618487390e8213fc7b48fa520f23aa2912c699056e3d2a902c2d1240944562bf9114a4470d9424152218c9a3e7290fc7790a2d48762ae8652a43741ec1bc8162a433191c7ce52178d321ada088c11102294856238846f04dd484e017907aa1c7090c8719052a4231b6c3308fcf0d16165c16d520f9f4a46ba906c6471ebd482e2cb8b2ea40f12fc15e906c8dff1bfc7d68ec10efa481a904cfa51e32481e84c84db1fd53a6625f80f30622196c82590e109b63a62902c6650b2e44dc3485203898e3e5215fc053057d48062c88690a3ff03cc09a51fd897e46ba7b9cf730a3147ee05685db000947e615a82aca1c7175487151f5885e27aa80fc46d203d273e8fa89cea3ef03fc16790dea3eb10dc4ec51f389ee3c228f8c2cf21c947be05f843f07a61072755ceab0d6d47b62798476a3d71a7c8f4c5bd0d6d0ee63ad8ec109ca13841dc51e782f208e28f2c7490f1d413e1e98439209d02360468232a3c719b418e86d6a3c3099c0725143a05a42aa66dccdb1c1e06147124ed1849e3b427e1c4a501fa3f0a817c4352285127624e902ea3bf093c0e6c16f03992f7621b843517b947766ac81811ad145c60b79170a3b701340ea51d984860d128ebc7411f4a40828eac7a10689474e21b85188707159c1c151d18e6e1c5a71ace3508fd40a61c490210ef21d6c8144db7864a36da8e7c4a70e813f2e0558fcaa39b053c0a582b2a19f0c2486751cb9d0208fc59351c99d6a290a8e3cb8723522f328b7c0ab22dd107e05f841ea38b0e2421283a6a387157c2ae8fa0a38316f46d34c1f82a63522604c30b1e45301660284370856307a602cc09085e30127a2c4fb1e893c8e27b8f22a37f18942e751bd88a63b121bcc379090546ee35491aca31f463c3bd51618b7645823c5c78b1d02265a8c2c5c10b762cea7cec5bd0d651ac61f191850d6104c67ce813096a310945a851b99f0e46228dbc16f0cda0ccc15851b586e243e28d9c43b0a3d16d60e0815a87ab15142e183d503ce16d28d8c0a705f546be27b8feea35b17ac8c451ab8486438a8d4c5f723113c0e27e8f02a34f362c65b81971ab146961228348a347090c8d0c2f7134931fe1888c7ea33f0c940b78251047146767598120a337)))) (q (q (ReplayFast.packedGroup 6 0x433c51d869f09ee1e945d683c50c8e47967c087af0f723b047d28f47235b12248d74e2ba35a2a947a48bb109ee38ac17a8b8b16921b7c5da4e2ba35a2a947158a3b1e922ec425f89bb235e47e417e90e12492027c04e91e4a3f338ac51d8f49176246b455291f905ea2e2a8fcc4bf235e1dec7569003175a3d3427b88c711922d247c08bb50c8e198494985f5098e3e8434586d30ab23e8a8f2d18517493a9e827822f1d4d473e0958f228ae3149c2b886530d1546b646488c7063e04145d68e2b14763d2479d8bb09c5726ec46388c905ae2be626a8093013638ac57c91a381f23dfa715ce2b0245468626883ca99b7053c0a582a88ddb1bb46ec819319b51bb60a8819f19b505a63768168a28b0dc41fd44ef866e032436c84ef084212bc0a051239e0a320c34851218cca0b4c26a9250a1df142c35484f1065a1aa4251921520a608641795061829e05341795025823a071c08f446f88de09c27e1c30b20493ec630086b29e2304ac8124eb1956609945524e2382563356326902499a31e2c0308b4f931e09044ec49f789fa45124fac57f1b0527ce28590ee93d703f43df49e384fe35ea1fbc3f70ba5275607c8fc28d93142c3648eb0938f133c89049b799aa155c3ba489580b601cc08b889488eb00942a483a108ea0db44c9d1e50b0d08161028df693070bb4138496b8eb63da47a1848f0d8120061668665055914ce2e085bb16e9040625f8706809f013c4ea82f5020111960278f4913a904064e3810108ca013c4ea853313ee03fc33282cd06320ab413192970ffb1a8c095830f0e6111964b589b70202199402789d5059a271c40087fd063211940b782b122ae0aa424f81070c7e264c4c1906113ee04ac4ee89f288cb013c4ea831912d6199416688010ffa1194268831b1e92260c4f9812b132627dc4eec30f1e45264e36f8b4e88cb25ac4c982c5009e275418c82cd2522020466889dd13ea199402789d506363d244c189f3061e10dc4fb8caf0dbe36d423249b7809e275408082cd0dca0c6412a8358934b1a8c18689e2820304044d28983009e3d044ea49a5820226dc4e3830b0256271c02789d50a6627dc36bc6a313c504064e3810113063d444db4101936e25ac07a82b9138e09940808fb113ed04064e389b7009e275413288010ffa3eac191849f0962040413586df0da61b5c35282f9134a416c7c389f5215a16f473549e384ca448c7ee47ff84a205bc597921303a91aee8e78344894f121c253404f93d625ac3ff89830d7627dc02789f309ee0c2483c8b49138e278c1a189b701fe4394160899293d71ffc4c186bb13ee013c4f984f7061241e492c47ff8d7627dc02789f309ee1ffc4b584bf1fde1e143a18e23056a3c4471182b50d7627dc02789f309ee1ffc4b584bf1fde1de47b49117136e1e143a1834905a227ac4c94e238d7627dc02789f309ee1ffc4b584bf1fde1de47b49117136e041c19887850e861994158816f13260b1c7118f11938e0c0c1a14e238ffe25ac35d89f7009e27cc27b84bf1fde1de47b49117136e0cc40838665056205bc4c982c70f0a1d0c1a489eb847e46824f1c6bb23591ffe752851506564a8a35dc6bb13ea013c4f984f70ffe271c4f5869f0cda0ccc4f187850e86370c4c181070be6264c16891b69b871de4760812b06023d1c07891f893c7145c2888dc3086a27742fb904f13c51ffe35d89f5009e27cc8d1896b097e46bc3c2874305ee269412187fb85860d2235dc5eb254911160b78234809f4a9c4c1804f025611144db92611e223a4a222c44513ee1fec4c986bb1dba25aa35dc44513ee013c953898310021ff47b582b50d751fee02792a713061fec4b582c71ed51fee22291a313ed111602792830cca1a7c9538983060204ac398910304c61ce41a19259058225ac8fb899281d71114711404fa55627dc94d89c7255627dc34c92a713060c24192804f05a2439407f896b058649649568e710e76136c37182f71e9a27d48f489a4809f271c1928993255627dc34c92a713060c243fd87ff05820d0c78e87390e761cf424984870cb2195c9138f4d1f5a3c4c26d8129024e485c784859d0a9a4abc4b58113022a03ac0278004a55f0b4c6cf52ada1ca03c407f8f13058625aa955c9c72553198436e8f30827f04fc2a252a7a552271c9538f01136d4a9e95389f70d324aa44e38f4b08fa25aa954ca0b250506e60dc807ca54f2cfc33086dd1ffa4a8a952c6db25260ccc36d86610da24a8e4e39283936e0bfc94189f720721f243a19260a50749744f55261936e480615b926093d726dc4f9916713d625aa8b3c4f7097e473c8b349eb936e27ac8d6d22513ed1aee19986baa34714cc4f589d48be70b048d2453390021ff488486df0eea155c8d189b70be614cc32951a3a506260c18b89c70eea0b5c40087fd234627cc19086baa34713dc185812b0c8e40921bdc69f06f5409634f826506f53c7e812869f1d8231724f5d29f130627ac78f89b693d70b4c95089f309aa19848d182fd06023c344e382670f62462417b91ad0bee13dc4fa89eb1b85468e16992a113e6135440087fd0cc24a8c4e38e9d23360ca436d8f0d13ea13dc13491a3068a1cec3a087a11e9a3e9427286b50a22370c32389dd2402019a951c12b05a603fc27b87a106860b048db89929e3f260c91289f725423c7c4f952a18dba) (q (ReplayFast.packedGroup 6 0x3a3c6a7808b2516187c1df83b3047612cc15086cf037b0bac19c40df807a02140b2835d028e1ccc1b586390e8e1c443758ec302da037c0708917051a09ba0d6c02d01aa021c89282252506413c05440cb805a15b42be836503d60ad40c88af51d8633840439125007e457405484d31e5e1e8c06541a982a2039e0158cea80af05ac0a88057005200ac67580e703de06f42df40e783de350c653405782d607bc0a881eb00ae15b40738d451aba00cc0d58ce481cf015c2b681eb01ce06ec0d48d61006641ec6b3828519d9039e0a880570ada15ac652405782fe05ac0f7815103d6015c6a28d43006616fc83d8d8908ea33c202bc057132605fc2a781eb01ce06a467185870066021c067878f01521d241c240e782a2015c4c98ce100b308746a0405782fe2bd42a7835d02d6051c0a880851d86356c3c6878f0f221d2437c836d00ae328c01c80590dd6039c67681a919d5015e0bf816b03de05446a28d5d035a015c6534d5b82fe153c2c34ca59a82087c6aa4ca3994a328c0d48ca0994b06c40de8d4095eb153c3898af50e2d264e0bf854d0a9e05ac0f7815103d616fc6a18ca507b6264c1b54d4383d6351401781c119cb41ec6be8d89050a33c2652c1bd19c200b406a90128b7f07ac6508ca7037600cc655907b196a0a1464f454d8ada0e84014854f24fa1d142df90be86df18b413041c38f2216020b5cce51ade15346b8836f02a2350c0f58e2d02d607040dd8ca5038633ba0b5cd770a9e0e64766815d001600bc295855b19de32946b985830e8e1c440b54ce582a2350c7168d77050a33ba2c1c02b1dd115360a88d43070707ac3c9436f82a2350c1b7854d037638b41c18d768a9b054476d8d4282d709fc6b6826f051a0a6c6ad803b0ada064c0b54383a3e233ba1b7c1511a8607ac0198ecd03d605446a1803306de329467781c31ae23b5490d8382838707ac0a88d43006635ac83d8d770a9a160c3a58791038647c2377c55b1dad070e0bf81ab0386356c6b9856d0742181c2c24583804a07ac0a88d43006641ec6bb854d1dd20e843778d7286df05446a185b703d600bc6408d730a8e4a5c6b5860720f635dc951817f035a356c2b685830f1a1e3c388874921863394066803f13c601ec1e283db070633bc1b78d70a54707ac94dc02f1d994a5e0a88d4303d637da948c041022e01e2941c2210e390e161ed836a82a307c41c2815119dd0e160f883851aee19f46bc43858b6e0a1c1c2526f85de0bea0a8c151050249866a481f11add38b60f58ed895eb1d243bb836b0b7e16121c2ce2d19dd0e0601a838115ea0e120b4c56d02d112b6256868aa4a31c443a251f1850a35ba630c1bb0d1931366e283a11b71312e29c85d08a0b278c0f58c4d21b2312c63085051dbe1742630cc4f03da310a282c50519e207b467545058aba14146c48c51850e3512282c5050abe15740f6926f009d312e62690d903d6278c6258d4319de3b7c2e8855d050e35da626caef13c707ac4f18c4d18c2317c6ba81ed1aa600cc67f8e8f015241ec00c8dcf23e209fc6cb4c4d83d607cc0f78d43189a312c01980a91d1e006483d91f118a235b28f8c2ef1af7190c1384c5199de09fc6bb49e383d635ac6c28c51189e07c46a2803301523a3c00c8cf1006635ec76b907b0a56362413889e2a3af0a146be4d7b99e200cc177907b1af609fc6c44ffb8b7a44ca7f1c4bb1e893aa607f91f09c570c249134bb58f821c243518ea91e8d2ec6016807a855702ec1554bad9df212ca5d2c30922063f8a5cec12b02612e5e264812097173cd436244ed8cc213b259dc0fb0b592c162648f3e954b475c1a34a3b8cca0aba4ddc6611ff5232633086dd1ff9231e2ea86c48e63124c1d645ad817604e203ac9bb1c562e5c9288a3b00ea2ec404e8b3b0b5a2a94079925d176a13341848ea3174a0b0c8bc45ad8e6240345c54075a4a228ec7158b97097e46bc3bd8ead20062eb423587850e860b0c1a182fd173a2c143988b8b118e232404d80b3154a49645da84c70a161aa4330809f1c6a13c40aa905300ea16b41ec52519192231c5ce8b051c1b0b6457c4b9d8e622e2c7158b97118e23244dd92511476371c5d68b9d17623a443c2874305820d2417b823f16752e7646489bb118e494451d8dc7175a05fc75e809d099e3a8c04d8b9d06fe2cec2e78ba51d9a0d9c2e081531c1949464dd8731171649448068aa4a4a338ac5cb82c70e622e2c9288309176a0bdc92e8b3b176208fc27b8fb3213149460798e2b172e0b1c4dd9251013a133459d8ea322f22e92928d251176a38ac5cb82c7176213dc83c8342a4a303cc7158b97058e49745d884bf20d548561fa90f89ccb0f1433e8ec499ef1a7c23487711fbd1cc634f8731154a33dc5d887a5175a131c7328e2b172e0ad41618f2f1475399667b8bb10d3e1e945d684c709ee1cc45528e6524273e048fcc6471f2939967158b970f721eec7d28743235e0d0c25f82fd1d4a28ea67bc731154a38ac5cb88c7119233dc51d82c31cca1ee43dd87670e86400c1a18bad05fa0412732ce6524ba2ed2732ce2b172e0b743988aa519ee28ec161869f06063c7424984cd24f22eb47ca864705f6029c7328ba499ef4a742678af713751cc67158b970d3e0b74096812b0602433c51d91f917624a845da833922061cc439c834304ee33da8fcce2b172e) (ReplayFast.packedGroup 6 0xd9c3d5458189ee2f3a2bbc0f520a9101e1c4836707a247147eb84068adb3e948f6456ba35e121c1d64567897e424a23acfdd0f861cac186865b08e915560648460879744d430743c7860a0c2459e437387960f1c1b98eea8a9f32fc75980788307060c721454d89e20fac74743818cca0b441c045258cca165c1688692828f0c7433682cd0dbe051c36944e7863a094c16686df06b1132e19b909088eb03d41328f7c88cf19848294087810e0b6479743e7859641421f0ce2b1ec90f7e36d9186877f02f409c4381899a1b8c91442df85be0efc1c043dd9bf6363a1dfc7512542404475e911b135226844d589a3073f13f41b5c4290b761a641b5439d8ee2420a1c2c0fb02710e064cf82df1c0e1b8c5af92a116c21a6494e84232172111c5ab8b5906db13f42dd836b87a2175c4b5836a85bf0b7c1b68eb716bd0db616f899f05be0db47578b5686db0b7c1b68a890702288c7a48061201a0aac5a08b3121060af493187ba86db0e0416f85bb09fa17ec1ed85cf1e9201846e886dd16c23f1c211844716b20f441b6438185be267a1bfc0c91e290b7e16f8f490996147c211911b20de3af43a889a1134601841bf851513361b74030922513550dfe1e884fd0b7625d492e89ab06db491c1b5c75307cd0b8657d86c485bf404475e89a8854b041c3328ff885170b0c3c04223866a454210fc36713410876850907a824b049417941dd8cc6162434941bd8c6e2a1c31a41af84aa4a020d6cf57046d063e13882ac82d7155c0654165802e0084085912c82a31934076900305720a2a0a3c66109a2162c349410f9c42066470c40cb8cc24a4c5aa86d281630ccc19082da810f03ec09c91250239021618f810480af155430a85ca80ab168c30c87ac8053054404381eb028e0bec16e816b00ae07bc6a29261005235346758c471886167c0b282ef0436035406780d9194233846a78039021e009404280b103ba355438d80cb0dee01520b2c151010e015c9308ceb04ee351a0a3c151010e05ac0f781651a89032e0c7821e816302141ff86fb03b9021e02b8029070636840f5803320f636ec1428cf880b30fd41c04057805205ac0f7815103d6015c76b815b0ace1d7a02bc0570a8e35146a68035028e01646a783f50152022c04380b106d605fc0d78d410ada1d1438b877701960e642c340cb86fe3f6c7cd8e3508ce117c24d861f084102c66a78ca1076e032a02cc147006a311c62180591942071c94880b11a82010c81f807d02320ec425982a50aed02c60e38353035a098401a92910c0a108c6238c430a8e15f42cf85b701621e340de8399010201f408c89eb05be19dc31741bd8ada1602058cce1007a15b404287110e321e1c0b681dd016231d46aa40b185ba17ac1118d4b02822aa418582ff158501663028547074602c46708059043a35040de82251aa906f62b5858524a21e3202cc19300b102c602680ab010a00e405841478a8e035406780d9194233846a7808500721814058c1471aaa0ffc2d081bd0161051e6508ce10746051c10fc21f1a810b7e30e8d58828f15b40c98585197a3b0a02bc0571aa2051c6a641bd8e6e1bf20a3cd4506a607240de814704c1086e01a8eed1d1d06f62ac867f013e0e0202bc2df0f263602014c16b03de05440f58057037a086c01482df0dde360a16fc1bb02b500a6014854f0b3e35146a8835303920b7c6a7839f0e8e1c640a38261019e3384042900f03b90b7e31580d904c1086e02b8151043649846a8836519d609dc6a381a70aae0a8631f92748437015c0e581eb006641ec6e48da5050a33f20e5c1eb0ddd06f602b816b03de07ac0de81cb194e43d465841cb83d632041028d82837b0544650815100ae35440f5816b03de35140e580d5037a059413041bd80ae05446a8816b03de35140a3c6291ab1015e0b581ef02a207ac02b839907420e740a380cb8196056c0dd81c1194d032e6218c471a8a32846a783530196071c016826101024a2c03e91252522187c08c80a90086011409c823b13d60fac36782a1037a13c20e1c4c91f41051e02b83a102d607bc0a8814719d6327c0d4c20519e1051e0a8816b028e015c1d08ca1073a07bc6a280cb24c2353c6238c43073207ac0d382771a8e18fc01681a907d613c4177827104da004c74d807a835300b40548fed00323a6c77941a7850a355a0a3c057074205ac0f78e2d028e475c0a38205050a32aa0a3cd89040a32d2065c0d501b232ba02bc16b03de054402b80cb02b63512065c05702b6032a073c0d5008640fc0be807d01fe2bca065c05702d605440f580cb1a82070c073821d19c202142a7859f0436087c6a58d550bfa15ac0d483df07c20f746a7813d028e1d1c38c878703ba17746ac8303061e0d5c3168ac0828f03646758d550ad6352c6208c4506ba051c2c182e1034e1e343c3852505be1a842ee41a7994235542b58585034e35241b5c35304c218b46ac42e18ad631046228c47188600b4747869705be1e342c042df828e1c643c3852503ba177416f82e10d7e139a0d4c54f03520daa0e1c151019635042a783db043e35540d480e706d506a62b585fd0e96070a0b2c3571ab1032e0a880cb1942037e0c9854c819706a42b6815102d6015c2be81eb01aa032c6a480d506a606b46708261005a4a440b28c471886153c2cf813919d6037c1ed83df0152))) (q (q (ReplayFast.packedGroup 6 0x473a1b5c6bd031e14ec29a87d704a60dac2fc86e52176204c3ab88210b0b0b3418c835886d7063c1b588210eae42ec409436b84a6063c22882cd06320dac2eb883b0dca0d621b5c18f0556204c18782a5106e0c6435186c51cfe1f043728f4d10760be48f5881c831f0dac16b82dd004214fc0c7828d04e60d7c007852d21f20be40b1865320fd0dae1b581a10fe9063e1b581a10fea0dac16e8585031e1fb2331c6df2525063e16b853f004203fc332818e8b0b0c643f6436b854a0684228859f06d512461408d8c86d724141af836b11f2332c47a842b21f21604480436b920a0d7c87c8901084e1602152c1a105ba114429d85350a5a141c15290f11e921fd485c925f11f224242e485bb25421be448685f910a20ce418785d71cf50a960d082a51e920b7437c8850854b068422882a51e920daa232c5d70b090dae280812b07a220ac1b58709099a17bc92d890c86d713f434f835f1e9a1dac480925322190a960d082a5099a3d2475187f4854b3d2447c41a18cc6133428386fb0dee04ac152845108ca068441081650cc229cc41f41a1899a06844178ea30fad068629d852d07b60f4427e81a1107617241b590830b7620fc3d786dd193612420d0c7d7060204ac30c80f1001e005c37184550702116c416881500fe10945ce8f1303423372232c66308a2119428390f106be381c87c92a10dc622f403a88cd09f60dac3f690b91171119633186fb0dee1144388812b06020d7c87c86d70dd6119236bd2a121721b5c49847118d3e04ac28083d10e221dac3848e928e371b7437189588e230d7c70386dd0dc643e427e894906d62512331c6fb0dee198c15284510a0220dc38883d109fa04ac1af90f919ee250a388c663124e027c40246fd8582220237dc663054a1bec37e80fb027202ec40247078c9a3d6a37ec2dd0df11bee16e88370df31334286846d1e561b7464446f788a2198c42f82a510261afc4318017003a003c010850721e2212417f833b05ba14ec29a92a110ce17e419c85d71b611bae27d8cd48d7f1b8c703466388a2198c37586be8ddf0c0c35046eb8d3e13dc377830102561b3e3d086eb068612248d787790ef61cb436746ef8dde1a7c26a835f10ce0c0c7ac86471f421e9442d46efa22603c41b0846d09aa27cc0078021003a005c375884905fe3c8427b90ab0a2e214c21190f70fb51bae27b869f060204ac7898f470e121cbc367cf4d05c609e47c046bf8cc60a94228881302561a7c27b8f79107e198435f87790d9e3b0474988208d7f42ac35f85168d9f0ccc6e14663854a114433184f70c3a19842df88330d9e1dec7a686eb010620ea375d1eb21062074053882e8d9f42ac80086bf905a108c21790651075198e16e86558a7614fc35f461d81f6444a22ac45520c90a9615284510d9e1bac18186550c3a04ac79186628c3b1bbc16382b50d3e3d2c30e830306b61f2c42f8841097e46bc3838f590ef21df43c284930cb2195c3238f691ee23eb43a18e730d8a1a841a288530bb2218c11e83a702de165c8ed46ef86061a7c7b583431e3a217c3a08487241d195623682dd054a141c644461d801e008400e80170c3a212432a8ef48a3b1334371851c8dd7433c43346cf8a7e0a9416e853b0d7f1abc93d445988b241921d3c3890856162c08a83a70a960b1c3b946a18d46175c36242a5a19e0a94350925d10bd1a8634f835f097e13dc8d7877b1e9a3e0432384831fc6216a30ec10d001e008400e801702161874350884922ce217a350c30102563dac79182bd1189198e867885e8b43198404142a588a2420415240838db6020a152c2a51f760a942df8943222219848b391af117a1de408385a1066a1d6c2689151122605042ea842b1fb10a962df86610db61b744a289432222459c8d788bd0f0a16843a18687054a21f431cc2c7234918be13282ff1cb11146228893b24ba18ba316c507203d1866332861c88a318b4418869908a23f8c49944518d3218bc1af8363221a191c30c86b50d6613f42db891b07f6029c228889b1f3a24da30cc62f098618b4418861911fa1ebc3dd8f690e86445c45d86650b42496442b462f8c5e24ec30c88fd0c5a20c449a84bf235e1de47b4911711761e143a1877b1d5a400c92c893310ae131c302462f926a18bc46d86378d52142c80f462f8cc218b4418861911fa12fc31788570d3e459c45d85a1098e3d14499462f8c5a20c430c90cf11f918b631688bb0c5e24ec30c922511f918b631689350a0e43c2317c62d254224d2316c35f21f224cc30c88fd08da0d8426a862d1276444c4f980fb117648fc42b462d86be43e4499862b8d321e9230fcd0b12a209dc13d8e028c3b141c266912c8c33186445d861d1d3620c20b0c1c502c1187630c88bb0a5a14fc2df865312661934166835f001e03b46988d39058a21ec739891106ce246c30e8d11014e058a30ec61911760b342df89330c9a14b429f865301da34c40108d2b05ea09c230cc6191e9224d230cc5bf1266186482c88308c33186449d85bf0a7e14b432987748c3316fc499861910623db47a088568c3324cc25b80ed01ea0ae483346058cca16822dfc35f21e5168628681072259167e16b8f968b1712f47f4458982de09822c1c30117b51526296853b0b910e6e76f839a874315241d085828b0f16ec27e83d1085203b43b245858712) (ReplayFast.packedGroup 6 0x14618a843108b243ec2fd84510a020d6c02889310fa6246446684f5071212f407b83050a261de43bd877d1d821c9c3ad8f4d1f5a138c76780af015a137c27281270ed219740af883f057e0af48398115004a154c389879721821774149859d04fe1ae20afc919097a24c427a85130ef61d541af90f921d20f92028c3150862116487d85fb08a201440af890f116e13d490f415f88b243ec810877915da22e441084f520421dec3aa845106be43e445e836707c9014618485d90bb60d6c25f80f31d32438490486ff0a3222e43e788b70f8e1de43bd877d07a213d41c486c324ae3e643aa8f710cae02bc09383a700a60142099c6d108b217ec09984bf01e6057c0cd84010a321de4153925680a3113402883a506d247ea200c9311232429c1c487791d821d6c27182a78156467a0cdc0f3033624c448c888b09ea014c1638e8c833703cc25f835b0bb6176418490e10a3213fc90486ff0ef21dec3be87c724ae3e643aa8f710d8602ac05780ad0806100426d81270cae066c43c88770f9a11341d38051000a0da41d2419b858e04541a38053047a08fc6db889682bf03cc25f810d001e14b400b88f511f20e2427a90a70ef21df4760875b1ee2095c27180ab233e36dc43a807f02be014c7e98e8d0346067465d413388b2003c296813311ea23e441584bd21e203fc16990a721ca1df412b88751ee23b9c0cd8c8d009a15f47e941338da21164007852d002e167c416883f20420c243bc813304ae0c9405591711b6e205403f881d02be08fc5528e4d1c92189c153459f8da2116487882d30b3e24c448c90210ef21d6c85b80ab233e1bdc445459f861203fc26a866506c20c94946427188b214fc01088d511a6234427a84bd214e1de43bd877d1ed23d347b88fad04ae167c47885db0bb2412c45886650dae209c87882d304e247dc43886f78582315a36bc309097a1f442fd835b01e61b0c32b83a7009a014c43885eb82de0b4487e459fa1ce1a5c392809d11210e7682d8459073a0bd4469439d8a020e2425e82f511aa23c485387791d821d6c85b80ab0b3e209c079839d05fa0c647f588b109be196c3b4439d84be14ec00e839d046d0f8622c86d70da21c2417a85eb121e246447a84f507c2145a2f5d0290dee17ac47c470988b21c22085c45921f6020c22885d50dae042c384c8552052214a085c4590216243c2ea90fb01061bdc2f586fb85ea23e22f5d02107c338ac3bc410b88b243ec22882f50b7e175422c85fb0df60f843ad8779214e400425e810a87c3175422c85fb16a2042c2f583e112311bee47a890116a240b480046d791aa234c25e8b510eb61b5a218c3150861195634c86548da3198436d86d08def23547f889308cab13d41e88e2712d61b043bc84870a25187e2dd88548a930dac433444d8ee6152c2a383e288631fe4226880b0862020c17a87f08863114421380830fe21fd421887db23da1dec7a6854909ca1c9417b87e48a933de47f8880e8863020c3f884510862203c3fa842709ea145c3bc8f690a921876315804e8a93131c30291170fd9113622887f9084e143c29d852d0bf6118c2e487b286d713d46154315813e0c542a48451089a1f6c30f87ed06d6187230fc7f50fb611b41b08665064a187c26a90f105a63aa44f987dd101e0c241608c8a8c3f1fd427b87db0fae42643c287430c3e3fc492c880e8c3f13dc3eb90990ef2202c923861c889b0bd42a4436b89ee0d7c1888fb70f8e3e9490490ab0fae1fdc22690f906d6400402743158a92027c1af83150fae12fc8d7877b1d5a400c879804e8c3b18dc40743158a1a187418a90f1101e1fd491287ec87170e2c3994549813e020c3f8444d889a4192218c6610db63ff2215c27b1a91028605085ca873b0be40f4436b885e202a152c69f0a020f441ce40d381a608d20c7c4b70861042e4a284591225020e041836b0216203c152818f0fae114417c87e5100a12fc82d880b04e710bc28c877b1e9a47aa085c08306d6042c13982f90a7614b4456809f0ba224c42e082dd001e14fc010852d04e2058c8aa427385ba003c29d853f0042007429682cd05aa09cc4668ee704ca02740f488ad06a6027c2e88d268217063c152810a8343187c685827904fa3432085c09f0cc21b7c285835f001e008429a852d002e416c1908253217642c41ac82f9059a0b548878163021605940be90bd220e131c2688689122a11743c18d3b10f9020e1b581a10fea243404f82a50342241447c84f508a20f442a488f50856063c415850106be1a7c041885102563b243bd8f4d0ed624049298482810715243308b3f0106068445a82dd004214fc13988f908a20a9448288f5085614ec29689090b9211742dd82651ccd15260c781a110560a9448284bf08a21164484842f09ee144c3bd8f4d23d60274030436b83420b741b5854910a21af432a46eb88da322236bc779214d15260c781a106d620ac15286d712090dae228800f0042007400b85490dd60dac37d86f72176212412982cd06b21b9404f84f710c6397442a46fb8fda0c6c3ed46f7801e008400e8017063e0c64424436b88ea0daa375c549054a201485d885e8a930dac09580f30a923ed415286d711891526166830f06d60a9416e800f0a7e008429686d7100a094c18c82f906b2027c451816304e21b942a489270b8242cc69a46d7861e)) (q (ReplayFast.packedGroup 6 0x3dfc16f811b08463dc407c84b900d61ea47c6821e88b304545ba4457822a013a22ac2d91f791146351830306863c742538740889b0edc7964431830210c2219c1cf021e0cf2218c18d18e5109e2b286908837039401144098ade18ec8e885de88071574935440188d613c21f2c2e703410f8625c8af08793495c3bc43a785a209b21cec153164d0dae4d485bb13410da61849078854712c4151435b86161ca21a8c32302790d1e2619168863f19844db418f89ea063a02bc5a300ad082e10591be862b106c028408f89d6023a15fc20721e9024604885b282f7336c0bd427189f21d920d1c4fb1fbd067625e91d2832b12fc7e6405d80ba3b420c8c30918fd062618c8c7c82cf04ac27b91d4828705e415840038d5619a2000c0030002059c0a1418784f609fc70b41838306061c6f6818d1c1d061e0c381811c9d060e7128e1b03323762087c10f030637fc0c481911bdd043e0d1810f032a067470e41a39bae37540d18dda830706040c3818284bf143427884a50275077e21389ee835f14e42948652801305747668529001207a20cdce3d1be209ec69141659972059430086031b8905966c285fd1b05057e13d849082670d442588f90821717dc27740a1885e135c91640839e4e09ac6c7407f81f64232028c10b010601fc4268051099a114475b8863035e219c2eb862d0d2e028428f8ea3013a108c42a884512d61ebc39240a180fe042c3ed407f80fe02840af8133035e24320afc07f00a21144099815f0dc624243fa84cd0a0e066c0b290f11d7a42e445a88f5086623e20cdc4230a3d05962eb8699099a0d7c0b28901221a191c751809d11f201844b587af227905964158ebd1d4623d42c388f882bf3eec02841339e920142050c07f00a2020c7a488d080ff0144041815f00fe4974478407f82be0144283813321e2114403f81af101e17ec29d852d02ca24c4050910a82cb20fc2fd84cd06be14ec29683db1f8e115c0b2910d0b923cac33e85bb0586369a0b2c3db0bf60d7c87485cd013a443c6dc407f8a0e43c41af800f002e1c6c74e883f12b2147422a838112622464445807f084a014c407845b0a4643a466c415f82be0144099850721e2020c228800f002e059441388ed0a3a11541c088d511a621c403f842500a61fc422d8cae82cb0144099819b06120c942668165099a1734751809d221e36ba0cdc15f00a204cc184850721e2003c00b880b0fae1b8c22a838100f61fdc3ee8053064a335a0afc0510266141c878845102be1f5c923873924b1057e29d86bd0a6a17ec2fc84510bae014426685cd1d4602740af413380a213340418451001e008400e8017026622c40cd9141035e233418485d70d321b143e08f4d0fda0274751888d0e4a22e20d7d2a900a1066e92f87ec82cb116c28f413380a2042c09981650a0e1baa0b2c4cd0a0e198436e8e0702c904ce02892a9060a01442668507021648940998165107e0144266835f20b2252488686711e5504ce316869706be381c87c871b129213ec32682b70d6a1eec3a183410486203c04e88ac822b13ec383405180a2020c47281150c6e255208ac0510106239408a82f512090456028810b10be020c472811506120d7c09990f3128504ce34c8fe3106e199419290f11d520b4c37e8c8a822b4894462410b80a20454099810b099a181404184510fe21fb4464880f03363adc405419ba22e1f143cf85d703361fe4053851f0fca108c8d5419b8b7613f432d8699092904ce08581331e921fd20afd10f1b9904ce0288115900a042e085900d0df1042e0418051201a2392028c43100a2042c8068083099623c2085c451062a10c4028810b09ea020c099815f022a175c476845911a642ac3bc8f690556445c4584115884e13d41e88e27022a1b1c18388b10c0a134481488d282bf1144041842711a21954286846d0a6a17542eb88ed063e097c37280bb211e06bc11c84b105aa0a8a099c431201a014208ac42709ea121c2478513205a3d0a085c083201a2352028c431062a020c22880510216045449788d5026624c437d842f248e493a099c451125e10bc04188d50cc20c5c91788f90baa135c8d582f71131045618a843100a20454099808311da19849178f3108da0074364413388a2042c041853b0a6a17e408a88ed12b204cc17a89088267109c27a83090a2e41e43bc925715da02ac03a81331076057c443824f22e1057e1638347047a08fc6db88a882670c9433290f105a63aa464582c1110d04562dd8451084e13d428b877b0eaa1842085c083109a2154228810b022a47d4433411586d6218a085c10b0a7614d4431845110aa17542fc850b0cc2187c213835f06c240a426b88530c1613442be816500e60f22085c53b0a6a218c2288855084e13d4041884d0216214408a81330baa17e4366850b21e2187c4098ec909ae1de4895860f0eb62114122840903be45bc4204133a336152208ac863010621342288e9d0a91042e43184510106213418b854880a310c418a808308a2003c010801d002e1164085805110aa213442986d1097a219c12b90a70ef21dec3ad8f691e9a42dc0558115109236dc42286990e490456368886705ea445c428405188a2020c18a843108b243ec08583e10a020e7413886d10266014447a88f9121a22d41c484bd01ee0c4432d90a70ef23b043b484df1d9d) (ReplayFast.packedGroup 6 0x51e0128acd00722f9c36f866105ba01fc6088923123e3d445d1831d028e0b348f186d318061a948ab85751f4611bc8af87b10026002c37082c91b6a2c6c85e8c0508ba014c6574025804a2f9c19186610dbe1b4c35286631246247c7d5849f06a215c411582f91f462d9485684a706a6132c4f1412785ea03160128be680ff049c7a48be6804b0094566807f182a132c0274025818a2e8c01c802518290b860398442818b00e49128c14807300e46098127182203145d1830505c23c7c5e342e18cc2049c608803918260b8491740c5824e304401c8c13018a2f1c8cd82e18baa17dc607842f09ae48b417b8b64818b049c608803918260c0409581671e4609141708a5e80730e0452f80c516360b040938c1109ee140401c4381824e304425f83811d821de48d743819f2600e2170cedd1635049e03f925d182901fe0129225174500e67f88bc6804b00945e38303070201fc52f804f159a2e942a48c11138e2c6c122925f182500960128549182100965058acd0612049c52f803901e6009426d812985863c4a093c549182211f456683090d7d00e6192803914be03fc2a48c1108fa2b341848e071b6619f487287451b3d00e601c804f0816137201cc2e1009d0096184891d12421afc52f800581e60c2434c92590c92192c16187390e761cf478e8f131d8238ac7a68fad090e1964093812923fe485c0888fcd0b3a00e401280048d7f0c9417b86bf16ca173c60985bd1b5d152627b8549159a0c245a48369178e1994379834314be3aa43a2454980fe2f1c381804e80ff0cc4181838114be01fc0274381809e1bcc60886a305562b345d28f6b176a04ac11e82c70e5e3a5c1728b1b0baa07641c0816f046a304c05f85d7181d0b86205854905c23042205c30306122f1c3818acc85c3133475b851f1826013c34c8447181e175c2058acd06120b8226ec6f31822013c92f8c1304861372379c4bf235e1e143a186f28e8b0b0458d440b8e8a1f1c7d2840b18221d248d78a5f097a3a7c601440b8816297c2678af72539102e88c8c0f1d7a300c1c487450f8a1d7434c84c10816108c7e347498e8a1f1c7d291fc8e8b1a6488b86c517460bf494c44dd813a2d92205c40508161374055876d0272041c5d147338d323d8c43587c08e532ba426e876c8d63175c34c84fd0b760f444b587530f5e1ac238dc2f1012213c22acc4cf0ab11c1629e852f0e091c460288509203d1c266bb8d5703da362208cc119112912b62568e5f1bfa0a0c7364707850e38fa37fcc3518d609fc63b452198da30dc13f8c788723026c03984d30a4246641c845139ab2367493f84f99ba60a1c68244ad8a26381413e8e7888330d841b1841900a111261b0836300a2112480b449b893612b21f0c4f907c110ce2ba84328dfb17b402885e28cab195468446fb867a362c6b486f9031a3b4c6e546f9a3ba362a32bcde70cba37d22eec6570bb906260c482ae8def0c6413188008daf00a46d346d1818204f22eec5dd1bd51b1e0a982411bd51b0e81e82b08d7300a436186b91b091b0e0148d748d7307b46a946ab805e320483d868c83d307a493381628cd708747d046698cca3e9c158465d83da07bc70a46579c5e378c0f78e008cab176c0f78d0e8c7707cc85991531f09138e70f84e31a2518be03b859903ad18b631f91568c4f1a8c095830f1ffe17ba30fc5b109e1186630c861f1a4209ec71d461f850209d468f46199bd642d4684460b850e34840f68d168c0734fc3018283050a344a301cd33050e38120f4c5290a563aec0f445f984da09ac29c801903d107c60f88d228bbb391471445db9a3234540f98d068bb317e40b245cd8bea19ac91745b38a5e150432945a3932e10d44c8459f9a9e368c13a8d928b0f1984369406580ca046a2b5c4f7210610d4826444389a6110a2acc0fb0239155e35482f28a930d1439c87410a473da47d2856a8a3b0adc317451384ea09e470b42919a82352c1488d468a0304ac18087a10685021e26a808689ff1a943538f87213913be0a5814d046513ae89388c082c3046c70f816109c7381413b8dfc892b131c24a86510d15137e755851285930b248ac44c382563022237c2cd08de3ee2253c49f08de3e9a1d4c3a90ef912562ac85571f411246005807c88df155c34944598a8a05e48ab44559f1219f48a843c782de0b448ab437785a63c321b5c47108dd087e950821f06d6497c85c8e071cca0ddc8228458843f0dac248836b08aa2d1c8068a9524be42e45b59161043e191c59e83c7092a0adc899449586d6497c5be90451d01115616e8f9e86d74a844d5821f0c8e135422a833d05b21afc94e8e0705be108c3f087e52066047c08d80f900d63e34732836b13420fa402744558d7e0cec0bf826119a2087c22a8e0705be19ec74d89f500e9115619d817f19a20aec1838fe52071087e22a92a1078a087c22b89aa843f4a7421183c50d7e4a8410f833d05be42e4223849516d62df45b88b770b7613f42bf838907a212e41b3874e892b1afc1e28455043e116618390390f921d0c19e82bb06823a0422c449185a603fc30c912715f1116e87f83ac88ab3e6c1bbd2a10d7e4a7474d82df167a01d459b899b2172111c59984651669087e16c9043043e3a6c4cd421f85b2410c22a8975060a0b6482190331f360ddc3f089ab0fca013c81c929d0f86))))) (q (q (q (ReplayFast.packedGroup 6 0x130626d91e8891b0cec17d85670ab2027419d85671f8e108c43c82fb099a123450591b30982180488b84750e061f02300d11b2316221a260c9ad1386445c2dd887b0f8112367e38423141613041818601222e196c23a89a50f861cac74a848d12d1180605389b5073e26ca260c6990c02258c4e284c1073e27043a889c28c03029c42f456790f20cec35e84cd0c024a743b0887d24e6422419c86a121723af4223888b0dde1d5c2b346ef8dde420c1cf87b917522e6c3bbc7670eed1bbe5d080250dde3cd40d1488b90be04545e6839f0049217e5c1839f17091a863008761099a21f494e842310f21a8442f45678ace045428e82d914f5217e027811512ed1a8642f911b23661a843ab8887809e26c44d988818c9a16ec1f4485f8d421d5c4da86ef0f82217c02746a1809e04544d6460190f20cec17d809d099a1a848d9860111020c0c4ad82c306861cec7a6908312fd220686785e38bc61c0e7a6908312cd18064bc83090d32258c161925902521c0c39c873b09b638ac7a692170d6a0824106860118a11a8644088870606256c16183430e723da43508980910f433c3ab80f1974a1ff44ae826312d22584168816f0dde199415787c701e23c647a3488192c625e434c830924b204a439c873b09b6491c7a686b511b2235c002487b9e9a1f3a43cc6e310f21d8403a887d0ab2045443d487d933a0f1243dcbd30eae2b7a43cc33b05f60274371887910d7489443548798dc621e44c390cf12dd21e619d86bd0b06292c55988e711d621de41084db025121d6196855690e307ac17d486b941601d2433c3251b5d04ce28a8074811f1aa4197813304be023c09e4863861e26fa42fcf4d0345216e02790811399215e0128f4d0e49215627e8f5a90a713f4012449f8276127c28f4851805232ca426c43513a114c6293853083bf077c4fc45318a6217423d5c09f0f55199e071826a8787020480584d1008a0f0a008c01120c507f62cb81fc8ae7199c2b948458b2e0b540e74841864213fa3dfc0410f7d20fe017914a819714fc1b184a7019520ee2008652906f11ac919483381ea49e2418c0f324f120be4d7905912c91a262868bac8cf33be409c45738af62d2a1b0c5730d1219e2065c3610195015e0f580568373010c0dc41df83be279a416c1eb0b9d19e633c804689bb0b0c26e428b89760a2a413c4fd104300147848f5524b111be4fc846f13ad20568be8bff06222e52409c1eb01512006016915c8fcb07ac13047e18c8e0ad48ca47d39ea22c0a2bac575155d1f4618189788f9f13f490b47cd8b762ae23e5c3092195160e3e687cb0b0630023e2c7c517da0c045e547cd95822b9c1818ab28f970c241878bbe8f8b0c241878bb68f5702742e745478c0e151c0b446558f562de42dd8b668bb716f42e08c1a8a5714ac77d41f18caa176c0f681f08f67435455c47b1805233fa3d5c5bd0b82305a3d4d1c30cc51e5e34c8fe28317062c6ef4791a536046a3c7c52b18951e3679a90388cdf13243c9821d0385050e33781428f0f16f42e08a608f0316f42e08bea87cf3d445ec418985ae03fc33283e7055a44840c48ea08eef19341f0472987a64512292c6e50a491306260865b0e511ac621486b08e53175c1c487288eeb19345fc407f849601fa2f4c24313f9171621683891e663dec20241678602059a2d5c14f0b550a8e25282a28a930d842e242cb863a0b2a274c6a90a91023e274808e8bc317942f085e900a21512073c02d01cd13b636d84ec8ee712ac4ea45ab8cc216aa2f1c30f176906b637e91e703590f561e685e307a91dc6526830114111db61ff84088ed71e4c88246ed8dda32ba2b6c56d0e8110968a183d108491716296853f0b891b561b08363019513fe27f86d48ed30b4479445d98a4e14a42ec470b9fd60b0c3854765a44a27ea3afc4c70ca2163c345475d898e194491d41ad8dfa06b2094c0f3025110962128f328ea7489403a474f8c9e19442bc474b8a2e067421a91c9148115e6253922e82d71b6c0b5454f88d6153a09fc4cd0af2112c1b88eb50c9e19ec91b813e8e9317a4873413f88d60de41e6813e8e8b199426382d122451c0e78e83430926121c7e242c7858e45ea379c46b23863b82370c14b029a08c235fc6472291198e76f85ca880f12e421284068cb3014483a464b8582465a324c59500e641f22e3c2b705822c0a2e2c6fd06c6417402845c3847e2ca22bacaab06ce2ab22b8c6651d51159e7878fd08ab73b047b4845a855b199407f82d322420ab219fc23f067d050619b81411e4e01443684141866e042c06484b10281152619782f289bf0fac27844dd856e28e226bcf4f235d129e2fb80511f0d0cfe15d833e88df09144ca445d860a4a520b5c50b1d42449c878833302d60c8a221c73d09263f9a213cf51175d0b2e1658f0c884344ec231440ba01a013a1c0c4f70d3e137a1a8c3030de50c8e169866524ed0c7e18f8edd1d010c7e5ba823f1dba2c8a0a3c949128e008a093c5c30b8904062ad84268197108402840c58ada1ee203fc5c70c61009606280cb159a00947a08a5e804b009460a8127178e032c566831b17460c3432d807f02023042065c127178e009460a807f21a2304201cc3070acd00960128acd00722f9c0658317178d032e0128acd00722f9c491891f0dbe051c52f9109063e032c18e8f511745) (q (ReplayFast.packedGroup 6 0x5d60ba90c71731064630889da8247064426681230a0e1b8c17b87a900b23d243e841238dc63d240c88fc70846133402c82f700c21b1c11e85070eaa1f3c5fd85bd24421ee43db87670f3e400c3098a5b0afa12740918691094a369c2ae86628eab3d2402c86e308a6082c3aa47cf85ee3d2402c86e30f9e1a6436847d1a38201823e7c4cd00c2141c24e8123094a47041cdc39b1e4a198a3acc4fb0e651b1e0c88f4900b21b8c28382f700c213343ac876b0f9e16f43d489db0d8e39ba3d4c46b0f511f3e75e91bd23151b1e4bd86c70622263c0e689ae8eb30bdc030875917f648843dc87672006046c52d4759899a0bdc03086ef1d46173c3aac7811b4d1bbe34c811b0da3013c7f18964832306447a4805905f61b4404e89da8da3367c30891bd23021b4455c86b115751b463e286b117711846431897a83233d2402c811b084e06446cf442797f6159c52d4191884e06442b3d17f1fc5064655e830f177505d60c88174884f28fc1878a0287c73c9c368417595522a62098c5bd0486476409884db22e904fe5058a3481330c243e8405980b20cec3958427201a0166213855900b2029c02c82f70dba04fc04c885b12e1026602c82f70dc6109c36e8fc7084613340ba813f0a0e1bcc8c5911b1416026433e927f12e20b0c80c82c3174e3c5c5e5409989060d944f484fd0b7627c44e683d121063fd41f140598676109c36e84cd02ea04fc17d8f0100b246cc2b3804f013228bc4198b3c813319340288f9d0f721d9c801883d0132029477c8f068acf109c266813f02ea1b7402c91b300a20cec17d85671356090c2de8f01137a0adc89982fd101a04122b3cfc70c8e0fd4241405986760bec78080590ace18441cc82df009e48843dc8767200625c2308c04f0c9a18447f991308c23193480183e114b9159e531802510662e9a02ccfc70846462c1cc911b06ea0b7c2de805909fa159c89887b90eb218444f845678c8e3e6a02cca6305861c0c3238059090514763aa8f4d1e05109e0ba813f0dde4a8494e887d0846109c75e8447013a42e428e8a9515a62b8456585672441147685c87610a3a087c32692210f721d9c38182b7174e0f845cf451d804a2ebc9228b7718420adc12183d106821cec3aa89f6884f1bbc19d887d0ec24a842678175027e1f9c17b927321120ce42138ab5154e2b8428e82650c9a19f47314427884e13ec3e747e78ec2013c32687e7056e26f23f3c703043d1f8e32691328fbf1f0c27e84270f9f19344de8f111399109e2138bd48f872f2c7a88ba68eef1934381470b96d600945d3864d056e1c0a377c6ef1d7a05d409f86dd099a3f1c75184230e16298c2dd8a5d14c6462c1f48a6a8e170cec0ba813f0e161cae04e82fa8e170b0c37186dd1f8e111c21184cd1d463af417b85cf0e162a545698acb15b616f427e83d1231a369c659873b0d0a1d548c18c4c8e171b8c2668ea305ee173c16186dd1f8e3af4079870101b2462c5bb82430b7a3612381d18d1eaa3e72377c6dd02ea04fc4b886dd0dc6147c360c989219e273228fc6dd1f8e0bdc4d582430b7a0fdc28f46a18c8e488a28fc2f706760b0c6c28da704c206ec33e8d531b9e0a1c67f4175827e1b8c0ba92a10a3e1564573451fa542147c60d90b913f9147e3b08075091b03dc18282b725423d448bc8bdb05ee087a0bac175027e1b8c24684cb223201444ab80d11f8d05d60ba813f0dc61b745388ae716fa433c17b8bda82eb0cec0f582fb091a40342468eaf0dc605d403a82b7027e147a0bac48d1d5e123475e81eb027e1b8c2e781750b821b745388c0d0586369c65982d100a62caa28fc6dd14e2306c57380f52321123609f86e303cb1b744fe41758dba306a09fc6e3091a0bdc266813f1d46173c75e81750ec221f482481e5043e090c9328b3b0a3d159e3bb87b88a3f16f42608db915362a741b38aa083cb1a6403a9117022a1f0442b8b7482eb04fc24682f702ea1b0480686e3099a3a8c2e7851f088e079435092250ace496450e41e5899a079428f46c182ea1b8c3a941758dc6123417b84cd027e3a8c2e7851f02ea3c0422381e5064a159c350830924b236bc2dd8a248d432a2c1cf8a8c8acf1ce439d8f4d0e062d8c9238a8a83cb090c2de80d91b0905d609f848d1e021b8c17b84cd1d46173c0ba8a93114e28b4452882716d105d678084cd1d460c5435082c30ace08fc0ba8da70cfa0b446e78a7f163a221444184fd000905d633285c1005224ac58e81e501360b440ba46a1940e1e1c18488668acf1a6416183490e763d343928ad1125224b41848876827f123409f886907473c0434c92250fda25843f48fe306560414027413f891a159c3b086a102230bdc26686990a0e1c2c4ad87db0fb225d47f182c3048616f43778981009e0d241cf85d70e721cec39e873f12fe3da47a68fad0f3e04fc3608f9d235618344be8493090e0e8c088470b861213044af87e30fbe21da260c3090d32476439c873b1d823da47a684c108b51c0e2dd87ce8ddf0b0c1a4873b1e9a1c948d9897e8d431b8c3508309130d1a864b78809100e21dc4c34567891a0bdc37187530ace21f430092650486087a300d29d08461804220843b110d0fa632683e88c031a644cd89b512ee013c2eb8309171648822b3c6e305ee1d4c912899b12c21fac3f389770486208418484db0e15) (ReplayFast.packedGroup 6 0xdac61d827f190d031e371801700b24a74088846100ee0bdc3c586e704c20e6416f85cf076e43e4036803f0a0e3a6c07880c70b7a034464282eb1d1d044608886e72361044600b929d242a0bdc371803f043e3a6c06380f10b7a090c17b929d099e1b9c28383eb07ee044417584f1094a3214812826082234a741f580590b7a0bdc373850701a2324c1308df7038e13c47048e6f05de09d473040f188ae01d2068c2430b7a392a063c3070c0201d2022c0ff059e047a020c0fb08e212cc33b8f2e807f005c94e8ea5070a08bc3738059007e1b8c17d9225010e3a6c1e08075044208440b2403f88fa005e37386e3008200fc02c801705f6258c181895b174a440c3fe87570e72098c1a182b512de25742f180f112c23ca40638ea70876034200bc041007e1a6402c804d008a005a068c3d301a1005e34c8059009a0444184801682231a647a584cd009a141c54b8797002e199455782fd0a9e0044759816f05a201ec15491570c7e39ca022c303002d010602c80072022446c3a8804110d6489409f839f12cd010634c8059000e404488d8751007e01347a5886b002e0bf4181929910bd00fe02c804d05ee0e8c3718699008200fc17b8111152501063718059009a010402284c112dd01161848699002d010637183a30222261a01fc309002e044451640178586048a008c041008a3ae2003c007002e2ec2003cbb10022001c00a803f0cf1064634b82f282473f8409141718dc62962091c34308863c72068d00901a1039634c8725048d038e13187fc81a308441fd40598dba048c75e8f4900b21b8c0b880d1056a30042668ea323162fe407287971582038c52c417182463af47a480d1056a01640c886dd1f8e108c223811b0266462c17281710b7603b4186417197f61a640b8430d84e21e5c5f142e597da1e5c01242a5854a2fea138c4fd08f209c43b184e10f6a1ada0e9c30d17c504ce52d8a5114a61ac409941919d5e048a0b8cbfb004a0db45f7413394b629445278a5508ca294a091c6dd01a20ad40c880e31e920164371812314b20ae409941238dc63d240e98fc70a36064417b850701a20ad4071817100b2048c4e8839b0b761bcc8ad4247a42e13ec0124123947e296c52890830f5e3da428a8122832305c47a480d100b21b8c0e982f703222fac5608bbf09fa1b7460080e510fa296488186270f5e09e478441918dba074c17b81711e92034402c897b13b627444df8397032245fc841812b0ec21ebc4b28ec10e5a3da407982c5026e0b94362898f015607642ea8247088908ee5db87571721074e02c8f490dc6276436e81711e92034415a80590dc6141c7e381d302360bec4b2839b0ed60ae416289af131e07341308589064a439415484a505da0bbc278840d081e08ea186c733171d0a960128b9309fa1ccc55e41d38846276c4e989d10d320db20b8c0a71e92016437189d91e921b8c02c80d10dba018426691b3056a141c08d8965073616f44ed89d308d61dac3d482b9058a175c4d7898f1b9a1ab42c681d282771e5c358804e824728fc7ee8a3281c7133c81540d18dba3d2402c86e301a2242409d812301c504ee0688f4900b21b8c56084cd1f8e04ec5df80e31d7a3a8c04e844717d6462c0308bf309fa451c5fc83d122e504ee37180d100b23d245608fc707ee133460082f700c2039443e8f9b08fe296433e83f5027503965fc877509f61e5c7848a590f5e1d847b48fb700e9038e02c8f4901a21b8c4ec40d19e92016407280e30d0a3f1c152831501b203440a58149214605c2152cf4901c6039433e80591f3615641cd41718f0621ca092d28f1b360a1c6a340e381ca3d2433e80591f36038c17b809d072e0b4c1cd40e381ca3d24371867d1f363f1c1fb842300b201842de80e305a60b441cd8ebd013e03640928d85048228443cb8b1281c71b8c02c8f491f8e01842de80e50cfa3e6c1fb868508a60364071815b0549038e02c8f4901ca1b8c3428fc707ee01842de82fb0cfa3e6c229844701b2038c2ec8ed6824b2fec5f683e917c5038e0728f490dc61a147e380590cfa3e6c2de845301b2074404f8ebd20920fdc2b490a3062a19dc26680e305d21ae2071c09f088e141c0b98171079a401c1868471210a12cc071812488a725ec215c9db135e1d64027439792f6276c4df8757135d0c3675e8447072d0a9618682410549067e6538d83033e3512213ca79219a2c22186c2a51ca233340cf8df0854b29e457f8b130eb22c62091c0930136446405d87bd0cf2036466340e581ca048c7a48059099a40ac7a9809d014e08444b289d10b76456a072cf490dc60a94266805905ee048c7e3830d01c904060808ed681cb133417b806105d60ba417385070236039406c902307371b4434c89da81cb1c442ee81491db23b5c019815b0b2633140ea84b1094605c407290070a990c367e385070b9e1ea422986ef13b50a967a48059061a2f04561812b00b23d243718fc713b6111c2298bf517da16ec27e82a50ba6323a186cf4900b20bec0538211041a369c2dd87cd176e33d421587fc82771e048ad41239e92016437185070246127c09d851b094a12c418682f707361f42186c1231d4a3d2402c85070dd60c344858105084d0c3628386eb25323a946cf830d0ace184c33188cf0209198e23a88b30209184e5dd847517250c3651f830d1465))) (q (q (ReplayFast.packedGroup 6 0x12fc8d787850e86016492c8b7684d301645bb850f09ee09a403080d7061203c403082d309aa199478483430c8e0b04191869119060cf2134c2f502cf01645bb90d11685016602c806102ce2cdc273804e82cf0164030831716861b7c14682651b3a3b1c289405980b22cdc27b830501ee227c44e82b720da0d0c7899177096a121c39c873b09ca1c9c7a682970d6a098c32384ed0a66009404f804e80b301645a1830102ce473c51483df063d016627b91bb16ea466c1948661113e22742fb85f116da10bc02791ed0f0a1d0c2f9833d05a215c489b8f2902de093c514826900b20b0c1728b4d198a15948c9439b87620eec25942a3854633d21ccc4c923390e5e1a38236834b35f40d28caa80b3129c02c43918f2619aa062c0c523e50e26910807486db03fc3614369a00600921b0c64f00050d1e05f8658863315fc28884370751070e2648ee32142452c0e1430d88721ca20cfcc2321022f5a0ccccdb08b104ee09d87ae832f13d42798024832b06540cc819714ed06660cc87d30256130c4ee8b0683332c3c57e8a0f1d322c420cbca7508ea2a020caca0d141e3d444ff418b833e065c65081a51aa106160cc8195030a062a0ccc195198606046644195999e06146fa40699f5e065202fc06900be042401182670565065e0cf8199032e32c2172c4bf01e61bd484c40cb80a202fc06542a595d60a9409042df9a8e09dc6a4414382861642164c4bf01850a960098490819714b406542a3850633aa147c6850f0509c66d58d9d051e35a2130c59905b5091e21a80c480b3466c02c40998132184211dc1b706c108be0f591ca8337027c0cd422185b218ba10fc0cd1001079625582a283a7150c2a441ad8dc206b20d8c33308a9066e87b839082eb0a0c305417186320b2209fc4031dbd039e0d880e682672d3434840c18192014406040d78612035a05dc0bb013604ca09dcf69118d04ce049867882471bac7c64111896e013a086c221045e18ca078c7af0a461ee206bc73906d23b047b484db09b24402068c14f029a13a446740c389ee135a046c3c517a10166199805880f70f145fb407780523742037ce550cba38da02cc66d02de02347ae4041940e2acc8408ade807f0f2c1a4401789fa005a003c0071f75005e1b384b90c9a41c423b40118c8e3ce2003c0590dce005c0038011007e447475e86dd02e23f1c2238132807f1b74008803f1cca00fc94e84230022005c373806f0dc601040918e9b02ea034403b811101ae01ec2dd80c281af2adc55e888115810106371806f007e4a742678011002e1b9c02c850700da446c1e083b300823a6c1cb40d197f62e645618bc10222388a03dcbbf0eae01d203bcbed04762ae2020c051070a3a94020822f04420304297853d120e17240b2406f807e4a7400880170dce1b8c037844105ee01843c0842310d201dc03d81111d36030e0e983e9054901ee0888bed0e663a6c5c8407795722adc1f48abc80df005c37382f700c2004437187810b9e00fc94e80590a0e118403b806d169e098494d8c851d1e0bbc0cd40119d5e1b740088893007d004637391b10dce005c3718011007e4a74225843b00de0bdc0308e9b0b7a10aa037cc0117c22fe45f984b908d20e2424080f0807f1b9c003801712c9004637391b10dce005c02c8007002211f44bd401180de280a003c03f0dba001c06b810d002e1b9c02c84cd01a211ac759807b0fe61fd44e889db09fa16ec39986b1135e00444e9407b8dc61b9c00b89d8800f035c371810d002e1b9c02c89d913a225ec003911b13a604ec36e89da80231994008807b200a030c084411189f6214a06bc10d00b2133406b8eb3098a01ec00886711f35035e36e80d1821a005c373839a8187030c1eb406f8ea2001a00bc03f0dba044409f80d100de005c02c81e5048a26243e5899900ee01ac06b8e531d361f7a0f2c0d70dce0344088813f00de005c74d9089067207942dd8d7f0f1236ba0f2c7c315a504fe06b805900de0e14068929d099e1b8c00b85070dd6048c03683b30082203406041238aaa0e12088c6e3002e27f206bc0a701a21b9c17d40d18dc60bdc06b85cf0dce01bc00b805901a226ac2f4929d084616f46c282611bee071c03b8e9b1aa63b146d382b705021c2c5cf8271175d034637180d701a201bc00b8ae718361234078ce9b00e9035e037929d242a0bdc371801713fa26ac027864d0e060b0415b89990ae226f2068c47d00df005c03780d10d8225c2068c0170dc627f428f897080df03440378059000e1d4400b80d7149a298c8418a0b0f7628f4072c7432401035e0378059000e3f1c1db84cd002e11fc42d40d18dc6005c0f2406f802e1b8c02c80070ea20e6417b82df0b9e17a42ed82f7223601443a886e700b23614130806f06564a141f140c78b7a17045684017802e00fe02c80d71f8d005e00b803f01a2141c02c86e70d7a133c063911b1d3646cc1a3833905f61af4375802d041207fc106809701ca125c08f903d13d603e433380230a5e150432981a081cb00b416c8c7a81a3005c063911b099e46cc371803f05ee447c068821f01e216f407287af1ed2445c30040d19d36005a063c0c7002e4a7402c86e3022211841db90f907660f0403680510dce1af401f84cf0a0e3a6c844833901a2047c81e86911d7e16cc3b940d1822e19dc33e84b3192a) (ReplayFast.packedGroup 6 0x3fc45498e81208a25d211dc0bd246a0adc19d80af01e243e41e285630c8e0bec8d780c30f0a1a5c3a1834305fa3a948308a950267193c074c6610af102ce17f826506861ce43a0872d1f4a0c7c7f740af815e03c4059806101d228bc50f86df026628747a8826514023eac3338d9c826703c451784e712bd03a605e84f701e212fc8d7877b1d5a3d348018059098e03a49098b4681d302f48d787791d82198436f80e90c8e4524061888f1122139434b8b530da6422c59682fd1d9e2a12074c6df0cc2142c263846b1f9e1a2c7dc835305aa08ec37d40b39f3e02be07880af135602cc05789750d52142c05782f500c2257c079927900b2131c81140b3816602bc4af832f0cc2414c4dd86a9017a12fc8d787850e861dec75690610a1a0bd403082c320060d2402c823d098e1c441c88260816704cc057c0af01d202f425f91af0f0a1d0c17a806101e20b0c1a182fd057a22b445580b315290af605e84bf235e1dec756900300b2131c1c882f500c21e143a182c3069208f41a182fd0a161aa433089bb0e2241848298261898e3e541e6867d0cf610ca074c0af01e20eda057c0af077203a474e82f500c202f433082bd143a48d425a84bd0d1e1a2c1308a22877303c415e8a2e81d302bc15e80e880070b4400142bd81e60bd4030927907c503a636d80e90c9a0f8a074ca2d017a19849208a27085e47b43bd8f4d2262027c51240af8c8e101c38883fb08160af433086db145a48bc2ea86611036206440b8647017a3e249208059144e3a443ca87a5085e1de43bd80ef01d2138434d869d07721d6c7568f4d015e02b4202903b21361aca15ec7110c8e02f425f80c321c20bf48308647017a0bd403084bf0186438417e80f30cc2414c7c482bc8817191c17a80bd09ee0184078850f145e1ba425f9207213203cc0618b3d0ef249e427290e11d82016417e812f0ca2193c12b80ab0359101e17a80f1017a1a5c7c780c3097e28ba1fdc64705ea02f427b806101e21c4405b8a2f097e481c84c80f30586030c59e87790f0a49e417284e521c21994760874300b2013417e812f06921254263864f072202ac11e81ad16fa3a0416881cc876f0edc51743d789ee47921dbc4cb1401018e269807300c50e7e7ba91ae81eb03d482b4133935603c61db8059098e47e41fd83d7076e01642638391026603c435e895f078a3c2c17a82d7215e436c93f839e87f702f425f869901850f5e09980bd00c2035c92c806107ae03c44af43d782660edc02c80bd075348341e2416781ae0c241a1413382ce25d4078c0bd07520fec030816701e228041eb813315050fee0b380f110860edc02c83fb233228021fdc16701e20edc02c82f5150a02f41d8c4bf098e1afc7ca40f1817a0ea407883b700b202f4879835f09ee2d2450f888f1b8d03c61db8059017a0bd4030830909ee03c426383b082cf02f41d4816687eb030c1f4c6472405059e1db805902ce026c04f83e91d3e394a1f4c167103a206405d416782ce0bec1fa816700c20fa41958ea5244a28721fac3e92512257a0b3c3e9076e01645828166810b421c028808487d302f41d4c4bf09ee46bc3bd8f4d07520edc1f1d20300b102ce04d80b287af0edc02c90f906be0f5c4218dc712e90f5e78082fa82670cec88b87c11e9a04cc40e88191402257c04d8f53016504ce05e84f7076e01641d483c48007000c89b8132876f18ac05e43a3896e13cc7f7877d1f5a0a2a1b8cf27018204f215ed27900b102f60038371152202f415e806107462dec18b8b450dbe198451588a11146420402c849510810e8e05e8a2b07462ce41b88a91057a018423a82f516890e8e05e837115220af403089a709ce0edc5bd437186e23c0418d82fa86e3269c04d89a71142228c0598b39099602f45158b7b08ea0cac5a240bd934e22844518371013e3a7c1c280fb1b8e2d9c5ae80ab017a01645b78407009a135408e437186e20e8c74d8b391522269c45088a305ea371c0308059060a0adc08a864d16f619847f88f31065a19542e78e7d0cfa39ba1b8ca9106e20bea147c28f03090f4e18080f7056e3d821e8c12b1f850dc616b8b451d363dfc59c866704ca1d5c5bd91090dbe058469642bd94560af41b890cf16890af619d812d057a2ce21b8c3710a1628ac07988a11146466c2fa927900b2131c1e6c7a71f290dc619d812d06e22dea15eca2b152203cc03082bd060a1c0402c83431e260f2e26383c18e76136c1ddc4e51e9a3c6a1b8c06106e2489459c43718d322a445158fe306e201621dbc37100b21e5c5154371898e28ac079837100c20c241618f130686136c39d8f4d07633e541d4c6471e110dc651582f506e10e8e04f89a686e32d141878699059a17bc3fe91031dea1c34131874d0f5e121c24787c90d8a480c3238f090d6613f45b390f3098e0e441b284e30dca2de41b885ff0bfa0e945ae439f869e0f7219ec42f0ada0d22194c4f70a010c7e26d84d905c5059e40e88190109016602c800716e501660b3805908162a3a0b3c059151e2d0c02784cb02ce28a45bb831f06a2018218fcb7702ce28a402c8a8f063611d459b4167809e0164547838501563a7c04f80bd16b600940cb842516d9016602c8b7702ce2cdc18f875716850c7e18f805916ee059c9128b3684d3356433e8d4882cf059c134831f85ea0182134c2691452)) (q (ReplayFast.packedGroup 6 0x4072159c14f0292043c13784f7057a051c15982230686131c39d83bb0f410af606b8f5f068605ee32382b50341051e0a382c3056e05ec41e42b38d52142c059853d0036100415983ef0e920f62159c5410a5e49d4241408781f6143423584c9078a43e4797811d010e19cc1cd429f8ca608ee36d823a84bf0f1402740a7814e01620f2c4f70262090c24486ba8167043c27b80b304be088c3f781e5115e0a7c4128b3b10960c1407b8f7704c244e446e429fa40e00e442584cb11dd0796059825f021e23a427b9127104a12fc7f787850e8607920a3c4f7003e003400d801506863ddc39d87410f42051c7a6920909ca1ad489c883c84bf01bc087850f032a1ba412f427182a6385212fc53d029a14bc17b80590b9601da0cac14d029e21d2059c25f021e065405984cb253e1f52059c25f00de043c27b850f0292053c3748271056e09940598dfd1eb60a1c696427184be043c0ca82710a2a207a138c25f01f64a242d687e8832b13dc25f82c308a20e7c05981850329097e0878149029e097c137c329056a0f5c32381a084bf0b74037872b0fb108ee0a4814f1ab2367413e8dd283cb0794111c2c3104a449c15b88ae83cb463402c809d0fdd074e0a5814f103e041c51d40b392ae02cc41e8b3b101902ce25f80b31196041c33291cd05fa3dcc406842f077e24e20cac2fd05fe42443f4417ba24e232a087c007021e05ec0ca885d0996200a0cac14d029e065443a88e0832b433c41a8f5109d50616336814b029e0cd408382b282f701bc481925d021f001c037890312a606540874161820e19948e6410f92a6043c11e806f1206058434c83410e721cec7b48f4d1ece074c0bd89250c8e382a0b0c2b702c22302087c06f021e001c4818953032a06140e9c09f1005061634c806f120624940c2811510aa0fa449f41858a820524006814b0a5e053c460817b05a21994329926b0cfa19fc340887f21e634dc0c28c671c6a0a7c1cd419586120c1c181885d11823c0447040bd829a05240a780bc82f713ac41a8fe3240624fa087c007021d058616191271069043e0378149029e138c0a4814b029e0584087867b034105860a4814b10fe074c374406f80de0d3c1ab82f9029a052c0b0870504650586037835506ae0be402c814d0292053c099c5dd1a4e09dc0f8406f82c20b540b0806f02660bd40a4814b039e0be402c8541029a0034297814f034249d42cc8fdb07f2027c69382650fdd05860b0806f051a04cc00382f900b2150429e814d029214bc0a7817b05ea21bc1328d270b9617441f8905b06b21abc16b825f032905ee0a582f900b2054c0a78149052101be0378161869605240a784e280df04cc0a4814b00de0584422817a83a7165c0e7417b829a0524006801b029621b411884ef0bda0614066871c80df04cc17c80590a7a14bc2e5806f02c30b3466d406f829a052403a85bd00dd04ce00782f900b2150429e8149003e003400d852f029e0d341a9817b026609542e580750b7a39ac73b82751c2904ce1a9814b029e09c204bc09700b103d639e8fad0e723da47608feb1fee3f32075c7390e823b047d291ad0269032e0078e0c815f391c71981ef1ced014604e8058803b092402c400f801e027c00e853b0a5a1724007809d015e003c04f8051003a150c065910f0dd2374205ec1f11a4e09fc6f24051862a003a00ec449001f003c00e805101d62012007c01d001e02bc07a87f5017a074c3ed40f5901e007400780af00a214fc2a1852d0db61d242f086a925260bf43fa87f122ce473c3f682230fb502f625f8309241243843e386c50baa106436a842301560f2428c401d803a003e00787d6803b001c05e801d1016201425f80a70ff203d4852804f0ef63d342dd813281eb12fc05787f51d221df47d6828b01ea1f6c30287ec82670d7c24186470d6502f626887f7101620140ce877b1d5a131c801804e803b16fc057800f000e007441589011e76241200ec5bf015e016400e800f000e013c3eb880509e612ec1618fb31fdd02be17a80510a121bac926805080c30bdc02c400f801e029c29d852d00c20d8c23680510a1202bc2e584f10c6e13548d9805905ea0bc43748076815f014400780a70a121bac028924d05f500866f48df304fe342200ec80b04861fd2007c35f21f214fc29686530a7e014428490f1004209bc05e801d001e02a41b1853b08da14d410682f71dfe082405781a109e2444c16c81e5022e08cc36581850fb903c6326818e817b007400780a900a217dc057c2f700a21424375406180a210f42f6841880b304cc03082f5015e03c416b82bd017a01641e2866f160a49fc857834f0dbe0f745a38b3d06162a5205ec2bd0266018405782d705ea03c405e84b71f7e19348a48f7f168e199c88486df02c104ce19d900f017a08ec02c8e910ef63ab4326903b06ca3d343598133015e0c7c04f8e9b16660f848c2864916610c7e099899b057b3a6c057423b86760bec05782bd065a08ea15ec0af21f20d7c07888ab1b8e26aa11dc6610d5243e41af83c520a641847c44133817a0adc11d84b5091212dc02c80af078a191c19d80f1017a0bec27b826102661434752832f05d622ac8cc902284c30c1482f4133815e0f1487c856301e22a54421813284770adc05780f1017a48d411d80591d223ddc3c282fd0e863a941a48a85152a) (ReplayFast.packedGroup 6 0x19a0c3c00f0f4d061600787988307003c7d1417b801e1512011c00f004505d686c8ede82c30b5c007800d15f1057e00386e8829f0fe42e740e9801a03a20a5c14b029e0a040d3414f9b520a1c6a4414d829a057c16f414d99e633d413a8cea82970a8c68141498aba492a09fc413046d04ce26a86908227044c08bc2f50405044e577811705f2044c3d682f900b204cc6a28d7d02ea0a04692413385f2016409981ed027e05d4718413f83da0a040ba8d1a82670be402c8d4919d60a1438441138b4a14a4577807d07f20fc408b82f90a56016417a927521b2044c0d0411785f2045c12690a8822f0be42958117243a0d5c301411780fa0fe4879411386d613c2073c35505b501f607382f900b200a403e82f9022614a476b411385ea3bfa087c27f1b51002617c800881cf45946e882f900fa3b6407340d98a7249d205ec0bd01b2396c13f8e7481cf0d548b28da722ca458c06dc28519fd036605e828504ee39a205ecd3d1a5209e469740a985f20bd4037407d85ea007e00f80db06a60d5c03e927f0c0501f606d801f05f201f412e903106ae0d4c06c407d81b60d5c1a9834d05f2016405e815300fa007c07380a900160366575860281530be405480d901aa179a073c11b06da05e407340d98152035480540a986ae0d4c8b2800705f20164014915b142e284c50c8e8901b2327405440db85f2016403e91650d7102f68b280bd1aa503461428de481530dac0548e8f003235ea05ec2f900fa00a402c407d803e0dac8b282f900b23bfc29c89830016453403782531de1007e8b2801f00fa02f41ab84e2817b0be4099805880fb0be402c83530d71007e03e801f05f20d4c8b280591de23bfc29482f924d601ba00fc2f900b2459406880bd0432085c3788007003d034617c80d101b6043c13b8c6f00dd043e635806e81b70be461a806e81a331c46368277186d02f631d861880fb0be403e85210dfe01ba03ec2f900b2459403e81a106aa37840c38e4080fb0d4c1ab84ac803f094c89d8421003e167a004c24d001101be37880890c3d007e0ef89ed003e10bc4f2401f93da278200dc13f1df900560148dbe801b01bc00d8015109e043c0068829097e13dc8d7801f0ef603b47a688ff098e3e54323914901a23c24485401f897e46bc3bc877d1ed23eb400f85771165007e0a5814f0cca0614083890b055e473415a82fd0e62044a00ac01b00de0034414810f00fa03cc38088ff098e3e5432384bf09ee4524467801f1166412c48580150579007e27b90990ef63d3432384bf2292233c00f867d1d3a47cc485401f897e007a03ec4bf0292053c15a82b9034222cc323801f99b6005617e90e101850036037801b0fe6027c0068541029214bc0a781a10cbe447c329400d801a02f400d806f04ae1fca006c10f00de006c48380bd05b2135429e800d0a5e01f400a86850cfe007c32688ff098a3e8447b85c9076a3a2200ac06f021e006c16c80bd002a01f448388730292052c06d82e111f610bc06c86ec81b701bc00d87f280fb241c11e887309ee23cc88a85bd00b209243f94015821e01bc00d8907017a0b64439800d0a6e14bc00a811702c223cc2cd807d240610dc2bf80db11fe19347414117822e043c287806f0036241c05e82d909aa150429e852f0cfa19cc33f8653029a01cc93684c508c623dc2e48e88829b21cc006801511e601f421b857f01b63a1205ec01b00de0b64439810f09ee15040a4814b0a5e02f4483828f009a045c0a686730cfe194c6338837070e05ec47984bd063105ee03984c5076621340c1414d89ee05340bd864d078a23fa0bdc2d910e605240a5801f0d0a1e0c0b0c0730fe5053648382d910e60524006814b0a6e14bc00a88f30b3612f421b857f0a221e0c0c1877d009a01f47b892030b160eac47f88fb06ce10fc47b40bd80de043c00d92550296052416c8873029a213c37c84f70db619f448587570e66233c2db82f7017a01620a6c06f0036495408785410a5e021c75288ff0ca60bf4326801f0db6242c0a3c78d23e502ce15a8f04803f05240a790768037043c00f800d003600540a380b302f60bf40a68303244a06440b088491d4a207a0b0d12702c220420c8d2250d3213dc25f82c31fde030c3bd87850c8e3d343a19217069216dc11e80bd00b20bdc4258515115d053627b88651d4a20f425f8fef0ef63ab4801894707d205340a7914901860644477417b8166043c27b8149029e06540e9848702f612dc111894682f71a647ac817b1e39088e059814710ca021c41e41d389ee05240a5814f1fde1aec3c2823d0e860d0c15a82c10342138c323867b1eb2073c4444195897e0b0c6c340b3828e043c27b80b30a8214bc11d81950d3e1e94111818503a6021c14f41d384de0ad416182b703a509be1a1839f0e72122424384bf0e4e3a5440f42238292053c42c84c70db63e543f084e2832b051c11181951095088e08780b3028e08ec0a6814f09d2088c7bb834311ba1d040438fa523fa209211dc2fd057a08ec2d0884a84770bfc2d083df108d051e059810f0a820524297814f04de0acc329823b028d0af60a6814f0aad051e0a4814f05920af40a342c9829a053c17e8309128e23bc0c887a48567053c0a4810f04de053415982fd06120c1416a88ef11960bcc34b84c7224e3e5441e864705910b5605986db0cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c18280f7056e0c8c912917918310ca6003922506460adc07b831d14de1c0461284c7060a48f41e0845c86470c7c18cc33b06310c7e07b8305000e04c4041431d860a003418e80cb067600348cc82b7000e08bc5908153047e0c6404185bd1fa21cec38f81f8845f193419d8871000e3fc4041822f1ff50c7615b8305000e0c7408a864d208a170c59481530646095c0ad831f1be50c8e0038ffb01050c7e04f8c69000e306400d85c11be10c760069199060a001c6128fb70f921d0c19f80cb16410c66158922a86171b6c2c34235846a0ba411c4223813638d20eac4fb1e110626323822282c744e402741078ac2041a017c5650cfa19ec0ea802f02c502ee00680ba81c702ac0d6401f81c6281c00f84cb14e103f600f8a7101c6281c265896e81c725bc04f80fd01060624416878704ca29a426391f9003e29c407e808301c6099453488710cc220e43a78dce84cb3a44326918e831301444b740fd803e497453840e39e92020c27b8189149603f40718075003e29c41e886470c9a1b7c3308f0514d1062600f831714e103f6071807506160b7400f8a710dbe09941a5864081c725bc00f84e714e1007e07e8a590ea6007c31580e281fb01f404f896e803f038c00f8a6901fa4a2456f40fd89aa0c6407e81888633143c35e8bf90dd24834191401f9d36143c35e801f14b21ba433280b30a2a281a059cf5f01ae0c2432380b30685007e17a896f00b2131c17b809f003d0c565df8bd30746292a17dc3431eee035c61341eb83d60dba037c1eb00dd07a60f581e8829f07ac0a742f983d61e3a00dc1eb00350bde0f5839080b30be402c42f383d614c2080c1eb02010b7e0f5866e80ff01fc02c42d783d61aaa16ac1eb0bf108760f5821c859f07ac93742cb83d63bf202ac1eb00a9086e0f5821a859307ac87a42bd83d63b9215dc1eb1dad0ae60f587fe856307ac7c742af83d616c2101c20300b10ab60f5907a855707ac3d641a7834e0162149c1eb225d09b60f590a884b707ac811425983d63b2a125c1eb0de1083e107805882af055c02c416383d6058a108c21100b10836106805883ff07fc02c4207840e0162104c20900b1028e05180588403080402c41fb83f601620f1c1e300b105760f5815c83c3096c02c419f84b201620b0c24b00b1048e0f585d0820f07ac2e54005800a3c22071c007010727e4041809f00f9027604e807501063c2c611864d09f6038c5eb831b15c6041c614830f025603fc37b837a820f020c04e8075063a078416540e385ea020a04ec9f9010625340b08a6d05ea01f45eb81510572308c85d8ae306b60de461486df06420922041c0e31852027402c810700ea0a4c17b8bd704ca048c57183370105048e0838075013a016417b8f5117ad041e04e805904da038c614894d05ba048c571929f020e29b40cf81438666131c8798f950ac606c432781428247038c61483330d3e2ff44a683010256433c5368edd06ee2c9c13182c105c61cbc396873b0f5e0d040d1812308dd0a4e04e805917fa0bfc136c2f717ad06e6060827481c71af404e805917fa253417b8bd70dd20c0c0718a6d04da326464b8ea515c63e2c03a80ff055a19941698ea1233243e41588b9707320ebc0dc426d93f2038c536809d00b20bdc35e826d1d360ce2136c0e3167629b2071cbfd013a016417b8bd7219e11d457180750662027402c82f717ae2ff4867826d15c5027604e8293055e0aac6148bfd1296253c18480e314da04a41a184db09ca1cec7a682b3800a1ad2071cbfd055630a418482af013a038c11782d305660c943748e7085672e945eb40e3813a0b3c07f82ab185219942b880e321bd0abe1558c29013a2ff415a82c3058229b45938665251203fc75490df15c6038e0718bd6855702745fe82af05560b0c160913f14d90abe04e829385262b8a155c1eb013a3e3c8c485f50a1625341558a6d01e61c0461182a3898e0a8a155c1eb1dba0b4c1ce87911a910a4e15589f8813b21c404e8ae3065609b684889f8813b01d40f58bfd129a027453682fb244a41646148c230453198428585cd098e0a8c917409d93f2027404f8c16813b253404e8123a332308a04ec07517fa25340658b27057608bc1ed830503d619543f1403781fa00344ec919901fa276404f80fd17f219340038bfd13b22fac0c78be100e61354822865f023a027458b867d0d0a01642e790970f02054c01b8e1281fb1b7c17a800d21da03f407c84ab05ae046c016812300f906060c081c3800e4a7c374418183022b040b08986830308a494f88610302032c4c3418184524a7c53f92a11d362b8c430866103022b7c1e281c3047619f4327922f04da05320c0c0750576193425b82af15663ac417f81a30f5e1ed43dd87270e461d0c149828903020d02157d24105ee2b6402c823f1f66429c4c3809f15a108a619d815e836f49443a34063845206dc318400f801e018a151c00f0799000e00780028333003c0cc4143801e050a02fc00f00bd02ee00780ba853f003c2b9428f801e1a2213ac00f0cf106b600781ac84df003c1ea4127801e049a12ec00f1f51094e007841a8493003c27f41b1801e06c20dec00f037908ee0078f888447003c2764203801e45aa0f0c00f0b55077e00791b883a7003c80341a7801e0782084c00f021106460078b4c820b003c0824067801e) (ReplayFast.packedGroup 6 0x184003806301060b0c8c6873b1e9a018400380832432480a031c01f01660b0c0b384f723fa0b943c2804d0e861fec11e80d300c603ac161833b000e0184163918d16560b443a284c7043a0732031c0d3016647f43c287430ff608f43bd8f4d058613dc172804d02ce007c07184c700c23e5417b82c70c8e2c1c359859703ae16dc0f981d10cfa018c32b40e3816647f43c287430ff608f43bd8f4d0ef23b0427b807f05fa03cc26390f31f2a158c323864f0d6a1394071812e81a702cc03f82fd08ce142c00680d281d701d4121806081a717d415140b3898e007c03082f72406191c7af80b3147a199406980eb0d6600a417482ed0ed2286c0a982c104d103ae00f86471ebe28f43dc87bb1f4a1d0c8d784bd14ba165491c8a1b01d30b4415c40d38676001c07e86e91f3a1c0c3dc82b505823e943498a1b033a166452e40b3a406194432780e880cf3b7c2af8122808f018436d91bb030d007602380d300ce007405980fd148616ec21a91ed0ef63d3428e86a1226102ce03f84bf0676007c096800d23fa1e143a180b301d6160c03a84c721e63e5432385630c9e030c34b81de81d70bf400f833b001a18e42dd87c517062c2c0a182d1098e040c8a78f28816747f43bd8f4d07d21aca00ec06701a60cec4388047003e0c540cb80b305860e8c03f909902ce2f545c3802505fa1de43bd8785009e16ec3ad8f4d0e86007492486b30c72138434b8647161a471c73985c5178502ce5218a470b760992033c0d3008e007c1ed8067146203f441184f70166291c31584b71d221e941328fbf0c9a29343bc877b09c21a5c34e869b0b7203bc3ad8ead231211dc2ea85f7148a425420b838b080902ce033801f146203ac00f8a310676034c3328047000e1ba40598a4c81d7131c0068333011a03ac8c4406781a60cec023801f025a003403f82fd00ce160c03a8315011a0de4901864f03bd019e16184bf00fe059c1d180f3067621c400f84f723fa0b943c2804d0e8618e43fd82fd001a019c5ea8b87009e2c3416891b723be040c0ab8347034d019e3bd8f4d0ef23b0400684c506f243cc90183650c8e193c7d880c30d66139427086970c12181c09780ab00ce2e040ef8bc480cf1df47b887790eb60bf420b83a5070e019c81a8bb924d22e12033c64f06f203dc04f8067139903de11d8bb881a7011c0038a4901e60b0c93c8bd101a604a41e5834281a70cec00380f324f22f44041801f1712003417e916d098e034c93480eb84763e52069c66d000e1a5c352808d179213f42dd86b70f761d0c31c83c7161d023635386a50cda00341bc81990362480a023c0470676001c069916d0119034e02380eb067621c4096800d01a60c243b89089097e03cc1d1816123fa2f543bc84c71d8243cc7ca86470ac6193c06186fd09ca04bc0558239046e05e40f1817a81a7007c19d800700fe034c51840eb825a0cec00382fd0672023403f80d3949a059c7af862b0582191c5238745141d02360038bd911be238c43b8a48808f0cec43883df008d01fe25f80f3058641aa023c6db003e0cec0038b891462011c1d18b86808f00343308f830d4a06143538007098e125482381830bc20b6c0b9829f00fe067c101838f072618d4100820f01a6117a00fc01f011a011c15b80f7060a003491a8f13068612d424384db0e721c9c14b82630311007e1e9808d003e018415b80f7060a481c7bb8f1309b6098432380eb14960f145e940eb803e0f4c046806101ee0adc1828f1309b6481c7bb92350686098432387411f4a145c21184bd001a02dc075874b047d03ae8cc819b178502de12f8962811b3d440468047003e018415b80f7051a0cec006800714921c043308bd1098e02dc07580830db648447c1875f03c2193c0c181850bc20774101863505b60804107817301a7034c0e840eb816e001c00f8061011a292415b80f7060a04a426d91770b76027c5e440b7800e007c03089c8811b0adc07b83051ec2007c03082b701ee0c140038f1309b60984323864d0119011e912801f00c2001c1f3801f00c20adc07b83051ec2481c526801f00c20adc07b83051ec23ddc7898bd509b644e4130401f8442007c00682df233203ac330850b09aa09bc15b80f7060a0a347f880b7065a173406592411b3e316408c80471e260d0c7bb8685195a358c26d87411b5a3e940c98517164610bc58f40eb8442007c0069199056e09bc0b380f7060a48d41a18f77097a302c09880eb00e63f2c17d401f84de481c00f82b704de059c11080f7060a45e404f8a62803f0ac4110826f056e03dc182828d067648d427b813104c212d400f864724210ac6903826e830f131c006850b0562410490885e5030d0b7e19d8870847f481c523418983120982110c23f04de088422e84e509b603dc15b82610f4a058a11fc26f047e0cec158922b04de0c1407b8131240e25ba110c26f0486088411f82b701ee0c149038f6112c63fc407e423f856e481c0b3897084430c6411f823d04de0adc182923502ce3ddc25e8999009e277c16f82208633090c11f82b7060a0cec18c899705b221c41968d9e84df0cec137887101ee0c1400381311fe2020a137c26f000e1d92137c31f04ae0c8c18e833b10e20adc07b800d000e48945378701184a131c17b83290b86165c7ca90f30c9e194437e832f07e609bc33e90d2865f)) (q (ReplayFast.packedGroup 6 0xb2c10840f781f604e4066811c8097012c01140f592c204544b840f383824a8a077c665026503ae17882ae81d3468c77940e385b204ca070cb0908f62c4a069c0d312e5008601080e11a3e09f469240e184f61c1a06bc12521d6340a069c005131d033e0038a55147e160452b40c1896611c406040cb85360a6411940c7850e33ea034c4f300d102d603180b5000a2c4c2c08b08816b29ec2c08a76816729ec53b908113fd02b627c8d58813b001c4e4896d137211d44fd4047808e2762048c97d086e261a03fc007008e001404a842f1301018e0038a7d000a2c52023c9d7085e274a01fc007008e018c0158429007d018e817842f17c9011e041902f17d500fe0038ad7000a2fc2015c007159e00145f4401d803a033c0238353041200a410a809f027a095c01f401d841200a4019804706a6084c10b87e50bf6085410c815b047a018c04e82dd05e20bb403f80b3043602446a08d4b19d6355400e8d471a9a0a44670814501c216742b7871f06ba00ac01e873b02da1c4c38a87170aa61cd439b85df015a0c4c91c8972812300cc0ad8209005208540238353013a0bb403f82f1016613c410982170fca17ec10c8153016a09ec6768d0119be16743b6840919f60ff41f58090816b054c0148213042e1f942fd8ce71b32357c2ce876d1b2607ac943409d82b60274037836b0167310c618827b18a502766238c5b02a64312023c209005200cc0ad8046806709340194095800e261400289d6806708240148219042a00cc0dd82d100be21c4128846700e901fe6238c3304f6315203ac0070dd2012202fc2ed05a900ce104802900be00cc023c213008d00ce10a8089043208240038e2d00660a4c346825108ce1ba2031c217042a04f202fc1c903660afc023c2090052052c0a6863f05da0b541b5821522ae12a4037403f8f020014063401f850a1ec2002c01f000a04ac180869f09ee1b3a00fc005219e001c00f803f12d9007e00f80071d3626e401fc00505ba011a017c62102bd00760fc81f503b200a2002c03f003e001402f801d000e01840318bb322fa1a6400f8075001a001c01792391606032c4dc4075800e191c32683c51755018e00e86a9003e001c02f8061000a003403182fd061602744dc919901962eac2e3877680c7007c003805f003a018400289b9003e0034003919901962eac2e3822e80bf007400f805f0d52018c915807480c7017c330801d0d520184002801f001a16f40f2826505fa1b642ea80a124862ea411d83c480bf007400f8061000a017c4de800d23322ebc13285c1013e2e9a02fc01f001a035c3158f5f2472191c1e2804f01962c0200ec33b0e56017c002801f003a3b744d6401d931a007402f8005003e0b044d680ff0cca05ac4e582450be60cf43a089c51f4a3a440ce804f071a270202fc05f003e00fc5c6405f803a001402383a90c39011e19d872a807f3a6c002402f8e721cec7608f691e9a3cdc22d401d800e001400f8e9b1711001600f801d000a00fc030804700be0b0c03f816705fa00bc5d791fd0d521e141858743231a01d2017c03f00be0b0c0b3804700c2003427b91fd05ca1e1402687430ff60b1c8c6823d00c6466c74e866d0db617c4591800302de0b4401781cc80c72c942f58c2680bf011c030803f003e28dc02f8a6b0612035c7af81e50c96191c07e92051429017e332919b1d3a1b6c2ea80fd01424904532404780c200fc00f8e9107461dec7a6862b008e28f47f88388808f00fc0308e910f0a1d0c91c862b0ef63d341d1922101fa46ec50d859701d2481201fc0b3000e018405a8a6700c6011c8cd85f10baa0b0c00680070cca46ec9208083183a090c2de8703231a00fc323873b0e7e10b4001871f1d5a3d343cf8c071642054c2148369009e0c9404a805e80c70c24031405f889e1344332800d000e466c8dd85d5010616f47ce81f70c1a191c0ec857d0d22155c14d826700be0dca05ac0610166001c05a864d09f6034c1848f091e721ebc3dd8ec1244e1d0c2ea864b142e124c003813101060a9c09a40d3800e018405a864d0166003402380d323363a7433680830baa17c412185bd24421c0c3db82b5058225b43cf8a170c1a05bc12780030afa00bc0e740b58166001c07982c3051603b425d8fad1faa1cf4121834301060c248dd80468167007c0038a3910622eaa031c007058604a41a184db09ca1cec07a8f4d01da250449e82b2808f001c53788311849001600e804705fa0c2400280b300c6001c8dd80b504ae27ea05ac361000e46ec263800d13f6027c05a822306ea06b205ac09b0169034e8dd8a6e808f007402380d2816b02d41a3810923c1034e0038063016600148dd8a6f00c2131c17b80d309b6038c2ad873881c7001c1a19239068a0ad450b823d2415034e0038063016600148dd8a6f0d32018490186470d6a3ce43d787bb09263b049138743026a175491c80ab233e285a023c4c705860d0c39d8f4d0252139426d8f1a800b02cc031801f0676001c51c88c3117e137406981290686136c39d80471e9a00145d940d3800e0cec7f888148167018c00f833b001a001c04180b3147203cc030813105fa205423385cd0a160a8a059c00d0166466c11d92028167018400380630166131c17b80830b7a0cec53786e90612034c32384830e8a053c1388a1681a7090c7438f9c8167) (ReplayFast.packedGroup 6 0xb4c077410f9b9209fc6ca41019b1a043c67a40f581be36ea071c2ed023101c603880f501c5036606c81011cd209ec69e4101850e09f469440d99c26343c13f8df8803f007c6e740d1884e00148648a76805f19ec34280d1005e08340d040d18cf6072c0178685034100be33d802f06aa0bd41b580d10232044403740d1805e03641ab835500b219ec0e580d081bb295c0028a048173001c5de908117ed00be342802f0cf6052a02bc11f01fe199a017c20d005e1a1433a86830cf621c417682e708ce015c05c810101a102e6017887105920b9c233805705da1a1433d80b8805f001c06e802e81731b5c01480b8805f00bc33d800702560bb403086e90d0a163c2cb815d01a104ae33d8685029621c41064113858a0b0451f8a5b0ffa280a088c111192231e41408c3c8223044414182871871044661b828518e1037631486e881a3177406881f081b30d543108112817f0cb437440b99b9e0a0c6a9408b800a3dcc4ff405d88220ecc22f405b90e20bb435c403b9b1637446e58d69007632da021c21105f20bcc21180d915de022c04c800d00ba02e406e90d70086016c30a8617046206f419282db07c9022e04580930b4e2bbc00681d308e202fc00d84f105de035a05fc00d0116024c2d3809b04222bbc17c8499095612a412980bf0c2e42b437e40bf85de026c17382ed013200341cb847121b213c2045c099042200342f68695083e02fc04d808b095e0e5411a82f904a60a54617410b81321f9207ac6770939011e003804701ea20bc02740f581ea26fc05587f3045103d64d7804700a6275c0a883b1009d011e4d78047137e02144eb84f701560f4494f897a808f018426a80ab0cc2021407a89d91f3a1ee47d280ab0d52275c285825b009e12dc28c9241008d03d67f880aa811f028c047887081cb435c03c40b7962a02dc323864d24062c4a062c51510d20b6a061ce9b172902de0628b18815700444ed40a18022262204cc0a102c202640a9801d1aa618946ac40a184a2056a04ec007002227ea04cc09904ae094400885a11331026612b825504a2034a046c011133101f66ee8e1103263302029c05312ca00444b8807d0b4200144ad407d80fa258407e805312ca001c4b6801112e2198404689630d3e0bfc62e8ec11b7a256c0858969085e47b40728784811b03f40298965000e25b400889710cc20cb4046407d81fa014c4b2800712da00444b88661066601f44b1808d80c2119c92085d5014225a203ec05312ca00444b8800712da03f42b589670d3e0b7419986610f4a013c04686d9235217544b480a1014d014e029801112e20c5c4b1801112e20c8402c87d50cc21b7c926905b049225a407e8273092a0442029cf4912d900e632681d48023014c055801105ea02744b280051e02256a008c05305ea02ac008803912c218ac34c807d009d00e60558039013a259201cc01101561af401c80f509ee02647ad40ab816e014c03082f5002202148f987bb0e8602ac19392390ae2034a055c011010a02dc27b8f5b0156014c4348976816f02ac02982f5002225ec1938ea5010a26bc17e81468157014c17a8011000a02148f987af1d363da47db89ae810b191c326825e80a700442818053016e1a8c042830f0256269427b91cf12c204c43d787b91d823da47d283ad0d8a124c243848b0baa04dc28c876f01560ffc21183cf083a26d2042c053018604cc4b08977016e0044006879706a2013c04289ae826700440618053016e13dc09887b91f4a25dc75282fd0f5e3da41d68487070a3d0443880c9136a429c05389b2818702dc7ee87c11e9a269426d8f810346026205bc0c312c602dc0998978816f014c4d68311016d04ce75282fd016f030c02989ad002240e43e08f4d23e6191c32680b68187014c4d68011001a00e474c89bf12f21e5c042804e80a7014c74d8963013b1a6400884bf0f2e030c04cc3e9009d014e28a8053002213dc04c809d169225ea04ec6a3002200141a8895b0f4a058c7ac405380221a6404e804f1e16014c4b1807d897e0fd2029c011098e0b3478584f7063604cc25f8b4900fa1b94834852512fa02044b9805319a501f602c807d130e044c2de82730702260418680908267004427b831b1692256a04ec6990f4a004600386990022027402787970c9a07544b687af0e5a3da409989c910e23f744dc831b01fe2614187812b0dee0b8a099c09d009e001c17a89d7012a045478089b8813b00440038699001a027417a89d7012a3c044dc91170f823d3439289e5014a0cac1b8409d8022001c04e896d139221c423a89b9098e0bdc16692030c9e04cc4ca82c5183d04ce332801102e221c204ec0070022132404e82f51e7e27244c287571e1626e204ec4c9012a21c42868ea505d6096a008c0070d7a016403089d713920c0c09989b9013a196c08a89a5009e136c00883c48267016428a809482633e040d18162824738b4103403b8076048a011c0970045036606c805904aa20b206cc11700b20364577840302ea040a06cc0d915de0d5405640d980fa04c420181030aba036476f901b09523dba098caef029504be3728112825b1efc03c404b894a1284238804a825300a46e240198032002c40941258aba0fe41504123831a151a037c06f03fd036629480d88037006c10840f381e60b5a08cc1e903f5042615582108207))) (q (q (ReplayFast.packedGroup 6 0x8c411c82ed0b5d001653f8005162d001e0018025006a003c073867d004a001c37480030056056c35c86170196035a015c0250cfa21c4176815b01ad009600386e900060044007802f00a200947718039007a039c33b802b031602040188079252205dc633839b189210c4627402b80c2480c015403d9dc6052a01cc0251dc6003c003801104221ba4001800d005e19f42b1927100c60184068802b0c9e1bf43198423011602da012c00f000e00443748003005e018401e867d0ce200946d2803924e220fc0d2402580c2009401cd0f300550096030927105820b1401c803f004a295423d8a3e807b07fc0078061000e1ba4241802f0022000c015800f000e01443748003005e028c106818b01ca186c1e1403984ee044a015c0d1016600145088b13007200aa01ac8711db600ce0a5814d05da016c86c8125003500ae076800500d202e2012c00701b9005e07e8017000a010200ecd77050e33ba00acdc1018e353a001c2090132001c3748871004a119c2f882250cc2490410c86a9202a0034015810b003a05fc00a80550416000c1f890ee802b004443886a90a1600bc0948c5f19d235940aa821b0d9200f46dc84df0a96005403f816880570894049809f0136035402586c8804b21c41738025005600748aa867d01b100ae76d8e2d037600cc05e402590e2001c31280be802300440158871018a004433e8677004a00ac438832b21221434006802f1e0e0dfc78a810506e212942578035008e185c02682f105da089c322857b024e1c6a026c871065642440068371013202942824047813218cc052822b0a0900d6257867d0cee026401780070c46186c0238233036a029401a909708bd011e00682f105da079c11386450af605ec0ac856906fa11340e8402b80a20044007802b0a2a039a015c211004a0264008800d005e001c0518097041a029c0dc837104ea11c4116810d0cee1a1c0e8805d051d004628a802b002202ec05540118056003c0088047005e013405d809c809b13dc25f91fd032a1dec3be878505fa3ab47d6874320061fec11e805322ce3cf4026806500c20b1c0339091009d019e26380bb05ee075c046406585fa00340828bd480a702ec4de401181760042023c0bb00a500e601c82c501722c4c07680e0807300e452d403f898e1d7484f8ee6807328fc35188710422033c52a8423034604ec319403787da019a015c6db004b001c374800d028202940474017977e42045fc400f806e00140178025008e005c0c084d5000a1934007802b007200fc3dc9221014d00fe7d28767200240ec03f809106ca1e8a01cc64d000a3a443bd8f4d2442068c8988061155900ae32684d5013e00ac0398fc9007e4684756842321b900ae25b84fb0c9a11cc015877b1d5a3d3481d9221034601842ba402b8a224294562400f8c9a001400380390f721d9c0078ac907c200ac04f8984801f00140068007001e261201cc0072442068c0308ab0802f009402386db00ca00140508005000e3a6c04f801715ca2b2c0788ad2802f13ec0028007022a00e45518a9b0f72005c7d28a9d215647bc54f40658db60014023802f0f360282023c1c309aa03dc434806c804b001c02386e9253e00140238181000e1ba4006802f00ca466456e84f700fa0094323867d0cbe2b1c810877b1e9a3e747c08061155d00960178005001a46640038add00fa13dc33080ef00e22a8453d82450106144428c8ac7004a01ea041c0050f0a1dfc3a1879f247a0bf417f8aaf21c60182012c005001a1214041923d05fa0bfc557806120a616f42ea860f0f3a1d6c0cd8f43089e0092041c4870912001439c873f0e4e1e7c74a8aaf00c248c48d5407d886e10bc563807b85c22b52032c047009e001c3748005030202541e28647000a0194381806112f215ac8a4897f097a46d44be4065800a0b0415b80d31dba25da023c04700ca021c027406d870a03ec752850d09aa0034017800710e2084408680c91f7a04748d8867708be017403680c080cb011c00286db0141011e36d84d5000a0034017800701ee466456e8ae109ee1a6439580611d362a841838f671eb61f24323874300e20cfc53d4037806e21c40288046807f40ec1b29026806f0034023919909aa03dc017800700c2019427b807b0dd200dc35485bd007e198426a9045013e2c4c4168153048244545ef8073023a425c12c8df1202a01f201fd2210f723e94800809f17ba0b8401f407b80ca018400680472332135407b802f0db63a6c041864d00f647cc89e809f17d9020e27b80f717f62af45c987330b82027c012407b8f721d9c3d78f690c9a40ec74d809f0f361ecc03d8fb717c6063c5f6407b971e063c5c84065801a011c8cc84d501ee001c55f8bf700ca2ffc01c87af1ed23edc061406580f6018426a804701ee00bc00386db010616f47ce87b50f6e1c8c39080651dee01c415a806302a6090414481f704c6076443a4065800e020c2de800d008e466433e81af00ca04241568e9b01d24552023c047000e275a03dc0070c8e193403d4047810a13dc02380ab0db600dc4e785170ef63d347ce86b31f0201842dd80a7176d011e088828d008d044608881190f723e947488e9b172246d45c9411982223a6c5c891b5172600e40d18b9916fe1b6c0309221006d0446023802f01de191c05586db006e16ec12386b281df) (ReplayFast.packedGroup 5 0x4b2008c0030b6a0014005800d1ab200246bc82db24fe071c030800f83da362a006c0030b6a0122005c0030b6a02b2004c1ff0012003400780990016000c00482e90432262c00882ed00e90046091800e80170024007835305da093415e814c801321c4007800906a6002c02f814c801f003c008800d10e10046716800f002221c2007c117001d00461768016801f000c04480eb05ea092c77f85290a72161415d805f001e30fc41d400f9dfe14a415d802101b207cc29086ff00dd003600682ed01ad003617682f10c8a0184007800d000616a42b0826d020e07f424d8012801f018417682f10c8a079c0ad800301e600340c8800f0d1a06ac00840138dfa09747e0817a801f06fc630400b8cca000c1098215055218b433440058036000c005912101fe0b4c7508665001e001426a800d0ec2466487c83bd00620a9451090368017003c002801b09aa004c93f82f500c2042c779800b22960bb400c81250d71004e93f8ef301f2004c17382ed001a4664925811d0a4e05f406a8014803700140ad80178006012200ac0cd04610046001803a801f00140ad8007800602b2002c4d500060b64002868d1f4e04840e28602800b0b6408d8003000a03cc16c84d5008a03a42714005a066003403580052252008a002c06105b2135402b400380060d54097800306aa0d5c02c80050296053435c8ef10c7e260c23880a8800b38b400780e300520042001c003000a001c716800f01c600a45778011803e1b5a007c101001e340c13b8d9a801f09e41428cf2800b000c1068003000a07040d5802f070638b400780e3002a2bbc0084015802a33f46768c9f01be33e200ac10f002a09fc6b380f5196900566548d5f01be3642008cd9719fe09fc6e7400f9c5a0e0c017802915de1ec409488511aca373c6dc81b70741001e1068003800e07fc0038061002a0dac10880050006029c00d86770cfa1a1c16883a7240609ac33385390c8600740018011001e00bc19c86cd002d007661684b309e2421420a813e8037001c001800500c20054017801a802f1b6c0b280168037052c597927e802b00740a640078006009400e8003004a001c6218c4710e20bb402d82ef1dde20b400d85050c46010c00a4025806621c2003c007003b19f406b4007800e07b443882ed0cfa0072003c0031a8a33c414082871afa19f46c4400582b6001c0018011005e00940158035029a08440538061012e0dac36481650db60012015c011004a001c001867d0cee035c90186db000a00ac030924100b61eac1fb807f002900ae0318871016a014405385a2804b003c0038003005e49c40c5867d01ce02c410f80d70536)) (q (ReplayFast.packedGroup 3 0x340a4921d0806040c61f863d1ddd0046001800d15de02b2007c0610006003c24183830159003e00782f500c20b3c879846b000600346328036801b0034030400f800601847168048801b000c004807680170164004800300ee2bbc00590ae800b000c0068005215d00360028009000608341028aef015e083457782051c5a00341428011001e06a2008c20d15de081471680db0019003e1068aef040a38b400682850012000c0f78d1c801b00240018e391d1607bc72b40058b6a001402c800b86a6002a002c00501aa16d4028800b8012000c6bc800f1ab100160018005001600346318c65005a004414e82d10d02) (ReplayFast.packedGroup 2 0x16003c106800f0412000c6ac80050012000c0008d78800b000c6c540018022003c0038211001a00140018cb70092469c93f828d053635a46e88551004e1c3c38c800103b50046006887100060834857400f90e2003600880611c5a003c00881af0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27251 : (runProg 6 (evenMask 217) (s27251,get4 s27251 0) p27251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1130 94),Z4922,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2012,Z5785,Z2012,Z2012⟩,⟨Z2844,Z7449,Z2844,Z2844⟩⟩,⟨⟨Z192,Z4296,Z192,Z192⟩,⟨(R u26 Z1321 26),Z5207,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6456,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u124 Z3094 124),Z7819,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,Z5357,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7185 u16 16) u74 74) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨Z990,(R Z4777 u8 8),Z990,Z990⟩,⟨Z1780,Z5654,Z1780,Z1780⟩,⟨(R Z2649 u60 60),(R (R Z7336 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1182 87),Z4956,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨Z2877,Z7526,Z2877,Z2877⟩⟩,⟨⟨(R u70 Z289 70),Z4350,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1393,Z5252,Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z615 u74 74),Z4627,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u87 Z1607 87),Z5403,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7228 u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3531⟩,⟨⟨Z1006,(R Z4805 u8 8),Z1006,Z1006⟩,⟨Z1853,Z5680,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R Z7355 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1214,Z5003,Z1214,Z1214⟩,⟨Z2080,(R (R Z6233 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u113 Z2934 113),(R Z7642 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4494,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1424 26),Z5273,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2251 43),Z6789,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z776 u77 77),Z4675,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5455,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨Z1029,(R Z4850 u8 8),Z1029,Z1029⟩,⟨Z1882,Z5716,Z1882,Z1882⟩,⟨(R u62 Z2754 62),(R (R Z7386 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3882⟩⟩,⟨⟨⟨Z175,Z4238,Z175,Z175⟩,⟨Z1253,Z5032,Z1253,Z1253⟩,⟨Z2098,(R (R Z6280 u16 16) u80 80),Z2098,Z2098⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7708,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,Z5302,Z1480,Z1480⟩,⟨(R u45 Z2309 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3299⟩,⟨⟨(R Z933 u90 90),(R Z4739 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5480,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨(R u87 Z1071 87),(R Z4876 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1960,Z5757,Z1960,Z1960⟩,⟨Z2815,Z7412,Z2815,Z2815⟩,(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4035 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u70 Z1135 70) 94),Z4936,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2020,Z5803,Z2020,Z2020⟩,⟨Z2856,Z7464,Z2856,Z2856⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4310,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5213,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u43 Z2214 43),(R Z6532 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3098 124),(R Z7839 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4576,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,Z5363,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7190 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3462⟩,⟨⟨Z994,(R Z4783 u8 8),Z994,Z994⟩,⟨(R u43 Z1789 43),Z5658,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),(R (R Z7341 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1187 87),Z4960,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2052,Z5865,Z2052,Z2052⟩,⟨Z2884,Z7568,Z2884,Z2884⟩⟩,⟨⟨(R u70 Z296 70),Z4356,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1407,Z5258,Z1407,Z1407⟩,⟨(R u107 Z2236 107),(R (R Z6768 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z633 45),Z4633,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1611,Z5411,Z1611,Z1611⟩,⟨(R u113 Z2507 113),(R Z7244 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩,⟨⟨Z1016,(R Z4809 u8 8),Z1016,Z1016⟩,⟨Z1862,Z5687,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1230 87),Z5007,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2085,(R (R Z6238 u16 16) u80 80),Z2085,Z2085⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7661,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u87 Z346 87),Z4500,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1444,Z5280,Z1444,Z1444⟩,⟨(R u107 Z2272 107),(R Z6805 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3239⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5464,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩,⟨⟨Z1033,(R Z4854 u8 8),Z1033,Z1033⟩,⟨Z1887,Z5727,Z1887,Z1887⟩,⟨(R Z2781 u126 126),(R (R Z7390 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3886⟩⟩,⟨⟨⟨Z180,Z4254,Z180,Z180⟩,⟨Z1293,Z5043,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6304,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7728,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u26 Z469 26),Z4538,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u94 Z1494 94),Z5315,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u109 Z2319 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z959 u23 23),(R Z4744 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1743,Z5484,Z1743,Z1743⟩,⟨Z2574,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2574,Z2574⟩,Z3716⟩,⟨⟨Z1093,(R Z4882 u8 8),Z1093,Z1093⟩,⟨(R Z1969 u6 6),Z5763,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2821,Z7423,Z2821,Z2821⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u70 Z1141 70) 94),Z4942,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R Z2865 u64 64),Z7479,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5217,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z6564,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z587 u16 16),Z4596,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1591,Z5372,Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R Z7200 u74 74),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3498⟩,⟨⟨Z998,(R Z4791 u8 8),Z998,Z998⟩,⟨(R u107 Z1819 107),Z5664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2668 124),(R (R Z7346 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1195 87),Z4991,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2060,(R (R (R Z6170 u16 16) u74 74) u80 80),Z2060,Z2060⟩,⟨Z2888,Z7595,Z2888,Z2888⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4472,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨(R u107 Z2240 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4648,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1615 87),Z5445,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),(R Z7255 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨Z1021,(R Z4840 u8 8),Z1021,Z1021⟩,⟨Z1867,Z5698,Z1867,Z1867⟩,⟨(R u113 Z2725 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3874⟩⟩,⟨⟨⟨Z156,Z4216,Z156,Z156⟩,⟨(R u87 Z1234 87),Z5013,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2089,(R (R Z6248 u16 16) u80 80),Z2089,Z2089⟩,⟨(R u124 Z2986 124),Z7678,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u70 Z383 70),Z4516,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u124 Z1448 124),Z5288,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6840,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3258⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨Z1658,Z5468,Z1658,Z1658⟩,⟨(R u49 Z2529 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩,⟨⟨Z1038,(R Z4860 u8 8),Z1038,Z1038⟩,⟨(R u45 Z1892 45),Z5738,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3930⟩⟩,⟨⟨⟨Z184,Z4272,Z184,Z184⟩,⟨(R Z1305 u90 90),Z5053,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6312,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3079 124),(R Z7747 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u94 Z1501 94),Z5319,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R (R Z7176 u16 16) u74 74) u80 80),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3325⟩,⟨⟨(R u87 Z968 87),(R Z4750 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1768,Z5493,Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨Z1102,(R Z4888 u8 8),Z1102,Z1102⟩,⟨(R u70 Z1979 70),Z5769,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u87 Z2828 87),Z7430,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1178 87),Z4948,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2043,Z5831,Z2043,Z2043⟩,⟨Z2870,Z7502,Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4340,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1387,Z5248,Z1387,Z1387⟩,⟨(R u107 Z2227 107),(R Z6628 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z611,Z4620,Z611,Z611⟩,⟨(R u87 Z1603 87),Z5381,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7223 u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3517⟩,⟨⟨Z1002,(R Z4798 u8 8),Z1002,Z1002⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u124 Z2674 124),(R (R Z7350 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4106,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1199 87),Z4997,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2076,(R Z6196 u74 74),Z2076,Z2076⟩,⟨Z2893,(R Z7632 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z332 87),Z4484,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1416 26),Z5269,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2244 43),Z6779,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4670,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1621,Z5449,Z1621,Z1621⟩,⟨(R u113 Z2515 113),(R Z7276 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z1025,(R Z4844 u8 8),Z1025,Z1025⟩,⟨Z1877,Z5710,Z1877,Z1877⟩,⟨(R u62 Z2745 62),(R (R Z7379 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3878⟩⟩,⟨⟨⟨Z165,Z4230,Z165,Z165⟩,⟨Z1240,Z5017,Z1240,Z1240⟩,⟨Z2094,(R (R Z6262 u16 16) u80 80),Z2094,Z2094⟩,⟨(R u43 Z3016 43),Z7689,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u70 Z395 70),Z4527,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u124 Z1459 124),Z5294,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2300 45),Z6863,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨Z925,Z4720,Z925,Z925⟩,⟨(R Z1676 u80 80),Z5474,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2551 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩,⟨⟨Z1042,(R Z4864 u8 8),Z1042,Z1042⟩,⟨Z1939,Z5746,Z1939,Z1939⟩,⟨Z2801,Z7405,Z2801,Z2801⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z188,Z4284,Z188,Z188⟩,⟨(R u26 Z1311 26),Z5198,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,Z6344,Z2177,Z2177⟩,⟨(R u124 Z3087 124),(R Z7768 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4560,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5323,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u45 Z2334 45),(R (R (R Z7181 u16 16) u74 74) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨(R u87 Z980 87),(R Z4773 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1774,Z5499,Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R Z4894 u8 8),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u70 Z1988 70),Z5775,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2834,Z7440,Z2834,Z2834⟩,(R Z4020 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4030 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1131 70),Z4927,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2015,Z5790,Z2015,Z2015⟩,⟨Z2847,Z7451,Z2847,Z2847⟩⟩,⟨⟨Z193,Z4297,Z193,Z193⟩,⟨(R u26 Z1322 26),Z5210,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6476,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u124 Z3095 124),Z7835,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4570,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,Z5358,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7186 u16 16) u74 74) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨Z991,(R Z4778 u8 8),Z991,Z991⟩,⟨Z1781,Z5655,Z1781,Z1781⟩,⟨(R Z2650 u60 60),(R (R Z7338 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4077,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1183 87),Z4957,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2049,Z5853,Z2049,Z2049⟩,⟨Z2880,(R Z7530 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4352,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u107 Z2233 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z616 u80 80),Z4628,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1608,Z5404,Z1608,Z1608⟩,⟨(R Z2486 u80 80),(R Z7234 u74 74),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3566⟩,⟨⟨Z1007,(R Z4806 u8 8),Z1007,Z1007⟩,⟨Z1856,Z5681,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,Z5004,Z1216,Z1216⟩,⟨Z2082,(R (R Z6234 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u113 Z2937 113),Z7647,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4495,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1425 26),Z5276,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2269 107),(R Z6792 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5458,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3619⟩,⟨⟨Z1030,(R Z4851 u8 8),Z1030,Z1030⟩,⟨Z1884,Z5719,Z1884,Z1884⟩,⟨Z2763,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2763,Z2763⟩,Z3883⟩⟩,⟨⟨⟨Z176,Z4240,Z176,Z176⟩,⟨Z1254,Z5035,Z1254,Z1254⟩,⟨Z2099,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2099,Z2099⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7710,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4535,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1489 u30 30),Z5303,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7054 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z934 u90 90),(R Z4740 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5481,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨(R u87 Z1072 87),(R Z4877 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1964,Z5760,Z1964,Z1964⟩,⟨(R u87 Z2817 87),Z7413,(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1136 94),Z4937,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2021,Z5806,Z2021,Z2021⟩,⟨(R Z2861 u64 64),(R Z7467 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4312,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5214,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2217 43),Z6540,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3099 124),(R Z7851 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z559,Z4586,Z559,Z559⟩,⟨Z1584,Z5365,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7191 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨Z995,(R Z4784 u8 8),Z995,Z995⟩,⟨(R u43 Z1801 43),Z5659,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u124 Z2662 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1190 87),Z4961,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z5972,Z2054,Z2054⟩,⟨Z2885,Z7576,Z2885,Z2885⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨(R u107 Z2237 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),Z4634,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),Z5414,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2508 113),(R Z7246 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨Z1017,(R Z4812 u8 8),Z1017,Z1017⟩,⟨Z1863,Z5693,Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4210,Z139,Z139⟩,⟨(R u87 Z1231 87),Z5008,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2086,(R (R Z6242 u16 16) u80 80),Z2086,Z2086⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7663,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z348,Z4510,Z348,Z348⟩,⟨Z1445,Z5284,Z1445,Z1445⟩,⟨(R u107 Z2273 107),Z6824,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3241⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4693,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1652 94),Z5465,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u49 Z2525 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨Z1034,(R Z4855 u8 8),Z1034,Z1034⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R Z2782 u126 126),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3906⟩⟩,⟨⟨⟨Z181,Z4256,Z181,Z181⟩,⟨(R Z1301 u90 90),Z5046,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6306,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7729 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z473 26),Z4539,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 Z1496 94),Z5316,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u109 Z2322 109),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨Z960,(R Z4745 u8 8),Z960,Z960⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩,⟨⟨Z1095,(R Z4883 u8 8),Z1095,Z1095⟩,⟨(R u70 Z1973 70),Z5764,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u87 Z2822 87),Z7424,(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R Z4003 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1175 87),Z4944,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2034,Z5824,Z2034,Z2034⟩,⟨(R Z2866 u64 64),Z7484,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4330,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1381,Z5218,Z1381,Z1381⟩,⟨(R u43 Z2224 43),Z6614,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1593 u23 23),Z5376,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R Z2457 u16 16),(R (R Z7201 u64 64) u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3500⟩,⟨⟨Z999,(R Z4793 u8 8),Z999,Z999⟩,⟨(R u107 Z1827 107),Z5666,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2669 124),(R (R Z7347 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4100,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1196 87),Z4992,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2061,(R (R (R Z6172 u16 16) u74 74) u80 80),Z2061,Z2061⟩,⟨Z2889,(R Z7596 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z328,Z4474,Z328,Z328⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨(R u107 Z2241 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R Z748 u16 16),Z4652,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1616 87),Z5446,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),(R (R Z7256 u64 64) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩,⟨⟨Z1022,(R Z4841 u8 8),Z1022,Z1022⟩,⟨Z1870,Z5701,Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩,⟨⟨⟨Z161,Z4220,Z161,Z161⟩,⟨(R u87 Z1235 87),Z5014,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2090,(R (R Z6250 u16 16) u80 80),Z2090,Z2090⟩,⟨(R (R Z2997 u90 90) u126 126),Z7683,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z386,Z4520,Z386,Z386⟩,⟨(R u124 Z1449 124),Z5291,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2277 107),(R Z6847 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3260⟩,⟨⟨(R u26 Z894 26),Z4706,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u94 Z1662 94),Z5469,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u49 Z2530 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩,⟨⟨Z1039,(R Z4861 u8 8),Z1039,Z1039⟩,⟨(R u109 Z1918 109),Z5739,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2786 u126 126),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3970⟩⟩,⟨⟨⟨Z185,Z4274,Z185,Z185⟩,⟨Z1306,Z5193,Z1306,Z1306⟩,⟨Z2155,Z6330,Z2155,Z2155⟩,⟨(R u124 Z3082 124),(R Z7762 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4554,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1518 u77 77),Z5320,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2330 45),(R (R (R Z7177 u16 16) u74 74) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨(R u87 Z969 87),(R Z4768 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1770,Z5494,Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩,⟨⟨Z1108,(R Z4889 u8 8),Z1108,Z1108⟩,⟨Z1981,Z5770,Z1981,Z1981⟩,⟨Z2830,Z7432,Z2830,Z2830⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1179 87),Z4951,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2044,Z5834,Z2044,Z2044⟩,⟨Z2874,Z7506,Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4344,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R Z6697 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4624,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1604,Z5391,Z1604,Z1604⟩,⟨Z2478,(R Z7225 u74 74),Z2478,Z2478⟩,Z3521⟩,⟨⟨Z1003,(R Z4801 u8 8),Z1003,Z1003⟩,⟨Z1840,Z5673,Z1840,Z1840⟩,⟨Z2677,(R (R Z7351 u16 16) u80 80),Z2677,Z2677⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1200 87),Z4998,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2077,(R Z6202 u74 74),Z2077,Z2077⟩,⟨Z2916,Z7633,Z2916,Z2916⟩⟩,⟨⟨(R u87 Z334 87),Z4488,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1418,Z5270,Z1418,Z1418⟩,⟨(R u43 Z2246 43),Z6781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4672,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1625,Z5450,Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R Z7279 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨Z1026,(R Z4845 u8 8),Z1026,Z1026⟩,⟨Z1878,Z5711,Z1878,Z1878⟩,⟨(R u62 Z2748 62),(R (R Z7381 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3879⟩⟩,⟨⟨⟨Z172,Z4232,Z172,Z172⟩,⟨Z1243,Z5020,Z1243,Z1243⟩,⟨Z2095,(R (R Z6264 u16 16) u80 80),Z2095,Z2095⟩,⟨(R u43 Z3018 43),Z7693,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z398,Z4528,Z398,Z398⟩,⟨(R Z1460 u90 90),Z5297,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2301 45),Z6869,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z930 u90 90),(R Z4734 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1678,Z5475,Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨(R Z1065 u23 23),(R Z4867 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨Z2804,Z7406,Z2804,Z2804⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z189,Z4288,Z189,Z189⟩,⟨(R u26 Z1315 26),Z5202,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(R Z6348 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3089 124),Z7812,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4562,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z5326,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7182 u16 16) u74 74) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3388⟩,⟨⟨Z982,(R Z4774 u8 8),Z982,Z982⟩,⟨Z1775,Z5502,Z1775,Z1775⟩,⟨Z2626,(R (R Z7332 u16 16) u80 80),Z2626,Z2626⟩,Z3759⟩,⟨⟨(R u94 Z1126 94),(R Z4897 u8 8),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R Z1990 u110 110),Z5778,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2840,Z7442,Z2840,Z2840⟩,(R Z4025 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1132 94),Z4932,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2017,Z5796,Z2017,Z2017⟩,⟨Z2852,(R Z7452 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z206 1),Z4299,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1323 26),Z5211,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2212 43),Z6478,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3096 124),(R Z7836 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z5359,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3439⟩,⟨⟨Z992,(R Z4779 u8 8),Z992,Z992⟩,⟨Z1782,Z5656,Z1782,Z1782⟩,⟨Z2651,(R (R Z7339 u16 16) u80 80),Z2651,Z2651⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1184 87),Z4958,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨Z2881,Z7552,Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4353,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨(R u107 Z2234 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4630,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u87 Z1609 87),Z5407,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2505 49),(R Z7236 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3569⟩,⟨⟨Z1008,(R Z4807 u8 8),Z1008,Z1008⟩,⟨Z1858,Z5683,Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,Z5005,Z1219,Z1219⟩,⟨Z2083,(R (R Z6235 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2942,Z7648,Z2942,Z2942⟩⟩,⟨⟨(R u87 Z343 87),Z4496,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1427 26),Z5277,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5459,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨Z1031,(R Z4852 u8 8),Z1031,Z1031⟩,⟨Z1885,Z5724,Z1885,Z1885⟩,⟨Z2772,(R (R Z7388 u16 16) u80 80),Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨Z178,Z4250,Z178,Z178⟩,⟨(R u26 Z1255 26),Z5036,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2100,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2100,Z2100⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7711 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4536,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1490 u30 30),Z5306,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7055 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3308 124)⟩,⟨⟨Z936,(R Z4741 u8 8),Z936,Z936⟩,⟨Z1731,Z5482,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3712⟩,⟨⟨(R u87 Z1082 87),(R Z4878 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1965 u6 6),Z5761,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2818,Z7421,Z2818,Z2818⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u70 Z1138 70) 94),Z4940,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2025,Z5813,Z2025,Z2025⟩,⟨(R Z2862 u64 64),Z7470,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4324,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5215,Z1360,Z1360⟩,⟨(R u43 Z2221 43),Z6552,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3100 124)⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨Z1585,Z5367,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7192 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨Z996,(R Z4788 u8 8),Z996,Z996⟩,⟨(R u107 Z1815 107),Z5662,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2663 124),(R (R Z7343 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4088,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1191 87),Z4962,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,Z5984,Z2055,Z2055⟩,⟨Z2886,Z7584,Z2886,Z2886⟩⟩,⟨⟨Z315,Z4368,Z315,Z315⟩,⟨Z1409,Z5260,Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z724,Z4635,Z724,Z724⟩,⟨(R u87 Z1613 87),Z5443,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2509 113),(R (R Z7247 u64 64) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨Z1018,(R Z4838 u8 8),Z1018,Z1018⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨(R u87 Z1232 87),Z5011,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2087,(R (R Z6244 u16 16) u80 80),Z2087,Z2087⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7666 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u70 Z380 70),Z4512,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u124 Z1446 124),Z5286,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6825,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4694,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1653 94),Z5466,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u49 Z2527 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3652⟩,⟨⟨Z1036,(R Z4858 u8 8),Z1036,Z1036⟩,⟨Z1889,Z5732,Z1889,Z1889⟩,⟨Z2783,(R (R Z7392 u16 16) u80 80),Z2783,Z2783⟩,Z3910⟩⟩,⟨⟨⟨Z182,Z4266,Z182,Z182⟩,⟨(R Z1302 u90 90),Z5047,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6308,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7732 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z475 26),Z4540,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1497 94),Z5317,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2323 109),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R Z962 u23 23),(R Z4746 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩,⟨⟨Z1096,(R Z4884 u8 8),Z1096,Z1096⟩,⟨Z1975,Z5767,Z1975,Z1975⟩,⟨(R u87 Z2823 87),Z7428,(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1176 87),Z4946,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2035,Z5827,Z2035,Z2035⟩,⟨Z2867,(R Z7485 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z277 70),Z4332,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨(R u43 Z2225 43),Z6622,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z590 u16 16),Z4604,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,Z5377,Z1601,Z1601⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7215 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3503⟩,⟨⟨Z1000,(R Z4794 u8 8),Z1000,Z1000⟩,⟨(R u107 Z1828 107),Z5667,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2671 124),(R (R Z7348 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4102,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1197 87),Z4995,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2063,(R Z6174 u74 74),Z2063,Z2063⟩,⟨Z2891,Z7628,Z2891,Z2891⟩⟩,⟨⟨(R u87 Z329 87),Z4476,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨Z2242,(R (R Z6777 u16 16) u80 80),Z2242,Z2242⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R Z749 u16 16),Z4656,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,Z5447,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z7268 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3610⟩,⟨⟨Z1023,(R Z4842 u8 8),Z1023,Z1023⟩,⟨Z1875,Z5704,Z1875,Z1875⟩,⟨Z2731,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4224,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1236 87),Z5015,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2092,(R (R Z6252 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2999,(R Z7684 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u70 Z391 70),Z4524,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u124 Z1457 124),Z5292,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6858,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3261⟩,⟨⟨Z906,Z4708,Z906,Z906⟩,⟨(R u94 Z1664 94),Z5472,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2549 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩,⟨⟨Z1040,(R Z4862 u8 8),Z1040,Z1040⟩,⟨(R u109 Z1924 109),Z5742,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,Z7399,Z2787,Z2787⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z186,Z4276,Z186,Z186⟩,⟨(R u26 Z1309 26),Z5196,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,Z6332,Z2175,Z2175⟩,⟨(R u124 Z3083 124),Z7764,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4556,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z5321,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u45 Z2331 45),(R (R (R Z7178 u16 16) u74 74) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨Z970,(R Z4769 u8 8),Z970,Z970⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩,⟨⟨(R (R Z1116 u6 6) u30 30),(R Z4890 u8 8),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨(R u70 Z1982 70),Z5773,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u87 Z2831 87),(R Z7433 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1180 87),Z4954,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2046,Z5838,Z2046,Z2046⟩,⟨Z2875,Z7507,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4346,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1390,Z5250,Z1390,Z1390⟩,⟨(R u107 Z2229 107),(R Z6700 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4625,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1605,Z5393,Z1605,Z1605⟩,⟨(R Z2482 u110 110),(R (R Z7226 u64 64) u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3524⟩,⟨⟨Z1004,(R Z4803 u8 8),Z1004,Z1004⟩,⟨Z1849,Z5676,Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5001,Z1201,Z1201⟩,⟨Z2078,(R Z6228 u74 74),Z2078,Z2078⟩,⟨(R u113 Z2924 113),Z7639,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z335,Z4492,Z335,Z335⟩,⟨Z1419,Z5271,Z1419,Z1419⟩,⟨(R u43 Z2247 43),Z6785,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3211⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4673,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1630,Z5453,Z1630,Z1630⟩,⟨(R u113 Z2517 113),(R Z7288 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨Z1027,(R Z4848 u8 8),Z1027,Z1027⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨(R u62 Z2749 62),(R (R Z7383 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3880⟩⟩,⟨⟨⟨Z173,Z4234,Z173,Z173⟩,⟨Z1244,Z5028,Z1244,Z1244⟩,⟨Z2096,(R (R Z6274 u16 16) u80 80),Z2096,Z2096⟩,⟨(R u43 Z3019 43),Z7695,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z404 u80 80),Z4530,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1466,Z5298,Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R Z6873 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z931 u90 90),(R Z4735 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5476,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R Z1068 u23 23),(R Z4870 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,Z5753,Z1949,Z1949⟩,⟨(R Z2809 u23 23),Z7407,(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z190,Z4292,Z190,Z190⟩,⟨(R u26 Z1316 26),Z5203,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2202 u110 110),Z6356,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3091 124),Z7813,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4564,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z5352,Z1572,Z1572⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7183 u16 16) u74 74) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3390⟩,⟨⟨Z986,(R Z4775 u8 8),Z986,Z986⟩,⟨Z1776,Z5505,Z1776,Z1776⟩,⟨Z2628,(R (R Z7333 u16 16) u80 80),Z2628,Z2628⟩,Z3760⟩,⟨⟨Z1128,(R Z4900 u8 8),Z1128,Z1128⟩,⟨Z1996,Z5779,Z1996,Z1996⟩,⟨Z2841,(R Z7443 u64 64),Z2841,Z2841⟩,(R Z4026 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4033 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1133 70),Z4933,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2018,Z5802,Z2018,Z2018⟩,⟨Z2853,Z7463,Z2853,Z2853⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4300,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1327 26),Z5212,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2213 43),Z6502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3097 124),Z7838,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4574,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z5362,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7189 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3460⟩,⟨⟨Z993,(R Z4780 u8 8),Z993,Z993⟩,⟨Z1784,Z5657,Z1784,Z1784⟩,⟨(R Z2652 u60 60),(R (R Z7340 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1186 87),Z4959,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2051,Z5859,Z2051,Z2051⟩,⟨Z2883,Z7567,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4355,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R u107 Z2235 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z631 45),Z4632,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1610,Z5408,Z1610,Z1610⟩,⟨(R u113 Z2506 113),(R Z7238 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩,⟨⟨Z1009,(R Z4808 u8 8),Z1009,Z1009⟩,⟨Z1859,Z5686,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1228 87),Z5006,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2084,(R (R Z6236 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2946,(R Z7651 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z345 87),Z4498,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1430,Z5279,Z1430,Z1430⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6801,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4690,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5463,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩,⟨⟨Z1032,(R Z4853 u8 8),Z1032,Z1032⟩,⟨Z1886,Z5726,Z1886,Z1886⟩,⟨Z2776,(R (R Z7389 u16 16) u80 80),Z2776,Z2776⟩,Z3885⟩⟩,⟨⟨⟨Z179,Z4252,Z179,Z179⟩,⟨Z1292,Z5042,Z1292,Z1292⟩,⟨Z2101,Z6296,Z2101,Z2101⟩,⟨(R u107 Z3037 107),Z7719,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z463,Z4537,Z463,Z463⟩,⟨(R u94 Z1493 94),Z5309,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2312 45),(R (R Z7057 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z957 u23 23),(R Z4743 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1742,Z5483,Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3713⟩,⟨⟨(R u87 Z1083 87),(R Z4879 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1967 u6 6),Z5762,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u87 Z2820 87),(R Z7422 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(R Z4001 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1140 70),Z4941,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2026,Z5817,Z2026,Z2026⟩,⟨(R Z2864 u64 64),Z7474,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5216,Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6553,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3101 124)⟩,⟨⟨Z579,Z4592,Z579,Z579⟩,⟨Z1588,Z5368,Z1588,Z1588⟩,⟨Z2435,(R Z7198 u74 74),Z2435,Z2435⟩,Z3488⟩,⟨⟨Z997,(R Z4789 u8 8),Z997,Z997⟩,⟨(R u107 Z1818 107),Z5663,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2665 124),(R (R Z7345 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1194 87),Z4965,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2057,Z5992,Z2057,Z2057⟩,⟨Z2887,Z7593,Z2887,Z2887⟩⟩,⟨⟨Z318,Z4470,Z318,Z318⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R u107 Z2239 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z746 u16 16),Z4636,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,Z5444,Z1614,Z1614⟩,⟨(R u113 Z2510 113),(R Z7253 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨Z1020,(R Z4839 u8 8),Z1020,Z1020⟩,⟨Z1866,Z5697,Z1866,Z1866⟩,⟨(R u113 Z2720 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩⟩,⟨⟨⟨Z149,Z4214,Z149,Z149⟩,⟨(R u87 Z1233 87),Z5012,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2088,(R (R Z6246 u16 16) u80 80),Z2088,Z2088⟩,⟨(R u124 Z2975 124),Z7673,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u70 Z382 70),Z4514,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1447,Z5287,Z1447,Z1447⟩,⟨(R u107 Z2275 107),(R Z6828 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4695,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1655 94),Z5467,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u49 Z2528 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3653⟩,⟨⟨Z1037,(R Z4859 u8 8),Z1037,Z1037⟩,⟨Z1890,Z5737,Z1890,Z1890⟩,⟨(R Z2784 u126 126),(R (R Z7393 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3926⟩⟩,⟨⟨⟨Z183,Z4270,Z183,Z183⟩,⟨(R Z1304 u90 90),Z5050,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6310,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7744,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z479 26),Z4550,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u94 Z1499 94),Z5318,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2325 109),(R (R (R Z7175 u16 16) u74 74) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩,⟨⟨(R u87 Z967 87),(R Z4747 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R (R Z7322 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3733⟩,⟨⟨Z1099,(R Z4885 u8 8),Z1099,Z1099⟩,⟨(R u70 Z1976 70),Z5768,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2827,Z7429,Z2827,Z2827⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1177 87),Z4947,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨Z2868,(R Z7488 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4336,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R Z6626 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3105⟩,⟨⟨Z599,Z4608,Z599,Z599⟩,⟨Z1602,Z5378,Z1602,Z1602⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7217 u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3506⟩,⟨⟨Z1001,(R Z4795 u8 8),Z1001,Z1001⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨(R u124 Z2672 124),(R (R Z7349 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1198 87),Z4996,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,(R Z6176 u74 74),Z2066,Z2066⟩,⟨Z2892,(R Z7629 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z331,Z4480,Z331,Z331⟩,⟨(R u26 Z1414 26),Z5268,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2243 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z750,Z4660,Z750,Z750⟩,⟨(R u87 Z1618 87),Z5448,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),(R (R Z7271 u64 64) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨Z1024,(R Z4843 u8 8),Z1024,Z1024⟩,⟨Z1876,Z5709,Z1876,Z1876⟩,⟨Z2734,(R (R Z7377 u16 16) u80 80),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4228,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1237 87),Z5016,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2093,(R (R Z6256 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u43 Z3011 43),(R Z7687 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u70 Z392 70),Z4525,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u124 Z1458 124),Z5293,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2299 45),(R Z6862 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3262⟩,⟨⟨Z921,Z4718,Z921,Z921⟩,⟨(R u94 Z1666 94),Z5473,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u113 Z2550 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩,⟨⟨Z1041,(R Z4863 u8 8),Z1041,Z1041⟩,⟨(R u109 Z1931 109),Z5743,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2795,Z7401,Z2795,Z2795⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z187,Z4280,Z187,Z187⟩,⟨(R u26 Z1310 26),Z5197,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,Z6342,Z2176,Z2176⟩,⟨(R u124 Z3085 124),(R Z7765 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4558,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 (R u78 Z1553 78) 94),Z5322,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7180 u16 16) u74 74) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3353⟩,⟨⟨(R u87 Z979 87),(R Z4772 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1772,Z5498,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩,⟨⟨(R Z1117 u30 30),(R Z4893 u8 8),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u70 Z1985 70),Z5774,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u87 Z2833 87),Z7434,(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1181 87),Z4955,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2047,Z5839,Z2047,Z2047⟩,⟨Z2876,(R Z7511 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4348,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1392,Z5251,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R (R (R Z6748 u16 16) u74 74) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4626,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u87 Z1606 87),Z5397,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7227 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3528⟩,⟨⟨Z1005,(R Z4804 u8 8),Z1005,Z1005⟩,⟨Z1850,Z5679,Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z7354 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,Z5002,Z1212,Z1212⟩,⟨Z2079,(R (R Z6232 u64 64) u74 74),Z2079,Z2079⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4493,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1421,Z5272,Z1421,Z1421⟩,⟨(R u43 Z2249 43),Z6788,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3229⟩,⟨⟨(R Z775 u80 80),Z4674,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5454,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7292 u64 64) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨Z1028,(R Z4849 u8 8),Z1028,Z1028⟩,⟨Z1881,Z5713,Z1881,Z1881⟩,⟨Z2750,(R (R Z7384 u16 16) u80 80),Z2750,Z2750⟩,Z3881⟩⟩,⟨⟨⟨Z174,Z4236,Z174,Z174⟩,⟨Z1247,Z5030,Z1247,Z1247⟩,⟨Z2097,(R (R Z6278 u16 16) u80 80),Z2097,Z2097⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7696 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z406,Z4533,Z406,Z406⟩,⟨Z1477,Z5299,Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R (R (R Z7037 u16 16) u74 74) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z932,(R Z4736 u8 8),Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5477,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3686⟩,⟨⟨(R u87 Z1070 87),(R Z4875 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1955,Z5755,Z1955,Z1955⟩,⟨(R Z2810 u23 23),(R Z7410 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z3989 u8 8)⟩⟩,⟨⟨⟨Z191,Z4294,Z191,Z191⟩,⟨(R u26 Z1317 26),Z5204,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6384,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u124 Z3093 124),(R Z7816 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4566,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1573,Z5353,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7184 u16 16) u74 74) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨Z989,(R Z4776 u8 8),Z989,Z989⟩,⟨Z1779,Z5653,Z1779,Z1779⟩,⟨Z2647,(R (R Z7335 u16 16) u80 80),Z2647,Z2647⟩,Z3761⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),Z4921,(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2006,Z5782,Z2006,Z2006⟩,⟨Z2843,Z7448,Z2843,Z2843⟩,(R Z4027 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27251 ok27251)
