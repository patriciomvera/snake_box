import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s43446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13503584176538450182190) (lf 792721504743063564) (lf 57349)) (node (lf 1677910037) (lf 3260777) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 819754091852234780) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 116556554731584) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 22541666230281) (lf 136905775554793) (lf 8707664924895688933396) (lf 22541666230281)) (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 11511308769137906745368) (lf 900806791725056030) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 1630359) (lf 936823494854443016) (lf 1630359) (lf 1630359))) (node (node (lf 1171471) (lf 3326217) (lf 8707709970787567370278) (lf 1171471)) (node (lf 128104447402149) (lf 6641611572038928285712) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042054213) (lf 810743594733699118) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 950357388916310052) (lf 778271) (lf 778271))) (node (node (lf 114910844559497) (lf 3178809) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049810447) (lf 810731504132325400) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 12214337590) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 1098994321514725456) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1597575) (lf 16577896691) (lf 7674692288364302270476) (lf 1597575)) (node (lf 972865490711134344) (lf 3277173) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99517816152213) (lf 12214255644) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 139651399532616) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 84122371432581) (lf 16846315707) (lf 1071947981517602854) (lf 84122371432581)) (node (lf 125906229469349) (lf 123156241842240) (lf 125906229469349) (lf 125906229469349)) (node (lf 16845856947) (lf 10604216350) (lf 16845856947) (lf 16845856947)) (node (lf 14564368537) (lf 950373879980359692) (lf 14564368537) (lf 14564368537))) (node (node (lf 96217938927759) (lf 3375385) (lf 8707800044979138199594) (lf 96217938927759)) (node (lf 58827831861259) (lf 1116971880478670864) (lf 58827831861259) (lf 58827831861259)) (node (lf 6912811079) (lf 9150512897748741242926) (lf 6912811079) (lf 6912811079)) (node (lf 876645) (lf 950373881725190182) (lf 876645) (lf 876645))) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 131403384971431) (lf 1008889885857677336) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 900822184887844922) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 7674485120582419595272) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 4630683653) (lf 136905641320661) (lf 6567833601843698991118) (lf 4630683653)) (node (lf 33537050976269) (lf 89619861864464) (lf 33537050976269) (lf 33537050976269)) (node (lf 7986405415) (lf 8322023452) (lf 7986405415) (lf 7986405415)) (node (lf 102762089264516544363790356) (lf 123159530176596) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 1812045835) (lf 17114816751) (lf 936856485370658884) (lf 1812045835)) (node (lf 127005875314855) (lf 14228414548) (lf 127005875314855) (lf 127005875314855)) (node (lf 11658900736126696767540) (lf 7527091329569755938856) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007643) (lf 1062965520066510862) (lf 1007643) (lf 1007643))) (node (node (lf 26939175854093) (lf 3178789) (lf 7674728343549600366652) (lf 26939175854093)) (node (lf 11879669901) (lf 1143993478646038544) (lf 11879669901) (lf 11879669901)) (node (lf 99135164195684672269221896) (lf 102266661453876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 1004406082808283184) (lf 1925351) (lf 1925351))) (node (node (lf 99516071190675) (lf 3440975) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842846736) (lf 139648178307096) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8707854109071898083468) (lf 116560715481146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129425576) (lf 6936723444023752441864) (lf 1117020816129425576) (lf 1117020816129425576)))) (node (node (node (lf 2617368583) (lf 17114800375) (lf 846764700808478740) (lf 2617368583)) (node (lf 10805829783) (lf 13087244316) (lf 10805829783) (lf 10805829783)) (node (lf 8120623145) (lf 1015836) (lf 8120623145) (lf 8120623145)) (node (lf 679959) (lf 116010288668720) (lf 679959) (lf 679959))) (node (node (lf 15944059559947) (lf 3227907) (lf 8781451909986754379812) (lf 15944059559947)) (node (lf 57727649128487) (lf 684626316519211024) (lf 57727649128487) (lf 57727649128487)) (node (lf 139650460467374) (lf 9150485872852442087464) (lf 139650460467374) (lf 139650460467374)) (node (lf 6510321749) (lf 116009483894820) (lf 6510321749) (lf 6510321749))) (node (node (lf 97316511015053) (lf 3309867) (lf 97316511015053) (lf 97316511015053)) (node (lf 15906349197) (lf 6641584554839210524696) (lf 15906349197) (lf 15906349197)) (node (lf 8560226109437932765320) (lf 123157382692916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 950373883201585212) (lf 7315693637) (lf 7315693637))) (node (node (lf 1677910023) (lf 3490139) (lf 1677910023) (lf 1677910023)) (node (lf 102816485367955) (lf 92363272028188) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717255) (lf 109959484866624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 9002857859474782650376) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 155655) (lf 131407411798191) (lf 6936714439023520940044) (lf 155655)) (node (lf 10330573011789929414664) (lf 3244397) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074901) (lf 954862082686615580) (lf 4094074901) (lf 4094074901)) (node (lf 123709085573325) (lf 123153624596544) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 79790579942186610048679940) (lf 136905708437720) (lf 9002857866071852417044) (lf 79790579942186610048679940)) (node (lf 1400995) (lf 12214255651) (lf 1400995) (lf 1400995)) (node (lf 67624059232299) (lf 10603724830) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 1044951121154342920) (lf 6510288981) (lf 6510288981))) (node (node (lf 43432789811215) (lf 3260685) (lf 8707800042780114944038) (lf 43432789811215)) (node (lf 97318121808009) (lf 6715425569931664982032) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 819750793988456494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 950373881590972452) (lf 1826975) (lf 1826975))) (node (node (lf 7674638247921714299016) (lf 3391803) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524510375) (lf 819738703387082776) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 900819989354315830) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1099005866588143720) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1335443) (lf 9224480056519836713138) (lf 720657313769357326) (lf 1335443)) (node (lf 3959660571) (lf 3219847) (lf 3959660571) (lf 3959660571)) (node (lf 134702859460773) (lf 918836583665713180) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 954875279510765644) (lf 1745107) (lf 1745107))) (node (node (lf 92919001391241) (lf 68727732084797) (lf 801737501433020464) (lf 92919001391241)) (node (lf 8412526037914533249156) (lf 548928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 6862972514117985091624) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1098994316951322636) (lf 16711885001) (lf 16711885001))) (node (node (lf 113810124955787) (lf 3375389) (lf 7674692308155511570480) (lf 113810124955787)) (node (lf 10994736881380117200906) (lf 900799098633388048) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 9150593962542034059310) (lf 15503843527) (lf 15503843527)) (node (lf 876647) (lf 1098994318696153126) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 11745419407) (lf 1143997876692058136) (lf 11745419407) (lf 11745419407)) (node (lf 130306960662733) (lf 1008908577555349562) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282128667113555558440) (lf 7674512142180183867400) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 11074084997) (lf 136905641074869) (lf 6936777490517815869454) (lf 11074084997)) (node (lf 10478164998020038606868) (lf 756688304778575896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100617327796375) (lf 109959484866588) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 139652204838996) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 5033517067) (lf 8523849825) (lf 8560036937906308562980) (lf 5033517067)) (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685099188) (lf 819747499480105000) (lf 12685099188) (lf 12685099188)) (node (lf 2056413) (lf 950349691261059092) (lf 2056413) (lf 2056413))) (node (node (lf 44533509398543) (lf 3309861) (lf 9002893916859104002108) (lf 44533509398543)) (node (lf 15906201765) (lf 837753097467166744) (lf 15906201765) (lf 15906201765)) (node (lf 110514274869385) (lf 1008905279020466228) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 1044957720908464176) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3391829) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702673) (lf 86865713807388) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806735) (lf 1008908579434659898) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 7674611221371986198536) (lf 1925227) (lf 1925227)))) (node (node (node (lf 10134560903) (lf 16577880247) (lf 6567779561946705330196) (lf 10134560903)) (node (lf 8191075032088930599054) (lf 13087522846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120705077) (lf 92369580261406) (lf 8120705077) (lf 8120705077)) (node (lf 103367511432038938879508502) (lf 950337595827666952) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9887580933094851559428) (lf 3293443) (lf 8560136017098110894116) (lf 9887580933094851559428)) (node (lf 3288670245) (lf 837748699420655632) (lf 3288670245) (lf 3288670245)) (node (lf 1144016572148727966) (lf 9150503887250951602216) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 8389369941) (lf 116010423418930) (lf 8389369941) (lf 8389369941))) (node (node (lf 114908697059465) (lf 3178801) (lf 114908697059465) (lf 114908697059465)) (node (lf 1062952877965000844) (lf 7527028270378879615000) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 1062972120223285308) (lf 6778560549) (lf 6778560549))) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273753084066) (lf 1116985074618007580) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191291231262545068174) (lf 13690830912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1106053) (lf 1144045712696983758) (lf 6936741460621285212172) (lf 1106053)) (node (lf 88520954912905) (lf 3162479) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852171285) (lf 1144013269854748700) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573265) (lf 136347764326464) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 79791760605869320014209030) (lf 2056315) (lf 846766900637040676) (lf 79791760605869320014209030)) (node (lf 10773348927599102173218) (lf 100066497888310) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11585104750433446215706) (lf 109961766567966) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510288969) (lf 950340894631034892) (lf 6510288969) (lf 6510288969))) (node (node (lf 81605370723237347941498886) (lf 3375377) (lf 6936777505910978658346) (lf 81605370723237347941498886)) (node (lf 792726454291169416) (lf 819734305340571664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111747289221) (lf 918829986595995694) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 1071972720797663268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1543675923) (lf 3195197) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7822257240352062128152) (lf 11879702695) (lf 11879702695)) (node (lf 100344237589254090412032012) (lf 116560447045686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 5239505895649074839560) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 872488965) (lf 68727597867093) (lf 846764700405825550) (lf 872488965)) (node (lf 10671579275) (lf 3441021) (lf 10671579275) (lf 10671579275)) (node (lf 1098981675319574692) (lf 102262903357468) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981))) (node (node (lf 6198790635083801870468) (lf 8389500989) (lf 846774597218435122) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 10939760704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 810740296198815784) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007709) (lf 950350790370050062) (lf 1007709) (lf 1007709))) (node (node (lf 6420178585566483398790) (lf 3490077) (lf 9002857881465015205936) (lf 6420178585566483398790)) (node (lf 15772016811) (lf 927820696397660176) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 139649654702126) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 950367284923760682) (lf 876611) (lf 876611))) (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 918817895189413912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1144016568389730362) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 936836692550746120) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 13221601413) (lf 1117027414004367540) (lf 8707709957593427836942) (lf 13221601413)) (node (lf 1302559) (lf 98966985670684) (lf 1302559) (lf 1302559)) (node (lf 4362526773) (lf 954876376337989660) (lf 4362526773) (lf 4362526773)) (node (lf 9003002018649834406084) (lf 1144037459111149664) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 13624254603) (lf 8523620417) (lf 6567833613938326896676) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 1597564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12550791327) (lf 837761897989619752) (lf 12550791327) (lf 12550791327)) (node (lf 1728715) (lf 950357387842568212) (lf 1728715) (lf 1728715))) (node (node (lf 44533509398537) (lf 3227943) (lf 9002947960054632546364) (lf 44533509398537)) (node (lf 11879620749) (lf 1008889885857382424) (lf 11879620749) (lf 11879620749)) (node (lf 114912455598217) (lf 109963242962996) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 950362887414054962) (lf 1990819) (lf 1990819))) (node (node (lf 954846693886673028) (lf 3359063) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1116994970491748410) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 8707655911099364409352) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 11208351879) (lf 2039929) (lf 9002749779680795328532) (lf 11208351879)) (node (lf 123705863905425) (lf 107213659013160) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362412057) (lf 810734798640676894) (lf 4362412057) (lf 4362412057)) (node (lf 1777815) (lf 950350789967396872) (lf 1777815) (lf 1777815))) (node (node (lf 9731940491) (lf 3547567) (lf 9003083054849314373668) (lf 9731940491)) (node (lf 7046766629) (lf 79173158928400) (lf 7046766629) (lf 7046766629)) (node (lf 532529) (lf 116559507521576) (lf 532529) (lf 532529)) (node (lf 8389369885) (lf 122609506451536) (lf 8389369885) (lf 8389369885))) (node (node (lf 88520417976457) (lf 3309873) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189349415) (lf 756688308603781144) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 7527109351664846848054) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1098981670956818492) (lf 15638241445) (lf 15638241445))) (node (node (lf 12282175639) (lf 3539297) (lf 12282175639) (lf 12282175639)) (node (lf 1482805) (lf 95661806960668) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 954876376337989696) (lf 1712209) (lf 1712209)) (node (lf 1639378441399468108) (lf 720654015100207116) (lf 1639378441399468108) (lf 1639378441399468108))))) (node (node (node (node (lf 1597573) (lf 1144045712428351662) (lf 8781442889593360089100) (lf 1597573)) (node (lf 720660063086346376) (lf 3482023) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 64324987297813) (lf 918834384642424860) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 116561655005256) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110510650499207) (lf 8255332411) (lf 801732003874881574) (lf 110510650499207)) (node (lf 12148088997) (lf 109962102112320) (lf 12148088997) (lf 12148088997)) (node (lf 16845873339) (lf 9150539910550412492830) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 950356287794053132) (lf 8120901657) (lf 8120901657))) (node (node (lf 113809185431691) (lf 3178773) (lf 8560136020396645777450) (lf 113809185431691)) (node (lf 1044931881915957384) (lf 918813493921579024) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412670170696942895236) (lf 1116988373153087534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764448) (lf 950357389050527782) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 3422773267) (lf 3326269) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 900803493190172696) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 12214829110) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1409392645) (lf 112434676557187077582389300) (lf 6936714440123032567822) (lf 1409392645)) (node (lf 837756402512576650) (lf 3383707) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1499191) (lf 116553870213148) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 136353267253326) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 7379454317793767399558) (lf 2089087) (lf 1044938478381236284) (lf 7379454317793767399558)) (node (lf 100617059377319) (lf 13691805772) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723839311925) (lf 9150395800859894513704) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007699) (lf 846754800841752590) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581174406) (lf 3440927) (lf 8781496953679609561138) (lf 7600842271574581174406)) (node (lf 129205167055019) (lf 136349106503696) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 9150404814656219037748) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 1071972721200316458) (lf 1925349) (lf 1925349))) (node (node (lf 83417800140907063963435012) (lf 3440973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622097) (lf 123155503644696) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 112162668904506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 6936714436824497684488) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 1105927) (lf 2023543) (lf 747685509006147604) (lf 1105927)) (node (lf 1288081172555022350) (lf 112161125400604) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362526761) (lf 116556554731548) (lf 4362526761) (lf 4362526761)) (node (lf 9003002017000365523092) (lf 116007604314120) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476885643) (lf 8120967233) (lf 6936777502612443775012) (lf 11476885643)) (node (lf 22542605918217) (lf 6198790635077291409424) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114259631) (lf 11274813480) (lf 17114259631) (lf 17114259631)) (node (lf 1663131) (lf 1044951121959649300) (lf 1663131) (lf 1663131))) (node (node (lf 10035389090457605750792) (lf 3162411) (lf 9003083068043453907004) (lf 10035389090457605750792)) (node (lf 15906250893) (lf 711652308303462424) (lf 15906250893) (lf 15906250893)) (node (lf 128107132035209) (lf 113261777895476) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 1062965522482430002) (lf 7852597349) (lf 7852597349))) (node (node (lf 954862087250813060) (lf 3539287) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92487031301390908245950482) (lf 783718697226534940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 954873077803057216) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 7674692286165279014920) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 7305658333200028598407) (lf 991349) (lf 6936768486617095995412) (lf 7305658333200028598407)) (node (lf 1008894837821472912) (lf 13087653934) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11511056562061215858712) (lf 9150404802561591132190) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1827015) (lf 846751502306869256) (lf 1827015) (lf 1827015))) (node (node (lf 112709673787525) (lf 3178761) (lf 6936777503711955402790) (lf 112709673787525)) (node (lf 57727649128457) (lf 7379454313390888255504) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 11275305000) (lf 1663171) (lf 1663171)) (node (lf 123160135106764) (lf 134154579869812) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 114909770817677) (lf 3227955) (lf 114909770817677) (lf 114909770817677)) (node (lf 61026184060967) (lf 810731500105793560) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 9150422830154240180278) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 1071972722945146948) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282224791) (lf 3342691) (lf 12282224791) (lf 12282224791)) (node (lf 7852171315) (lf 954858784151683100) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412361) (lf 113258019799104) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 720657313635139596) (lf 1957999) (lf 1957999)))))) (node (node (node (node (node (lf 90117) (lf 13503516619794991923246) (lf 846764700271607820) (lf 90117)) (node (lf 1677910025) (lf 3342697) (lf 1677910025) (lf 1677910025)) (node (lf 64324987412517) (lf 837768490630152220) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1144030862041055296) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 40133852274697) (lf 136905641238745) (lf 9002812830075578630164) (lf 40133852274697)) (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 918821190502973470) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 950373879711924232) (lf 2023575) (lf 2023575))) (node (node (lf 17043571204103) (lf 3178765) (lf 8781496947082539794470) (lf 17043571204103)) (node (lf 97318121824393) (lf 783705504295010320) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734143692805) (lf 7527082325669036064814) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843423) (lf 950362886474530852) (lf 1843423) (lf 1843423))) (node (node (lf 114910844690577) (lf 3211577) (lf 114910844690577) (lf 114910844690577)) (node (lf 61026049777679) (lf 819738699360550936) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 1116992771199598646) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 1062977069569114216) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1204363) (lf 16443662515) (lf 8560136003903971360780) (lf 1204363)) (node (lf 972865490711117960) (lf 3252619) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 134702322573477) (lf 1116992771199516700) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 1144024264971616328) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 92918464454789) (lf 16846250171) (lf 792727003643379754) (lf 92918464454789)) (node (lf 12148056197) (lf 123158389325888) (lf 12148056197) (lf 12148056197)) (node (lf 12550758555) (lf 139648580960286) (lf 12550758555) (lf 12550758555)) (node (lf 15101272265) (lf 1044951121422778380) (lf 15101272265) (lf 15101272265))) (node (node (lf 113810124972175) (lf 3408153) (lf 6936777509209513541680) (lf 113810124972175)) (node (lf 10994520702000933650442) (lf 79173159223312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893181639) (lf 927837189072076846) (lf 13893181639) (lf 13893181639)) (node (lf 942181) (lf 1044951123167608870) (lf 942181) (lf 942181))) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (node (lf 11745452175) (lf 10201071640) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871693) (lf 918836583665762362) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630814725) (lf 136905641320629) (lf 6936768483318561112078) (lf 4630814725)) (node (lf 51129237020685) (lf 10939924496) (lf 51129237020685) (lf 51129237020685)) (node (lf 12282388647) (lf 139646432968732) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 9150593983432754987092) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 2885787659) (lf 17114783983) (lf 1062963872007028816) (lf 2885787659)) (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (node (lf 11658900734477227950108) (lf 7822239234749645635624) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 104576584825608356753915930) (lf 1071972719321268238) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44531361898509) (lf 3195173) (lf 8560172059089269456956) (lf 44531361898509)) (node (lf 15906250923) (lf 756688302966538264) (lf 15906250923) (lf 15906250923)) (node (lf 99135754527527676485877768) (lf 837768495059386420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 950367285326413872) (lf 1990887) (lf 1990887))) (node (node (lf 117108257235091) (lf 3457359) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381430800) (lf 1143997876692549656) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1695823) (lf 954865383906115642) (lf 1695823) (lf 1695823)) (node (lf 1049465172316979368) (lf 7674593206973476683784) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4764852231) (lf 16712130791) (lf 882793497827508244) (lf 4764852231)) (node (lf 10805829775) (lf 139648916504604) (lf 10805829775) (lf 10805829775)) (node (lf 8120623129) (lf 17046683676) (lf 8120623129) (lf 8120623129)) (node (lf 778263) (lf 130856044576863) (lf 778263) (lf 778263))) (node (node (lf 42333143932939) (lf 3252619) (lf 9002812838871671652388) (lf 42333143932939)) (node (lf 2751782921) (lf 711647907975233552) (lf 2751782921) (lf 2751782921)) (node (lf 139650460467358) (lf 900812292772921384) (lf 139650460467358) (lf 139650460467358)) (node (lf 6510321741) (lf 116009618112550) (lf 6510321741) (lf 6510321741))) (node (node (lf 114908697059469) (lf 3326251) (lf 114908697059469) (lf 114908697059469)) (node (lf 846773498378748044) (lf 6715371531134182948888) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8560262138234951729288) (lf 1008905280899776564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 1044951124644003900) (lf 7315693605) (lf 7315693605))) (node (node (lf 3691192343) (lf 3539291) (lf 3691192343) (lf 3691192343)) (node (lf 133603213615283) (lf 918826688060915740) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717199) (lf 927853678659469376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 7674728314962298044424) (lf 16846250155) (lf 16846250155))))) (node (node (node (node (lf 155659) (lf 140203773452495) (lf 6494001588452941152268) (lf 155659)) (node (lf 88520954929301) (lf 3260781) (lf 88520954929301) (lf 88520954929301)) (node (lf 7852236853) (lf 12080021532) (lf 7852236853) (lf 7852236853)) (node (lf 114912858316945) (lf 16643981376) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 79791760533807327459983364) (lf 1121531563521933528) (lf 747687708834709540) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 32439015923739) (lf 1116979577060065310) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 1062965519663857672) (lf 5973385289) (lf 5973385289))) (node (node (lf 43433863553039) (lf 3293453) (lf 9002947947960004640806) (lf 43433863553039)) (node (lf 128104984289445) (lf 810727102059282448) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1044951123033391140) (lf 1843297) (lf 1843297))) (node (node (lf 7674638256168252850316) (lf 3506491) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702699) (lf 837753097870065688) (lf 11879702699) (lf 11879702699)) (node (lf 51132458639373) (lf 112162400469046) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798631) (lf 1071986467847127148) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 1597587) (lf 2007157) (lf 6936642382528994508814) (lf 1597587)) (node (lf 3959676955) (lf 3375485) (lf 3959676955) (lf 3959676955)) (node (lf 134702859460757) (lf 954865381221548060) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707))) (node (node (lf 110511187435657) (lf 68727732019261) (lf 846773497706807344) (lf 110511187435657)) (node (lf 1368103) (lf 1597504) (lf 1368103) (lf 1368103)) (node (lf 35738222026805) (lf 783718698434543656) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564270233) (lf 950340894765252622) (lf 14564270233) (lf 14564270233))) (node (node (lf 96217938911367) (lf 3391773) (lf 8560136023695180660784) (lf 96217938911367)) (node (lf 90068884532267569981440010) (lf 112159850332176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165191) (lf 1008901982364893230) (lf 13893165191) (lf 13893165191)) (node (lf 942183) (lf 950356289807319082) (lf 942183) (lf 942183))) (node (node (lf 15944596496403) (lf 3375433) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 12482773050) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751456828358694338600) (lf 738678308946083848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 13221568645) (lf 134705544077493) (lf 7231970431693979353102) (lf 13221568645)) (node (lf 10478164998020038606860) (lf 89620398735384) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282290327) (lf 927853678659469340) (lf 12282290327) (lf 12282290327)) (node (lf 121510330671253) (lf 136354475212896) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9597722763) (lf 8523849793) (lf 6567806592340562624548) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 123158389555296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12550856879) (lf 837761893963087912) (lf 12550856879) (lf 12550856879)) (node (lf 1810587) (lf 950350790772703252) (lf 1810587) (lf 1810587))) (node (node (lf 26939175837705) (lf 3326245) (lf 8560226102284798001212) (lf 26939175837705)) (node (lf 15906349227) (lf 83567178907672) (lf 15906349227) (lf 15906349227)) (node (lf 128107132035271) (lf 12080119860) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 1062965522348212272) (lf 1925315) (lf 1925315))) (node (node (lf 117110136316053) (lf 3424597) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524493969) (lf 900806791724777500) (lf 97318524493969) (lf 97318524493969)) (node (lf 61028197556239) (lf 136351925076026) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 6936768480020026228744) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11208302727) (lf 17114783975) (lf 6936714443421567451156) (lf 11208302727)) (node (lf 88521357598865) (lf 107212987924510) (lf 88521357598865) (lf 88521357598865)) (node (lf 3557105689) (lf 9150341752166807830558) (lf 3557105689) (lf 3557105689)) (node (lf 1777875) (lf 950340894362599432) (lf 1777875) (lf 1777875))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 8707709969688055742500) (lf 9887797105876965343236)) (node (lf 26940786647049) (lf 79169132396560) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575921) (lf 918826691282436136) (lf 4362575921) (lf 4362575921)) (node (lf 6241820701) (lf 116011094507580) (lf 6241820701) (lf 6241820701))) (node (node (lf 97317584773263) (lf 3211569) (lf 97317584773263) (lf 97317584773263)) (node (lf 1062952877562298508) (lf 7822176175558769311768) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5302231115) (lf 1144013269855338548) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 1071972722408276028) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 8929043885775664726162) (lf 92367298560028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297806) (lf 1117004865827602496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399517284) (lf 8781587002582412951560) (lf 1639378441399517284) (lf 1639378441399517284))))) (node (node (node (node (lf 1138821) (lf 1144045712696983726) (lf 7674611223571009454092) (lf 1138821)) (node (lf 119307817394325) (lf 3211631) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661720085) (lf 837769590141796380) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 139646433460288) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 79791760605869320014209028) (lf 8523849851) (lf 936838893184614436) (lf 79791760605869320014209028)) (node (lf 10773348921001831055364) (lf 107214598537270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12685107379) (lf 112160789856286) (lf 12685107379) (lf 12685107379)) (node (lf 6510288921) (lf 116009215295500) (lf 6510288921) (lf 6510288921))) (node (node (lf 81605370723245044522893318) (lf 3408145) (lf 9002812842170206535722) (lf 81605370723245044522893318)) (node (lf 1044931881915957412) (lf 837748699823554576) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412670172896167502018) (lf 927837185984954414) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 1098994318561935396) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812111379) (lf 3244349) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 102264782405656) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 123157516910646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 720652915320127496) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 1409359877) (lf 68727597867061) (lf 1062937482520002574) (lf 1409359877)) (node (lf 12550660251) (lf 3506557) (lf 12550660251) (lf 12550660251)) (node (lf 1098981675319574676) (lf 109955995140124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327403610181) (lf 1144026463994871884) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 7379382255801213173892) (lf 68727329366077) (lf 936846589766008882) (lf 7379382255801213173892)) (node (lf 88859811120685952419553314) (lf 139648916504640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570860085) (lf 7379508369780556333096) (lf 68723570860085) (lf 68723570860085)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883))) (node (node (lf 7600770206283894702214) (lf 3522845) (lf 7674728336952530599984) (lf 7600770206283894702214)) (node (lf 12550758539) (lf 116557896908816) (lf 12550758539) (lf 12550758539)) (node (lf 40136939708425) (lf 1116988373421981742) (lf 40136939708425) (lf 40136939708425)) (node (lf 942147) (lf 950373881993625642) (lf 942147) (lf 942147))) (node (node (lf 46731190542357) (lf 3539273) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 113259898847256) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 109963645616186) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 6125057697579801018376) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 11074183301) (lf 9150688575524852891828) (lf 8781496933888400261134) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 100066497314844) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3691421737) (lf 13825064988) (lf 3691421737) (lf 3691421737)) (node (lf 8117540287063797563540) (lf 16644014200) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10403045515) (lf 8389599329) (lf 6936768495413189017636) (lf 10403045515)) (node (lf 1384489) (lf 17046986878) (lf 1384489) (lf 1384489)) (node (lf 17114292399) (lf 918826688061112360) (lf 17114292399) (lf 17114292399)) (node (lf 2056403) (lf 950362885400789012) (lf 2056403) (lf 2056403))) (node (node (lf 10035244958226898321416) (lf 3260711) (lf 8707908141265799938108) (lf 10035244958226898321416)) (node (lf 15906250917) (lf 10200776728) (lf 15906250917) (lf 15906250917)) (node (lf 128107668906181) (lf 900818889842688052) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 950367285460631602) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 954862087250813074) (lf 3424599) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439284441139) (lf 1008893184392282140) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 1144016568390221882) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 6936777487219280986120) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 13355835527) (lf 8121147509) (lf 6936723450620822208532) (lf 13355835527)) (node (lf 88521290481808) (lf 95668450885678) (lf 88521290481808) (lf 88521290481808)) (node (lf 8120705065) (lf 98966650126366) (lf 8120705065) (lf 8120705065)) (node (lf 1728711) (lf 950352988990685192) (lf 1728711) (lf 1728711))) (node (node (lf 112709673787531) (lf 3383707) (lf 6936741474914936373286) (lf 112709673787531)) (node (lf 57727112224777) (lf 711647910256951312) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 9150539916047970631720) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 127557510103144) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316510998665) (lf 3326257) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189349391) (lf 783709902341521432) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 7822257256844736544822) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 950373883738456132) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671546515) (lf 3162467) (lf 10671546515) (lf 10671546515)) (node (lf 4094074931) (lf 900815587817930780) (lf 4094074931) (lf 4094074931)) (node (lf 44535523156041) (lf 1008919572671742016) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 6493893502061884063756) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 1138823) (lf 1990771) (lf 6936777489418304241676) (lf 1138823)) (node (lf 7969714099905612644488) (lf 3178869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 927841584031383580) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322191048) (lf 123158724870216) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 92919001325703) (lf 17114816755) (lf 846768000148668454) (lf 92919001325703)) (node (lf 11342749829) (lf 112161125400640) (lf 11342749829) (lf 11342749829)) (node (lf 103916399648939) (lf 123155906297886) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 950357387305697292) (lf 15101272277) (lf 15101272277))) (node (node (lf 87420906365063) (lf 3227925) (lf 8707709972986590625834) (lf 87420906365063)) (node (lf 1044931881915941000) (lf 927820693310537744) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8412670172895966150788) (lf 95665833639982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 950362886608748582) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 918817891968090136) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 139650191573046) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 720654014831771656) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 2483134469) (lf 112434528969722038816768052) (lf 6494001589552452780046) (lf 2483134469)) (node (lf 15944730714125) (lf 3473791) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691405351) (lf 123151745286172) (lf 3691405351) (lf 3691405351)) (node (lf 64327672045589) (lf 13825441870) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 7379454317793767399556) (lf 8523800687) (lf 1062952876890751036) (lf 7379454317793767399556)) (node (lf 96218610196615) (lf 112163273277516) (lf 96218610196615) (lf 96218610196615)) (node (lf 68723839311901) (lf 810740300225347624) (lf 68723839311901) (lf 68723839311901)) (node (lf 679963) (lf 950362884998135822) (lf 679963) (lf 679963))) (node (node (lf 7600842271574514024582) (lf 3473695) (lf 9002857882564526833714) (lf 7600842271574514024582)) (node (lf 8633913991695749628042) (lf 9664692240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 819754096549871668) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 1098994318964588586) (lf 1990885) (lf 1990885))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416572945) (lf 9150593950447406153752) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707800064226900869260) (lf 9150503897146556252218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 7674584199774221926408) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1006706695) (lf 8121147447) (lf 765699907515662356) (lf 1006706695)) (node (lf 88521357615247) (lf 1335324) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362526745) (lf 15033171996) (lf 4362526745) (lf 4362526745)) (node (lf 729111) (lf 116007872749580) (lf 729111) (lf 729111))) (node (node (lf 13624500363) (lf 3162371) (lf 7231925407792333471780) (lf 13624500363)) (node (lf 57727112241189) (lf 684626312492679184) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114259615) (lf 1116985074618204200) (lf 17114259615) (lf 17114259615)) (node (lf 2056347) (lf 1062965520469164052) (lf 2056347) (lf 2056347))) (node (node (lf 10035389090457605734408) (lf 3195179) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12684927117) (lf 86871619387416) (lf 12684927117) (lf 12684927117)) (node (lf 128107668906121) (lf 116560312827956) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258181) (lf 1071972721737187378) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 92487031319405306755432466) (lf 810740295393411100) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967751) (lf 1008916274136809536) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1122313) (lf 8121131113) (lf 7674638249566820237332) (lf 1122313)) (node (lf 123156108083344) (lf 819754099167117364) (lf 123156108083344) (lf 123156108083344)) (node (lf 11511308769138041061416) (lf 837756396404949022) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 2023647) (lf 950362884595482632) (lf 2023647) (lf 2023647))) (node (node (lf 13758505101) (lf 3211529) (lf 7231970444888118886438) (lf 13758505101)) (node (lf 7046766601) (lf 7527028265980833103888) (lf 7046766601) (lf 7046766601)) (node (lf 1613893) (lf 139649252048936) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 950350791846445092) (lf 794719) (lf 794719))) (node (node (lf 114910844559501) (lf 3277107) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026184060943) (lf 7379508360984463310872) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 837769594571014198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 1098994320709419076) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282159239) (lf 3178857) (lf 12282159239) (lf 12282159239)) (node (lf 33538661834789) (lf 11677319196) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523123217) (lf 1008922871206674496) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303)))))) (node (node (node (node (node (lf 548869) (lf 140203773485263) (lf 936836692819181580) (lf 548869)) (node (lf 1677893641) (lf 3178861) (lf 1677893641) (lf 1677893641)) (node (lf 64324987412501) (lf 98960341893148) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 15033172032) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 40134926016521) (lf 1121531563521933528) (lf 7231970434992514236436) (lf 40134926016521)) (node (lf 1351843) (lf 107214464319540) (lf 1351843) (lf 1351843)) (node (lf 33539064487979) (lf 927828389891932190) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 936823495659749384) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 43431850270727) (lf 3195149) (lf 9002857875967457067046) (lf 43431850270727)) (node (lf 128104984289447) (lf 95667175669776) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023))) (node (node (lf 6493974569610265067656) (lf 3277113) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11142049619144025096206) (lf 100065759117336) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 59928820162629) (lf 100063880151094) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 1062977070374420584) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 1335435) (lf 16577880243) (lf 8707709956493916209164) (lf 1335435)) (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 134702322573461) (lf 100063880069148) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 113263388508236) (lf 1728595) (lf 1728595))) (node (node (lf 92919001325701) (lf 1144052310303654074) (lf 801734202898137130) (lf 92919001325701)) (node (lf 15369412773) (lf 524323) (lf 15369412773) (lf 15369412773)) (node (lf 16845856939) (lf 1116979577328959518) (lf 16845856939) (lf 16845856939)) (node (lf 16711950553) (lf 1062965519932293132) (lf 16711950553) (lf 16711950553))) (node (node (lf 113811198713999) (lf 3424537) (lf 9002812845468741419056) (lf 113811198713999)) (node (lf 10994736881380318601250) (lf 1143993478645547024) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15503794375) (lf 116559910174766) (lf 15503794375) (lf 15503794375)) (node (lf 827459) (lf 1062965521677123622) (lf 827459) (lf 827459))) (node (node (lf 12013756563) (lf 3260741) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 1116976278525181976) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 927843783054721082) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500509225) (lf 6567707497755597504520) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 9463472261) (lf 136905641205973) (lf 7674638246268285353998) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 13087408144) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12282388631) (lf 927851479636181020) (lf 12282388631) (lf 12282388631)) (node (lf 134704738771141) (lf 136353669906516) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 5033271307) (lf 1148555360443678942) (lf 6494001601647080685604) (lf 5033271307)) (node (lf 127005338427527) (lf 116561319788628) (lf 127005338427527) (lf 127005338427527)) (node (lf 11658900736126696718364) (lf 100066832859176) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1810643) (lf 1098994317085540366) (lf 1810643) (lf 1810643))) (node (node (lf 26939175854089) (lf 3227941) (lf 8707746011679214305340) (lf 26939175854089)) (node (lf 12684976293) (lf 810731499300290584) (lf 12684976293) (lf 12684976293)) (node (lf 99135754527527676485861384) (lf 918833285130879028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 1004410480854859824) (lf 1892547) (lf 1892547))) (node (node (lf 117110136283283) (lf 3539279) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381381648) (lf 783713199668314140) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028331806795) (lf 123157785346106) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117020816129196200) (lf 8560036922513145774088) (lf 1117020816129196200) (lf 1117020816129196200)))) (node (node (node (lf 79187223900077411688054791) (lf 16712130743) (lf 1062937482922655764) (lf 79187223900077411688054791)) (node (lf 10671579279) (lf 89620801388574) (lf 10671579279) (lf 10671579279)) (node (lf 4362510377) (lf 136347764326428) (lf 4362510377) (lf 4362510377)) (node (lf 581655) (lf 950336496316022792) (lf 581655) (lf 581655))) (node (node (lf 15944059559941) (lf 3260675) (lf 7231970443788607258660) (lf 15944059559941)) (node (lf 7046766631) (lf 756683904920027152) (lf 7046766631) (lf 7046766631)) (node (lf 139650460401822) (lf 7822338313941447966760) (lf 139650460401822) (lf 139650460401822)) (node (lf 6510321693) (lf 116009886548010) (lf 6510321693) (lf 6510321693))) (node (node (lf 88520417992841) (lf 3457327) (lf 88520417992841) (lf 88520417992841)) (node (lf 1062952877965000868) (lf 6862945483724127797272) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8560262142083443769480) (lf 136351522422836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 1044957721713770556) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080563219) (lf 3318163) (lf 2080563219) (lf 2080563219)) (node (lf 133603213631667) (lf 954855485616750620) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 954875276826345536) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 8781532959386884407304) (lf 15772246187) (lf 15772246187))))) (node (node (node (node (lf 548883) (lf 140203773452463) (lf 6936723446222775697420) (lf 548883)) (node (lf 84122774184073) (lf 3309933) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 1116991671687872540) (lf 3557072917) (lf 3557072917)) (node (lf 123709085573321) (lf 1015872) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 79791760605864921497911300) (lf 136905708339416) (lf 792723705108496420) (lf 79791760605864921497911300)) (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 67623924949035) (lf 86869740617758) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 1071972718918615048) (lf 8120901717) (lf 8120901717))) (node (node (lf 43432789794823) (lf 3326221) (lf 9003074048749571244070) (lf 43432789794823)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840344261) (lf 837765192497971246) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510288977) (lf 1044957720103157796) (lf 6510288977) (lf 6510288977))) (node (node (lf 7674638256168252833928) (lf 3522875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524510351) (lf 7379535382582227583000) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 918834387863830582) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 1099008065611399276) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 7158066364012550996100) (lf 68727597867123) (lf 792721504877281294) (lf 7158066364012550996100)) (node (lf 3959644179) (lf 3391869) (lf 3959644179) (lf 3959644179)) (node (lf 134702322458773) (lf 1008908577555300380) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 136353133035596) (lf 1990867) (lf 1990867))) (node (node (lf 110512261177481) (lf 8389566573) (lf 882802294725836848) (lf 110512261177481)) (node (lf 30239724216359) (lf 136350381572160) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026781) (lf 95668786282536) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711884953) (lf 116009215311886) (lf 16711884953) (lf 16711884953))) (node (node (lf 113810124955783) (lf 3440925) (lf 8707709976285125509168) (lf 113810124955783)) (node (lf 12550791339) (lf 918813497142902800) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 136351119769646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843843) (lf 950357389318963242) (lf 843843) (lf 843843))) (node (node (lf 46730922074131) (lf 3408201) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403384938639) (lf 7822338305145354944536) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1116994970222854202) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196222757367775272) (lf 792721504474628104) (lf 13282196222757367775272) (lf 13282196222757367775272)))) (node (node (node (lf 10000375941) (lf 1117027414004498644) (lf 7674692289463813898254) (lf 10000375941)) (node (lf 85837127663780156267462668) (lf 10939990040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16577388711) (lf 13690830876) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206549) (lf 15033401440) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 10403029131) (lf 8523817057) (lf 6936741473815424745508) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12550856863) (lf 102265856147496) (lf 12550856863) (lf 12550856863)) (node (lf 2056415) (lf 950352989795991572) (lf 2056415) (lf 2056415))) (node (node (lf 44531361882121) (lf 3162407) (lf 8707800054874742849596) (lf 44531361882121)) (node (lf 15906201741) (lf 918817891967795224) (lf 15906201741) (lf 15906201741)) (node (lf 128106595147913) (lf 1116991671687970868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 1071972721602969648) (lf 1925283) (lf 1925283))) (node (node (lf 117110136283269) (lf 3473749) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879653521) (lf 918821190502694940) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929465414) (lf 12483264570) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 7674638242969750470664) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 13355786375) (lf 17114783927) (lf 7674584206371291693076) (lf 13355786375)) (node (lf 123705863954585) (lf 11275624488) (lf 123705863954585) (lf 123705863954585)) (node (lf 8120606761) (lf 783713200876404766) (lf 8120606761) (lf 8120606761)) (node (lf 1777863) (lf 116009215262728) (lf 1777863) (lf 1777863))) (node (node (lf 9887797112474035109892) (lf 3326211) (lf 8781496945983028166692) (lf 9887797112474035109892)) (node (lf 57727649128485) (lf 927820693310242832) (lf 57727649128485) (lf 57727649128485)) (node (lf 532541) (lf 113260972589096) (lf 532541) (lf 532541)) (node (lf 8389369933) (lf 116011631378500) (lf 8389369933) (lf 8389369933))) (node (node (lf 114909770817679) (lf 3244337) (lf 114909770817679) (lf 114909770817679)) (node (lf 1062952877964951692) (lf 92369177608216) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5302214667) (lf 837769590544482358) (lf 5302214667) (lf 5302214667)) (node (lf 16443580645) (lf 1098981670956720188) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671562903) (lf 3473761) (lf 10671562903) (lf 10671562903)) (node (lf 8929061900174174208146) (lf 810743593928343580) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125265038) (lf 112158508154944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639370194860933196) (lf 9002947931467330224136) (lf 1639370194860933196) (lf 1639370194860933196))))) (node (node (node (node (lf 1204357) (lf 1076488969238724782) (lf 6936768482219049484300) (lf 1204357)) (node (lf 119307280490633) (lf 3285391) (lf 119307280490633) (lf 119307280490633)) (node (lf 64325524299813) (lf 100059853537308) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912724066449) (lf 112163608428616) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 84122371432583) (lf 8389615675) (lf 1044925284241702948) (lf 84122371432583)) (node (lf 88255274414891845003001860) (lf 102265520652346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107371) (lf 113260301500446) (lf 12685107371) (lf 12685107371)) (node (lf 8120901705) (lf 950350790235832332) (lf 8120901705) (lf 8120901705))) (node (node (lf 87420906365067) (lf 3457297) (lf 7231970447087142141994) (lf 87420906365067)) (node (lf 8560081976655523119240) (lf 102264245534736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 1008901980485582894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 950352991003951142) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221927) (lf 9150422813661565763608) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 9150593966940080570422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 6493884492663606050824) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 2483101701) (lf 66528305913909) (lf 6493992582353198022670) (lf 2483101701)) (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 1098977826827436180) (lf 112155286831132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 116562057658446) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 7379454313395251101828) (lf 68727329235005) (lf 882808891795603516) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 13423108168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570860061) (lf 7822230227550390878248) (lf 68723570860061) (lf 68723570860061)) (node (lf 778267) (lf 950356287928270862) (lf 778267) (lf 778267))) (node (node (lf 7600842263877932630150) (lf 3359007) (lf 8781532981377116962864) (lf 7600842263877932630150)) (node (lf 15772115115) (lf 954842294161932304) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 819754092523339828) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 1044951123436044330) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 3375437) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 116558433779736) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306960629901) (lf 900822188377571386) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108608430249) (lf 6493992579054663139336) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 13221666949) (lf 1103514964915290292) (lf 8707800029585975410702) (lf 13221666949)) (node (lf 1288081172555055126) (lf 100060054863900) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 3691421721) (lf 113258019799068) (lf 3691421721) (lf 3691421721)) (node (lf 9003002018649834406036) (lf 139654620758136) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476787339) (lf 8389599297) (lf 8560081973902582349860) (lf 11476787339)) (node (lf 26940786663461) (lf 17047249022) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114292383) (lf 927833887450071080) (lf 17114292383) (lf 17114292383)) (node (lf 1728667) (lf 950367283447365652) (lf 1728667) (lf 1728667))) (node (node (lf 10035389073414974177288) (lf 3309863) (lf 8781695117560772362300) (lf 10035389073414974177288)) (node (lf 12685025421) (lf 1116976278524887064) (lf 12685025421) (lf 12685025421)) (node (lf 128106595131529) (lf 112162266251316) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 950373882530496562) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 3473751) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92484965266054652776169490) (lf 10603446300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644899552838074382) (lf 918844280247222336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 7674647250169005228040) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 11208417415) (lf 8121147497) (lf 7674593213570546450452) (lf 11208417415)) (node (lf 123156108132504) (lf 95662008434734) (lf 123156108132504) (lf 123156108132504)) (node (lf 8120705049) (lf 819741997895434270) (lf 8120705049) (lf 8120705049)) (node (lf 2023635) (lf 950356287525617672) (lf 2023635) (lf 2023635))) (node (node (lf 13758472331) (lf 3424519) (lf 6936768496512700645414) (lf 13758472331)) (node (lf 3288670217) (lf 86871082516496) (lf 3288670217) (lf 3288670217)) (node (lf 1614019) (lf 123156577386536) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 129756533358700) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697043081) (lf 3162419) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026184060971) (lf 95667712540696) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 8264979114614571089974) (lf 15772278987) (lf 15772278987)) (node (lf 15906676933) (lf 1044951125180874820) (lf 15906676933) (lf 15906676933))) (node (node (lf 12282159251) (lf 3195235) (lf 12282159251) (lf 12282159251)) (node (lf 3557187621) (lf 918829986595848220) (lf 3557187621) (lf 3557187621)) (node (lf 53331750412365) (lf 13825065024) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 6936615359831718608908) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1204359) (lf 7852679219) (lf 9002812825677532119052) (lf 1204359)) (node (lf 972865490711134356) (lf 3195253) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103915996995733) (lf 954863182198259740) (lf 103915996995733) (lf 103915996995733)) (node (lf 941365585509941392) (lf 136352864600136) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 110511187370119) (lf 17114816747) (lf 1044926383753330726) (lf 110511187370119)) (node (lf 15369314469) (lf 116559171977280) (lf 15369314469) (lf 15369314469)) (node (lf 12550824107) (lf 9150593953745941037086) (lf 12550824107) (lf 12550824107)) (node (lf 14564368585) (lf 950362884863918092) (lf 14564368585) (lf 14564368585))) (node (node (lf 96216999387271) (lf 3277077) (lf 8781496949281563050026) (lf 96216999387271)) (node (lf 1400875) (lf 1008885487811166224) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1004406082137194534) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 927825091357048856) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 1116992771468492854) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 6493893499862860808200) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 4630618117) (lf 112434676543674628493180980) (lf 6936723447322287325198) (lf 4630618117)) (node (lf 33537051025429) (lf 3506559) (lf 33537051025429) (lf 33537051025429)) (node (lf 3691405335) (lf 524316) (lf 3691405335) (lf 3691405335)) (node (lf 64327135043605) (lf 139651802185806) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1138699) (lf 14093884496544902529118) (lf 1071960076145508412) (lf 1138699)) (node (lf 127005338443943) (lf 13825761358) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723570810909) (lf 6863008542915004121128) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007691) (lf 950367283044712462) (lf 1007691) (lf 1007691))) (node (node (lf 1187857) (lf 3490079) (lf 9002893911361545863218) (lf 1187857)) (node (lf 11879669925) (lf 139647641436176) (lf 11879669925) (lf 11879669925)) (node (lf 57729796874249) (lf 837768491032854580) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 950357389721616432) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840616371454885892) (lf 3359055) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215908654132681310224) (lf 136349643374616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707854109071898132620) (lf 918836586887086138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 8560027915313891016712) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 2617319431) (lf 8523800631) (lf 792721505279934484) (lf 2617319431)) (node (lf 10805829787) (lf 1597468) (lf 10805829787) (lf 10805829787)) (node (lf 8120705079) (lf 123153624596508) (lf 8120705079) (lf 8120705079)) (node (lf 680007) (lf 116009483362340) (lf 680007) (lf 680007))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7674647265562168016932) (lf 7453250302387237781643)) (node (lf 3288670247) (lf 7526956208386795044880) (lf 3288670247) (lf 3288670247)) (node (lf 17114194079) (lf 92367298756648) (lf 17114194079) (lf 17114194079)) (node (lf 9224371956932425629850) (lf 1071972719723921428) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79724190736521) (lf 3244331) (lf 79724190736521) (lf 79724190736521)) (node (lf 15906349221) (lf 9150296712871999160344) (lf 15906349221) (lf 15906349221)) (node (lf 8560262142083443769540) (lf 9150539922645040398388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258149) (lf 1098994319501459506) (lf 7047258149) (lf 7047258149))) (node (node (lf 1677910035) (lf 3391835) (lf 1677910035) (lf 1677910035)) (node (lf 102816619602099) (lf 819747494782369820) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 13422362688) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 8707709954294892953608) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 40133315338247) (lf 8121131097) (lf 6936777493816350752788) (lf 40133315338247)) (node (lf 303139) (lf 98966985769012) (lf 303139) (lf 303139)) (node (lf 11511308769138041061400) (lf 102265185058846) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 1826967) (lf 1004406080123928584) (lf 1826967) (lf 1826967))) (node (node (lf 13758472325) (lf 3227913) (lf 7674692302657953431590) (lf 13758472325)) (node (lf 97318121824421) (lf 92368640737296) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 1116985074887098408) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319))) (node (node (lf 97317584773257) (lf 3309875) (lf 97317584773257) (lf 97317584773257)) (node (lf 25841409253391) (lf 98966247473176) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1062965524495695952) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661834773) (lf 1116988373152940060) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412305) (lf 14227767360) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438094895) (lf 6567707499954620760076) (lf 69826438094895) (lf 69826438094895)))))) (node (node (node (node (node (lf 90119) (lf 140203773485231) (lf 6567779557548658819084) (lf 90119)) (node (lf 5972893717) (lf 3195245) (lf 5972893717) (lf 5972893717)) (node (lf 4094074917) (lf 918833285130780700) (lf 4094074917) (lf 4094074917)) (node (lf 114912858317001) (lf 1117015860944044096) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 40134926082057) (lf 136905708437736) (lf 8707709960891962720276) (lf 40134926082057)) (node (lf 1368227) (lf 100066497396790) (lf 1368227) (lf 1368227)) (node (lf 33539064422427) (lf 1008893184392560670) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1004417075240370184) (lf 1777753) (lf 1777753))) (node (node (lf 25840603766799) (lf 3244301) (lf 7674728331454972461094) (lf 25840603766799)) (node (lf 128104447402121) (lf 783705508321542160) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 810743598760230958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 950367284521107492) (lf 2089183) (lf 2089183))) (node (node (lf 7674566190327676371080) (lf 3359035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11142328842871013425166) (lf 9150404799263056248856) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 1071984268823871592) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1597579) (lf 16846315699) (lf 8781496932788888633356) (lf 1597579)) (node (lf 2080612379) (lf 3187075) (lf 2080612379) (lf 2080612379)) (node (lf 103915996881045) (lf 102258876825628) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 116561923440716) (lf 696403) (lf 696403))) (node (node (lf 110511187370117) (lf 8389615725) (lf 846770199171924010) (lf 110511187370117)) (node (lf 15369281669) (lf 1335360) (lf 15369281669) (lf 15369281669)) (node (lf 9224218816401005428890) (lf 1144001175227432990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 1071972719187050508) (lf 15101272217) (lf 15101272217))) (node (node (lf 96217938911371) (lf 3522841) (lf 7231970450385677025328) (lf 96217938911371)) (node (lf 10994736874783047434250) (lf 109960827043856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13490512007) (lf 123156980039726) (lf 13490512007) (lf 13490512007)) (node (lf 827427) (lf 1071972720931880998) (lf 827427) (lf 827427))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 83571205734424) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 954865381221597242) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757368004648) (lf 6936642379230459625480) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 10000343173) (lf 136905641205941) (lf 8707655914397899292686) (lf 10000343173)) (node (lf 10478164980977407000588) (lf 89620398440472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16577388723) (lf 13422362652) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771093) (lf 14228095060) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 2885804043) (lf 8523849849) (lf 6936723459416915230756) (lf 2885804043)) (node (lf 127005875298439) (lf 15033720928) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685107381) (lf 9150404808059149271080) (lf 12685107381) (lf 12685107381)) (node (lf 1810635) (lf 116009215361044) (lf 1810635) (lf 1810635))) (node (node (lf 44531361898505) (lf 3260709) (lf 8781532987974186729532) (lf 44531361898505)) (node (lf 11476967565) (lf 819738698689249304) (lf 11476967565) (lf 11476967565)) (node (lf 128106595147973) (lf 954862082686713908) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 950373882396278832) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190661) (lf 3375445) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702697) (lf 819741997224149020) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139599) (lf 9150593969139103825978) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117020815994978472) (lf 6936741458422261956616) (lf 1117020815994978472) (lf 1117020815994978472)))) (node (node (node (lf 9597689991) (lf 17114783987) (lf 1098966279941685268) (lf 9597689991)) (node (lf 10671546511) (lf 10940039198) (lf 10671546511) (lf 10671546511)) (node (lf 4362510361) (lf 139646433460252) (lf 4362510361) (lf 4362510361)) (node (lf 974871) (lf 1004379691844468744) (lf 974871) (lf 974871))) (node (node (lf 42333143965709) (lf 3285391) (lf 7674692301558441803812) (lf 42333143965709)) (node (lf 57727112241161) (lf 783705503086903312) (lf 57727112241161) (lf 57727112241161)) (node (lf 139650191966366) (lf 112161460944936) (lf 139650191966366) (lf 139650191966366)) (node (lf 6241820749) (lf 116010289201200) (lf 6241820749) (lf 6241820749))) (node (node (lf 97316511015049) (lf 3522863) (lf 97316511015049) (lf 97316511015049)) (node (lf 1062946280492531852) (lf 756688304577249304) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8560262142083443753096) (lf 12080611380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 1062965523153518652) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080563207) (lf 3375457) (lf 2080563207) (lf 2080563207)) (node (lf 6863008549520194945170) (lf 11274616860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297862) (lf 1008918473160097856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 8560226073697495678984) (lf 9224444023324234301610) (lf 9224444023324234301610))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140203773255855) (lf 7674593209172499939340) (lf 77978150488493595035746308)) (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852171301) (lf 98964368424988) (lf 7852171301) (lf 7852171301)) (node (lf 114912858284177) (lf 17046683712) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 79791760605869319544422404) (lf 136905574121688) (lf 801730904363253796) (lf 79791760605869319544422404)) (node (lf 10773132748219717271556) (lf 13087719478) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11585104750433446281242) (lf 1144001175226941470) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 5973385241) (lf 1098994316682887176) (lf 5973385241) (lf 5973385241))) (node (node (lf 43433863667727) (lf 3162383) (lf 6936768498711723900970) (lf 43433863667727)) (node (lf 128104984289417) (lf 100065222246416) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 900815587818078254) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1062965521542905892) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 131403519221931) (lf 7527109335172172431384) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 113261912113206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 1099009165123027054) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1089541) (lf 68727329415221) (lf 801728704132038670) (lf 1089541)) (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 846776247694688404) (lf 12482723868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 13691224140) (lf 1728659) (lf 1728659))) (node (node (lf 110512261243017) (lf 8389566525) (lf 1044931881311469616) (lf 110512261243017)) (node (lf 56628540137479) (lf 136352529055808) (lf 56628540137479) (lf 56628540137479)) (node (lf 68723839311931) (lf 6862999535715749363752) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 950349690858405902) (lf 761931) (lf 761931))) (node (node (lf 113811198828687) (lf 3473693) (lf 8781496952580097933360) (lf 113811198828687)) (node (lf 11745452171) (lf 113259361976336) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 11677958190) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 950362886877184042) (lf 942187) (lf 942187))) (node (node (lf 15944596496389) (lf 3424585) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040452239) (lf 112160387203096) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 102262903406650) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282196222757233557544) (lf 846764700003172360) (lf 13282196222757233557544) (lf 13282196222757233557544)))) (node (node (node (lf 11074117765) (lf 1117027414004498612) (lf 8560136005003482988558) (lf 11074117765)) (node (lf 10478164998020038557708) (lf 13087473688) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107986125593821334) (lf 112158508154908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 139653010145376) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 11476770955) (lf 8523817025) (lf 9002776810074652622884) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 1335420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114292407) (lf 9150422822457658785832) (lf 17114292407) (lf 17114292407)) (node (lf 1826971) (lf 950356288330924052) (lf 1826971) (lf 1826971))) (node (node (lf 44533509398541) (lf 3211559) (lf 8781587031169715273788) (lf 44533509398541)) (node (lf 12685025445) (lf 954846689523630104) (lf 12685025445) (lf 12685025445)) (node (lf 128107132035269) (lf 98964368523316) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1098994319367241776) (lf 1990851) (lf 1990851))) (node (node (lf 810731505810817156) (lf 3539285) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318457376912) (lf 927828389891653660) (lf 97318457376912) (lf 97318457376912)) (node (lf 100948774286038799349235726) (lf 139650460008506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960523) (lf 8560081958509419560968) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 10134610055) (lf 16577781943) (lf 8707601874500905631764) (lf 10134610055)) (node (lf 123705863954577) (lf 92369916493864) (lf 123705863954577) (lf 123705863954577)) (node (lf 8120606745) (lf 95668115193886) (lf 8120606745) (lf 8120606745)) (node (lf 2023641) (lf 950349690455752712) (lf 2023641) (lf 2023641))) (node (node (lf 9887797112474236461060) (lf 3350935) (lf 9002857874867945439268) (lf 9887797112474236461060)) (node (lf 2751766537) (lf 9663905808) (lf 2751766537) (lf 2751766537)) (node (lf 4362575921) (lf 927833890537193512) (lf 4362575921) (lf 4362575921)) (node (lf 6241755165) (lf 116012436684880) (lf 6241755165) (lf 6241755165))) (node (node (lf 114910844559503) (lf 3260721) (lf 114910844559503) (lf 114910844559503)) (node (lf 1433647) (lf 9150341748868272947224) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 7379535399074901999670) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 1098994320172548156) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268893319) (lf 3514795) (lf 10268893319) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 819750793317302300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1144026463994478656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590604) (lf 9003083039456151584776) (lf 13429788191944845590604) (lf 13429788191944845590604))))) (node (node (node (node (lf 1335429) (lf 1144045712696787118) (lf 7674638245168773726220) (lf 1335429)) (node (lf 119307817394313) (lf 3342703) (lf 119307817394313) (lf 119307817394313)) (node (lf 64325524299797) (lf 900819985864507420) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085556881) (lf 113263120072776) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 92918464454791) (lf 8523833403) (lf 792724804620124198) (lf 92918464454791)) (node (lf 10773348927598900822020) (lf 13087752250) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685107355) (lf 116558836432926) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 950352989259120652) (lf 5973286937) (lf 5973286937))) (node (node (lf 96216999387275) (lf 3522833) (lf 7674692304856976687146) (lf 96216999387275)) (node (lf 1044928033423917192) (lf 900799095143661584) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412634141899923931268) (lf 11677466670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 950356289538883622) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3422740499) (lf 3309885) (lf 3422740499) (lf 3422740499)) (node (lf 11879702671) (lf 837753101896597528) (lf 11879702671) (lf 11879702671)) (node (lf 100344827939109294114897932) (lf 136351656640566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 6936606350433440595976) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 4630585349) (lf 68727329169461) (lf 6567779558648170446862) (lf 4630585349)) (node (lf 12550627467) (lf 3359103) (lf 12550627467) (lf 12550627467)) (node (lf 1098981675319459988) (lf 113254932676636) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327672045637) (lf 123159127523406) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 7379454317793297612932) (lf 114852565098911132447113276) (lf 936852087324147772) (lf 7379454317793297612932)) (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738221977629) (lf 98967321215016) (lf 35738221977629) (lf 35738221977629)) (node (lf 680011) (lf 950357387439915022) (lf 680011) (lf 680011))) (node (node (lf 7600842271574581174410) (lf 3408159) (lf 8707800048277673082928) (lf 7600842271574581174410)) (node (lf 15771984011) (lf 123154966773776) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 100067638165556) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 1062965521945559082) (lf 1892581) (lf 1892581))) (node (node (lf 46732801187861) (lf 3391821) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189333009) (lf 9150539907251877609496) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132676) (lf 7822338323837052616762) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 6567779555349635563528) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 13221798021) (lf 1117027413064843444) (lf 738678309751390228) (lf 13221798021)) (node (lf 1288081172555055118) (lf 10939269148) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8120623157) (lf 14227767324) (lf 8120623157) (lf 8120623157)) (node (lf 9002984002601856041108) (lf 17046683772) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624270987) (lf 8389402689) (lf 9002803831672416895012) (lf 13624270987)) (node (lf 2751782949) (lf 139648916504700) (lf 2751782949) (lf 2751782949)) (node (lf 12282355871) (lf 954855485616947240) (lf 12282355871) (lf 12282355871)) (node (lf 2056395) (lf 950373880517230612) (lf 2056395) (lf 2056395))) (node (node (lf 10035389090457605750796) (lf 3326247) (lf 8781713131959281877052) (lf 10035389090457605750796)) (node (lf 15906349233) (lf 83571205439512) (lf 15906349233) (lf 15906349233)) (node (lf 128107668971721) (lf 918833288352202804) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 1044951123972915250) (lf 7315726437) (lf 7315726437))) (node (node (lf 954862087049461892) (lf 3490135) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92487031319406406334308386) (lf 86869740339228) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967755) (lf 927851479636181056) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 7231970428395444469768) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 13356032135) (lf 8121131113) (lf 6567833605142233874452) (lf 13356032135)) (node (lf 123156108132496) (lf 11678277678) (lf 123156108132496) (lf 123156108132496)) (node (lf 8120508441) (lf 100066161770526) (lf 8120508441) (lf 8120508441)) (node (lf 1728663) (lf 950357387037261832) (lf 1728663) (lf 1728663))) (node (node (lf 9731940485) (lf 3457287) (lf 8560081975002093977638) (lf 9731940485)) (node (lf 7046832169) (lf 756683906530738192) (lf 7046832169) (lf 7046832169)) (node (lf 1630403) (lf 136350717116456) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 130856044986478) (lf 14832804045) (lf 14832804045))) (node (node (lf 97317584773261) (lf 3195187) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941189316623) (lf 6715425574329711493144) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 102266795671606) (lf 13893197963) (lf 13893197963)) (node (lf 15906676901) (lf 1062965523690389572) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671546503) (lf 3228003) (lf 10671546503) (lf 10671546503)) (node (lf 3557187605) (lf 927837185984806940) (lf 3557187605) (lf 3557187605)) (node (lf 44535523155985) (lf 1117005965339246656) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307833233612) (lf 7674485122781442850828) (lf 130307833233612) (lf 130307833233612))))) (node (node (node (node (lf 1335431) (lf 8255332403) (lf 7231970430594467725324) (lf 1335431)) (node (lf 972861642219094152) (lf 3228021) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702859460787) (lf 1008906378532012060) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229322190992) (lf 13422788680) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 110512261111943) (lf 17114816699) (lf 1062940782262845478) (lf 110512261111943)) (node (lf 99517145063557) (lf 116561319460928) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550824091) (lf 136350046027806) (lf 12550824091) (lf 12550824091)) (node (lf 16711885013) (lf 950367282910494732) (lf 16711885013) (lf 16711885013))) (node (node (lf 113809185431687) (lf 3326229) (lf 7674728333653995716650) (lf 113809185431687)) (node (lf 58827831894059) (lf 9664200720) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302198343) (lf 113261375242286) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 950367284655325222) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3178821) (lf 12013707411) (lf 12013707411)) (node (lf 96218744414351) (lf 954846689523925016) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1144014369366966326) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 6936615357632695353352) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2483200005) (lf 112434676557187076642734132) (lf 6936741461720796839950) (lf 2483200005)) (node (lf 33537051025421) (lf 107212047613968) (lf 33537051025421) (lf 33537051025421)) (node (lf 7986405427) (lf 136347495432220) (lf 7986405427) (lf 7986405427)) (node (lf 102762974726248130400632900) (lf 1117005965608026190) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1006739467) (lf 17114816759) (lf 1098981673909780540) (lf 1006739467)) (node (lf 100616656707719) (lf 13826023502) (lf 100616656707719) (lf 100616656707719)) (node (lf 11658630518499585720348) (lf 819747495453573160) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 614427) (lf 1044951121556996110) (lf 614427) (lf 614427))) (node (node (lf 9346855575561) (lf 3522847) (lf 9003083062545895768114) (lf 9346855575561)) (node (lf 12685025451) (lf 1116971880747565072) (lf 12685025451) (lf 12685025451)) (node (lf 99135754527527676485877828) (lf 7527109350565335220276) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876131) (lf 950362887279837232) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840616371656237060) (lf 3408207) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369129474381430824) (lf 10201563160) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707854107422429315212) (lf 113262180548666) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129425608) (lf 6494001586253917896712) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 1543626759) (lf 16712130803) (lf 801728704534691860) (lf 1543626759)) (node (lf 88521357582479) (lf 10939760668) (lf 88521357582479) (lf 88521357582479)) (node (lf 3691323417) (lf 16643981340) (lf 3691323417) (lf 3691323417)) (node (lf 974931) (lf 116009886015530) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 3219847) (lf 8707664933691781955620) (lf 1155085)) (node (lf 26940786663433) (lf 83572547584016) (lf 26940786663433) (lf 26940786663433)) (node (lf 102266796621982) (lf 109962437656616) (lf 102266796621982) (lf 102266796621982)) (node (lf 1810525) (lf 1098994317488193556) (lf 1810525) (lf 1810525))) (node (node (lf 88520417992845) (lf 3260715) (lf 88520417992845) (lf 88520417992845)) (node (lf 15906152589) (lf 6420223625954293252120) (lf 15906152589) (lf 15906152589)) (node (lf 7969930299079227113608) (lf 954862085371232308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 950367286131720252) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080579607) (lf 3440987) (lf 2080579607) (lf 2080579607)) (node (lf 100617462112403) (lf 837761893560287260) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967695) (lf 1117002666804314176) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 8781496930589865377800) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 40133315338245) (lf 991337) (lf 7674647256766074994708) (lf 40133315338245)) (node (lf 319523) (lf 107214463828020) (lf 319523) (lf 319523)) (node (lf 11511308763640348606488) (lf 9150422816960100646942) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 2023623) (lf 950367282642059272) (lf 2023623) (lf 2023623))) (node (node (lf 918813498284261508) (lf 3293449) (lf 8560136018197622521894) (lf 918813498284261508)) (node (lf 92919941079177) (lf 756683910557270032) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336097181701) (lf 9372062974519473537064) (lf 42336097181701) (lf 42336097181701)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479))) (node (node (lf 114909770817673) (lf 3326259) (lf 114909770817673) (lf 114909770817673)) (node (lf 61026049810471) (lf 9150395792063801491480) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 1008906378532094006) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 1071972723750453328) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3228009) (lf 1253401) (lf 1253401)) (node (lf 64325524299827) (lf 95665833492508) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395977) (lf 1117009263874179136) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182222) (lf 6936642381429482881036) (lf 13503584176538450182222) (lf 13503584176538450182222)))))))
set_option maxRecDepth 524288 in
private def p43446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec154802f009e015c0298f991fc63ea447587cd23e523ae7f487610b1a13cc3f68a09141a238c47589a3121614240db80ed018647ca8f7c7ab1f9a0b4c8f78fd524220fcc1fb83f9241a3f647d48fed1f920a6c1ad835d23d23e647f4895912b61f3446e88df12d228144a7920f077e1fb4228871f0eae0acc7f383011f8548564b682b312a3238c4a8521392c627e639a88ef13f148468f78fd50f5648347e4919f06023f9c1f983f707f23f647d48fed00a60d6c1ae8f991fd2030c3ab87cd0652256446e8a050fda483e2be858d231a3f8a906c3f324170d147ec46478c8e193c3428561240f13dc03985e50f3214b2900c40b1fb147ee3e68324a3df48048f78fa907e20a148fd915f10463fb42059206a413256446e8969077d48163fb87d98fae1f6436e51fba3f63f243d591fd23d2256446e896924024814903c4931fb1481616987ab1f9a480e27583bea40347bc7d4819f07e20a148e38fed081647fe2648fd8a3fb110c8cf51fba3de3ea40cf83f1050a0d147ec849d23eb471c8fa51f9877e47de4a68a2712d147d62058feca3df47bc8f9cfc9068a10247ec51f180460ccc1f651e9a3d20c947cc87cd06be3fa28f7c29d063a0b4c1f887ab081210447ec8fed06b60d744118f991fd2030c3e6832912b223744b489fb140a47b41808fe70eae1fb42be858d109e3f8c43891dd0a5e1eb28f6c2d31f9a467c8f5c4f1077d47a60618322a3cf253c8f2ca2912b5478e0ca83d492f7239c4bd51e18482030c25f832323bf475c4c751dd89ea015c3be8516a3b713d402b877d0a31475e513895892ef28a44bb51cf87220b2a8e4c283001201641ec8439059d2fb68dd89f3929a23744fd87a68b83124c1f645bb8b821b1c2dd47ab850a0d4c1a78351067a3fa47ec8f991f921f3406191c913e63f8c3be91cf05520b4c1e382fd06160f347e18fe70f062fb47d491d703ae1d5c27a86310c9e3fb4459840b10f620fc50e8a1f11be238c4fe8a090f561fbc297857d0a2d475e140818f033e3f54242843b0652257451183f312f20f525f6cfe70eae13d47cc8fd90352090401c840923ae15f428b851b0d3a1594340918917da0df47d88fa123b3098c13951d781861f3414080ed1206242c46e88eb12b2283419487ef095e30128e7c9f31fc61df41a98fe9069e3f641a88f99067a3f248e480c30f9a0fc48e78fa923a23f542118fed1166474c7d451d593ca242a8e9c24109da31028e8c039048213d40618281090a0654194895911ba240c48c80ed037a15f4318851aa39f0fc43e68281084210b47ea8fed090a1d7c459881d065225644ae88dd11c6263c50d8979098220e422e83d693e70d447cc833d1f92030c1a98fe90f9a0a041a78fd90ec2163401e89f3239e3f54242832912b223744818a0501da1fbc12088b31f5210b47f651cf807a13cc21084231f523fb4120863d01da14248e6c9072383288c4d149f386a23e6401e83531fd216343b084f3069e3f6419e8fc92392030c3e68281050a27cc154873b0ef63fb445987ef140a282446e88e312b2268c19485090906121431e8fd523823ea24f9c3511f320d4c7f4858d0ec20d3c19e8fc90f9a0a1416983c705fa0c2c1e68fc31fce1e0c4f988dd239728143f649f39fd23e642c6876109f613cc06187cd05023f644a6895913e646ec19383290e6a3e841bf8483090a206c7f58fd507da0074011819f026a3ea42f18241081216ec60351c981861f341408285002a00bc02b82a300a63f8c7d484f30ec2163412080ed1206241c46e88e312b2268c19485090906121431e8fd51fda471e41183eca38b28248e1ca23128947060cf83eca37f240c4cf80ed036e14224fbc8e313ee1cd28dec7ed12b2289c50251bb850201841be82b4a37324448dbca39126946d63b787bea3670ecc0ac41398cd224e451289d2826f04dc00d8138a353327c59c81091c71385e70b91a9165617cc5974e17964e38542fb8e16a36311cc22e847516c546be2308477170546b62768fd8a357231c46a8e0ea35318042fd8e2490ef3fb47f48877115a394a8d3c7bf06161dac1b551a590461db442651a381aa1f6c19d51a18e061c4c46286d70bcd26c650c89b0a33f3f0c7e683711f911f1e38186a30c321c5a3e2c7c70e6e1f128cec3b916e9466e38186290d361a127dec2e105aa3ef28ccc7030d4a1c628cbc7030c1215bc2f4519581fe1bd413b45538742464a2a3c5530a8e1a128c9c7e110293d167a28f430d0946468c58810a31f129c2b3c8a311421d4a2b0c5670cda15828c6c4f50c9e1de428d518b8fbe1f7436e45758aea1b743ee85eea3131aac10f51878d5608823d7ca2f13911eb63d7871f0f5946163758641048e460e4e58a25125946064958a2f13d145fe2b58590a2fb15dc2f7517b8e0e1a1445f86dca2f31a8c381860d22ea1b1c38a51778e0a148c2b786070bd145d629191738e0618342f451718e06184c37a8714904f227c41383eca2df3efc1728fce90331f8419d481790321d0440b516d90da13928b5c6ad044128f649e89ef1479088e11484b1091d08661118671043145a63e687eaa2cf0eb416851658eda1efa69cc701044e458a5c3cb871a72360c22a8d4c970f2e945c3845116fd34e6233845b1a71458e0f48254a2c3033406886dca2bf067c1f5515d84fa0a4a8adc04d01fd) (q (ReplayFast.packedGroup 6 0x22cc3af84871f323f8c2c6863b1417239c50587f0a37b1e3c3e1463b9fc6121c7cc8fe912163fb43af87ab1f9a26447ec84eb11662bdc153863b1f520a1402982a908423f5440e8a211d0b21e441c4e819346238c50487f09a7f1e3c3e048f3942a288231dc58d007a13cc459875f048218f426285092382264a243c7ab1f9a26447ec84eb12163fb41538285009e0d1c1af8fc911d63fa414088b315ee0aa42438fa908423f54244c48523d2477c26044878f563f344c88fd909d6013c1af890b1fda3fa44598af70ebe0d1c7e487cd050223ac06f8e851d0234fc318863d0c763f8c27a851b0afa1fbc5028a0711ba237c4ac896b23d20c9c24384890192031c36189db11e624440aa83c29a7f1eac7e689911fb213ac1af890b1fda3fa4459875f068e3f243e6828111d60a9c69f87eb140a282446e88e312b2246c50f8327107e000c0058477037534fe4858fed13223f647f488b30ebe1f343d58fcd1a071fac1df8b01a402281a57bc2a70f563f343b882a51fce0bdc65b499186b626447cc4a1b832a2074141899f134a23744738975123a288458083d8932326442138fa90072106c7ea819512163fb440e8283054e0d141ae82a3054a3f244758fe90f9a030c3af832712b2257446e88e31232281450d897907b22bdc2be858d1fc613d428d8631160320ec23181ba95ef1fb47f4499192163fb49088fe30eca26443bb8fe906b63e641a28fc911d6283e3e68281018616348de499192163fb49088fe30eca13cc14282a9068a0d6c1ae802f00a63f244758f991fd23ea414080c30f9a163431e83270a122564513899e9217242c905890b06920d1c7cc8a0f15ee2644681832d1601264615387ab1f9a10b42118fa91faa090401c84eb0506065425f898f1322264c46e88df11c625d44b5891b23c60efc22f81b896033e647f482a724223f8c2dd858d1a7d2bde485834709062c047cc87ab1f9a13ac1d1839d1f4206247e1814105ba2bda580ca0f0f56242c1a483471f9a0a1458080d510320cec7f58741241e3f0c13f87891a06108c7ea84eb05ba47cc90a4d039f323fa415392111fc616ec2c68d02a41f01c41664b019f320a9c3d58fcd1f4206240a080bf160210b47d48241007213ac07483c3241b2414900ca2912d5283e48587ab1f9a0a141b78a0f090647fc7e191f5059a006c03888191f420dec7f551ff86de1eac7e6828506f20ddc7f58fa101aa20628fac36f0f563f3414287410f360cec7f580d506f63e828f9c439087647be7e191ed85920b2c00d87410675283e1b7890b068e3e643d5877b06920a9c7e68285141e0aa421684231f523f54120803909d60a0c0ca84bf131e26444c988dd11be238c4ba89fd1236478c1ed81b9087210ec391872b08be118c7e187a70596301e3ca8fe6941f3e647f482a700ae0a8c0298fe30b763ea42c68241180d242e4758fc905021dec15387ab1f9a0a144858fe90f9a47b47ec8369141e013c8f482a912b22574216842311ba238c7d48fd512d228144bc819509d60f0c8f183db077e04f421c843b0e460bdc7e187ed1fce15f43ca80ff00360b3a8f6cfc912163fa43e688eb050210a41ad92111f323f8c061858d0ec246f68de8326941f3f243bd87ab050a12a424283691faa013c21182a892173f243bd828506ba3f644858483090a3f5421191c7002a0aa2485c35f1f320d747ec88eb1f920a0415387ab1f9a283c216890b1f5123ae7e487ab1f9a467c1b988eb00e23e82507c35f1f320d747ec8fc905021dec15387ab1f9a0a14154801100a63ea4475890b89de4782475cfc90f563f34142836f233e0dd4166879b1fd50a9e14283f1242e47bc2418a0f054e0aa400a890b1fda23ac8e3834906ba3f547e484851fb1242e1f88a0f050a0a9c15480531f52013c7cc802f002a48447f184f3242e47bc24187ab0eca101420b8fd51fb20f9c1a2835d23fa3f247f491f30186163419391d7237d0a9e3bd8fed054e3e641ad9200854f283c3bb890b1f921eac7f4877b1fda47cc15387550e6e0fc49088fe309e6485c142803d018616343f68a0514122374471895913460c9c284836f233e18c431e82cd1f5200740eb4a0f941e3f5490b91ef09060fc48fa91fe941f0fe47f683f71f52485c50791ef1f9212147ec835b1f32030c1ae8fe90f9a0a6c14e82d307e21eac7e682851d063a1c90791ed06023f9c3ab87ed140a281c46e88df12b227f4193837306ea3e847f580710f36459c225844d0c8e4834429888d0d5a0762906cfe71f9a1d3c278887f1bd21eb42dd852f0a3147b67e487cd233e0c9c4ac88dd12d247b2507c3451fb247d49068fd491df23bc50751f5a3ea067c90c51f5a42e47bc24183f1050a47d290ad215077d486e513894ca42f0fc4142828105063f247ea83451fb210242058fa91fda067c24e91c6921723ac4858feca3df0fc48f78285242e1ddc154835d00a63f6490cc4091f51485e1f891ef24223f8c27982851fd223ac7f6875f23e6242c7e49217055200bc02780531f323ea4061858d237e475c1945217a3de23ac7f6890b1f9247cc7f4875f07e248447f187ab050a1cec90b8f9906b63f641ff841711663f547d4916922be28148fe88dd12b247a290bc0c30b1a46f41945211850a015c3be82a8a3e723ac7f68fe90f9a3f24485c345240123ae7f483f1050a) (ReplayFast.packedGroup 6 0xefc45989691fda23744ac8a1323d23f54241844310460fa2190c7ab1f9a0f0c1538fd909d60abc90b8fc905a6030c90482af07860a640c792171f920a041428a1323d20c9c7ea84830fa2110c1f383e91fd600743a183ab05a10a9e15783c30532063c90b8fc905020b4c15387ab1f9a0d741ad8fe91f321f34061832712b223744b483c102823e841d48d04855f0f0c0c783011fce485c7e482d3054e1eac157843923fa3f541908647090a0c7c7ec835d06b63fa47cc8757111e11ec4c1898511be239c5038a010fda1eb42be858d0a5e47d2447c3c3031e0c0443f8fe68c8f0c843d59217055e47f47ea818f1f923f34226844b08720dcc7d083751fd60f0c14c829d06023f9c14082d3054e3a0c743888f0e5e1f341eb8fe912ea0d741af88dd1fb23e644c0898f08f612fc438887b04823fb47d4864710ad223e19087ab242e0abc8fe8fd508720f0c14c829d031e0c047f38fc905020b4c153888f06be3e64061832912b2257446e88e3130225e423d83d710e221ec40d884f1fd9223e1e18299054e350419083c3031e0abc15f82c10f56485c8fe8fc91f9a0dcc7d0829905360a74153828514fe223c1ad80cb1a02463a447d2171f921eac7e683c3031e0c047f38fe90eae0c8414c828105a60a9c7cc80c3065230144ac88dd12d228141e280e70fd9221e443866f111d341e1df87a712da27fe51189fe855f063c90b8fc90f563f3414282ae846f08dc680c23500590abe1ba83731fd63e843cd807122cd063e90b87ab233e3f0c7e4828107860b4c0c782af1faa10ec159894f11be256c509d2171f920a048f4922b090a030c7ec835b1f311cb6140894d12b20ad4003832686431eac2788fcc855f063c90b87ab233e3f0c7e4828107860b4c7e682af1fd61f4419082b3056a46ec21c80071f420c9c4ac895b11ba237c4b48a13243e13ac7ec8fb10926098c27188b910010c8690b8fc91fd61f4414083c305a61eac7e6894d129e237446f896912b60c9c0618f9906b6489a157c3c30532063c3d59217233e3f0c7e4828105a60a9c7e682af08720acc4a788df12b60c847d080c7064e1f347f4835d06be3f647cc818909d60504585432187860a6491642af8f56485c8cf8fc905020abc8f4872d0642341a396c28507860a6490b87ab233e3f2414082af23d2120c1f3819f1f520b4c7e683270f9a3fa41ae835f1fb23e6401c84eb04821cb41de920d01d1241651489048e5b485c3d5919f054e3f340a08d011f410abe3d59217233e48820c7c7ab242e467c7e18fc905023f34394872d0f123fac917843908760abc7ea8d0712b2257446e88e312d2238490f84eb1fb20d6c9118f99031e067c061800f00723ea2683c3c30532485c7e48281054e0a148f483270906030c06383e91f323e84411835b06be0ebc7f68fd91fd222cc683521f8786485c3d5919f05a6487a680c3af1a0148be1e18fc30f56485c8cf8fc905020b4c7e6922f000e030c1588f99129a0d6c46e8fd912d2480a917c3c305323f0c3c48feb0e52485c3d5919f1f920a04169832712b6237c4a782b100c23e84916d2170f56467c1538fcd075e13c4680522ba42e3f2414091e9064e12143e68fd906ba3fa2914c95d12a246ea913d2031fb148967f583af1f41488e1e18299050a124c1f3522192b223744b487ab1f9a13c41e182d30f56487e1df8fcc91b7236c007521d82820ef290cc36f077d485e15383c305320d147ec83491fd222c46b3521584fe10ec1eb492786de018449382b4a41725345138969077947fe1318fb0a3eb47747f151f384ce04c24c8c27f06de0ad403083a31f41249e3c483a51fd5242e3f186dc91e3288c50448eb89ea146e2d9851a907f13cc3b2863d0a1116be43d87ac8b3f16bc2cf86dc8e4f289c4ba448991e2249a243c6d70b790f0e4c88fd912163fb43d58fcd09d6121c7cc83c3107e1c8439387651fc648441a48fc911d6030c193895911ba263c8f98fa9084222bc24451f39f323f647f682a7048222bc262483f93223f644858fed115e20fa57bc0730d0920fe1e18777090e3e643d58fcd13223f64275890b1fda0a9c1428489107e0aa41a484211f9223ac7d482810186090401c84c5131e264c4ca88dd11c6239c4ac8a1f12120c9c076872f0afa20f4318863d1fc6282e27a851a907f121c7cc87ab1f9a26447ec84eb12163fb4153805700a63f8c7d482410c7a13144c988e3143e18ee43c883e89133f5414183c30f563f344c88fd909d60a9c1a48fc911d612221e1c4871f321eac7e689911fb213ac4858fed054e0a147418e871fd21d7c4598af70c7613d402b921107860da41b78a0b0afa146c8ee86310d3a47cc2108fd5103a20f450f88e31326130424191ff1f8647d48f682cd089a112c50ec0770d090f0e31d921100ae13d43d58fcd13223f64275890b1fda3fa44598af70ebe121c7cc82a7141615f428d863123e610847ea881d107a287450f88df11c625ac4c984c501ce0f0a8f9c6311fda22cc3af8fa9048200e42628beb1326238c48d8a1f037e11dc41f4a0b8c7648443d58fcd13223f64275890b1fda3fa4459875f090e3e6415391f31faa10847d48241098a282c4ca51f393223f644858fed1fd222cc3af82a7103a47cc50488e3143e3a128f9c90b1fda26447ec8fe911661d7c3f8463b93223f644858fed1fd2))) (q (ReplayFast.packedGroup 6 0x120c19487c90f9a20547f485e90ade21fc4ad449b831e3eec7ec840705160fbc1f38823086e21fc40d4321818e063c7dd827d06460c9c24187c90fa2137c6808fea82270a2c24d8fc3022601c41c987ff0c763f241908fd9180e0f3491d91d980e2301c3ff818f1f76101c28d8941144e25643a182c10f363fac3e891d9004647fa8ecc28b031e3eec13e83ef09060ca405e91fe980f0a2c22182c890ef0e4c3ca8305241d1ffe145818f1f760b4c1788c0705990c861aa8f99031e3eec01d83571fd21d8c13e82931282289c31d8fc906ae3fa43e6818f1f7609f41aa8f990186256419484831422126c7e18113072601c4145844305920b4427083cd0e861dfc3cd88b907de3fac01187ff0b8604d2089c49b1f860c8431d8fc905163a1c7d0811306de0e047f584430f3648f416882d3060a007403b88151fce17a42b791d91fb20d5c24983ef1046221c43b51d990fe13b44ad8fe91f6322c4706495b831e3eec203851b128a288c4c984ed06b2488c7cc84c509820904241881b1f51044e31d8fc9018e126c7e183210516063c7dd827d12b63f642038fb10722110c28d8941144e2564487832706461f442418feb0f36205416885c300b2044c12884de8a37063c7dd827d0a353ec60c78fbb09363f0c1698d0985e23f9c3ca923c92b7126c7e1863b1f92063c7dd827d06ae0d547f48f990722110c3b187cd00760c9c4ae8a23128a0a5c149846508a6342224dc63b1f92063c7dd82d71f623e84063837d00c2239c1f8840d081e101c7d48fed1fb2208c24d48e780c20df413e88e7056a1c7c3948291245a48fa473c27d129a253c5138a291282256c1488721247d146e14888e7051e1d8c7f6851b1fd13ec68ec8fb0a34319b433791a0932b28544ca481b833e0a2c0c78fbb07de0f9c40d8823083a3fb47ec876723d2239a91bc49f04ca137a8e3c19f084a471a1efc27d0eba21fc148847b128628a44c143218c763f240c78fbb04fa1f241908f9906b20d547f48fd90ec6101c1ef8fc305ae0a444a08a2712b21cb47f59237073248fc7d08161248213341398fb0a4833ec4131924109c948fe063837d064d48de31d8fc90f920f7c7e1818f1f760b5c13e83211f320d647f4876306aa3f6420382911282289c3968feb12b248fc1e683c71f621f2491b837d1f42098c922c4e72483201409b5237831e3eec13e832723f6031c24192368e5b0dfc396523f831e3eec13e8fd90ec6101c16b82911282289c3e4874905163a0c743923f09060fbc0118015034a3ec40bb9241079e462c1b78feb0e5b1e2439652438f122002920c27b0dea03fa91fc18f1f7609f47ec8763080e0b5c14889451446264c8d6923887bf063c7dd83211f320d547ec840706b23fa43b187410c763f2413e83df05220b4c91ec28b0722110c16543df8f92063c7dd827d1282289c4ac923d0652120c1ef523d8e820a2c0638fa100e20e4c91dc44305a148e645884c087bf1f240c78fbb04fa0c9c1b7923886431f2431d8fc9031e3eec13e803b01860f7c7f483570faa3f647f5840706422504513895906520c9c241836f06fe3f0c91cc44314250c860c78fbb04fa0a5c147875d05ae3f9c1908fc287bf18ec0c780df0fd20dac249863b1f92063c06f87e906d60f7c7dd8763018600ec3e48749051609f41f683ef07e20a5c4a08a271f62256419384431f860df47d091d982d647621efc18f1f761d8c061803b0f9209f40cf8fa9081a0a5c7d88941144e2564194832709060dbc26483df14263f0c1be92379f4248d613184dea4671bcc32a52318d521ef4445463b8c7628861a08f99067e3f647d4824106863fa4458818f1f7609f43b1803b1fb2101c14b89451446264c8d684c48c77063c7dd827d06863fa43b183411f3200ec19f8fd9080e0a5c24e8945144628241459231084a3fb445992331166067c0c78fbb04fa1d8c01d8407052e251c50a8a2103a218c431d5233831e3eec3b1801300aa3f8c2c687ef0f921f2c19d838f1fd548c60cf833f1fb20d0c7f483411f3212740c78fbb04fa1d8c01d8407052e251c50a8a2105160fb48e3881b1fda22cc742522f89e6163428451ffa3fe04c2916d1d7128148ae0088130a44f27944d352238fee1dcc4578fec8b6b486c4a045a38b4616d436e5221a3ae0c9a657ccb1195e12b45ed521f8f9a1fba90bc8b30fd547d6293802ca3d3251c50a8a21115e20e2681c4f30c7a141a680c81504a2170c0894a7f91721382509c28b0e821d24168801d07dd223e145836f111e280600d802305a21d0c1f7488f86de0a2c50082d1003a01c41f78fa10e920dcc4474a0186de1d043cd833b1fd60dd47e4449b833e0a2c0c78fbb04fa457c1f684390906126c1588fc9129e47941914975831e3eec0178043007e3f8c7d4864f033e075a28dc773031e3eec0178043007e00ec7f18fa91f3213d4327851a91cf09f43b384150521238e05f814101d1237e4ac894d064a0c8c3948007056923764569168911f0cec7e447ab8d3a1a12323c2e91f9911263b687c28787015432781d686431e54143818f1f7609f47418e87052e0a3c3aa87670ed20b4c7f68fe30f821f0c4408547089201d416742af80ee0b3a153c0552319063e3d58fcd0786063c1538fd909d60abc14c83011fce485c7e4828105a60a141908f9906be3fa43e687571a06) (q (ReplayFast.packedGroup 6 0x190c4c8c9cb144a24b412449758f1e23124acc1f104392536314884523161d4a495ca2f125525161138d39124f0924473c935147224a246fc86111bb21243ffc69f11111cb628f85408527010c14946478dee142c329463b8f3e1e7434245b38fc2204a250c7591a010abe143879f055d06963a4874d034a0fb2190c76b0f81044e089818f1f76191c089818f1f760e4416b8fc28227044c7ea818f1f7609f41908fc3073a0eac1d48fc91fd63e8424d895d14462514250451b8afa1fb2190c1131faa063c7dd83f50a363f240c78fbb0642239c4a08fa1144e0ebc3968fea8a370e947f5878913222534513894102263f540c78fbb09430fd4190c18f1f7609f41478291005e010c01f803b0ec61d9c7f18fa91f323fa47f685b32319044e0c78fbb04fa044c7e682e909420c8428d8941144e253431d8fc30ffe23747e483a3124e3e8246ec7ff0c763f0c25083210a362504513818f1f76044c7e682e90e5a239c91247ff831e3eec0898fcd05d218ec18887ff233e223e2788caa8fff1ffc7d0863b1f861284190851b1282289c508894d031e3eec0898fcd05d20a2c13e80d5067620643e48feb06f21e241598801087229fa3ffc63b1f861284190851b1282289c4a6818f1f76044c7e682e9051609f41bb88e700c23f2415a87891fd620640678f9909e21ffa31dc4a10642146c4a08a2712b2044c7e6828b031e3eec13e8e870886223c31d8a131402237419d8fa11f92031c24d83271fd61f343cd8fe905a20b2c03b831b102a1dac2f4856f0fed18ee25083210a3625045138959031e3eec13e839d07560ea431d8fc891bb01c42d1831b05911ffe2508321031e3eec0898fcd05d2050428d83bd0c8b48044a145a38f2a191228dc51b1fb2063c7dd81131f9a0ba446e89748a37063c7dd81131f9a0ba4203851a8943120c0c78fbb02263f34174827d093a124c250849f1f923f64203851b1282289c4ac85a31fd60dd43e883248b47063c7dd81131f9a0ba47ec84071f92146c4a08a2704fa168c1b783ab11be3f0a2d1c18f1f763f6420381131f9a3f2427582e90a36251451189930982250451389591d063a1c3ff87c90f9a3fa491185a306c51ffe089818f1f763f24145827d06520c94063919f23fa1ffa680c87b0f4d301e43f87a694030a2c5004a218d521a124d3c6ad043d25d60c78fbb04fa0a44147876712ea3fb246ec18f1f7609f420f841d1fda3ea43b3803f05291ffe3cd8fa10c8b01c416844c584fa26044c28a27142a25344a382b305621c7c00082948643063c7dd840d081e3ea440d8fec82270c8419f8fc906aa3e64061818f1f7609f41ab8fe90f9a00ec3b184c51fce0bc41498941144e25641948483064e0dbc4a28a231412044c3ff8fe311ba45a451088ad1fda208c3bc881b10aa191410f48dd86420cfc7e483551f32063c7dd827d06ae3fa401d8763098a3f9c1788293128a288c504841f11ba3fb23ffc18f1f7600ec3b1827d05e20a4c4a28a23141217062c687ec898b1314190833f1f920d547cc80c3031e3eec01d83571fd21f343b1811304fa3a0c74384930b823f0c16b82931282252451389e512b21cb44d383271fd60dbc3c78a210ffe3f8c2c684c9083e10747f6883f1f511ffe3b785470f7e1324356841d043d170614584430f2a0c148e744c58642044c145866f0d06209410f819f083a1702190c18f1f7609f47ec840706423f241a183411fd23e643b1803b052e25145118a090ffe3fac3e584c5242e3fb2510c1ed088a137a262c3211f92063c7dd827d1fb2101c1a18fe90ec60d047cc803b052e0e2c4a28a231326288419a91ad098928861908fc91442206e14591c68fff0c847e483431fd20d047cc838b022607fc3f0881b1fda12743ff44c5916213124adc779109d206e0c78fbb04fa3f64203876300760a5c4a28a231326250c5148983051622cc8d688790982120423e848305a60b5c21c91ee8fff208c1908fc907160a2c19d91f1084a2882262c823031e3eec203828b098a130412084831f520cec21291f08643063c7dd8fd9080e044c0ff8e831d0e0c847e182d711ce146c7d0894112860e5c5138a2913061ffc18b872d1fd61e3c8d68479090210e44388879246e3fb440d87c90f9a204c40a8fe91182178c4ad86dc90370c840c787ff062e3f0c7dd82d71fb2101c28d8941144e1cb47f5811303fe250c5148983235a120443c8fed0eda208c23c84390f1e0f344a28a23132628244ac88e71f420c74145827d10363e641b580c30faa0ca43a9848300560fba4adc76d0fee1bdc8d2481b831e3eec203828b06b2032c7f4876311621fbc260857d090603fc00a83ee8e5b1f4439647ff9fb2063c7dd840706423f0c16b851b128628a44c1811303fe1ffc1bf8feb031e3eec20384ed090221c443c887f1fda3f9c3b68d3e8fff063c7dd82d71fb2101c4738fa1072e46b46554321831e3eec7ec83211a12063c7dd84070a362504513895908860e44145818f1f7609f460382cb003a01c43a1879b07de3e847f58483018e1f441c0832a8643063c7dd8fd9080e09f416983cd078e146c4a08a2712b20c843cd91d90c773fac7d0849b8fa20e04063832686433f64169818f1f76101c28d84431282289c4878959060a3f9c1e3828b04fa3a1c168801d00b201c403b8fa1018e0c841c08feb0936) (ReplayFast.packedGroup 6 0xb28dfc58f0b9a26f44da494d908225328d3d1a70f8946be27991bea30b0ff48e851678dfa4afa0e1c6a103853f9e375928a9f9b1c048e34fbd8dd63f9a50dc3f914350f7e17883de94730ebc9224a2f850e4722514c28123c1289e3139184944b1a4c7e64a238de2492a2bac7050ae9286637d924085271da41494a17851247b250ac27f247d28463b0922e940f11cc8d74a0385be3ef24fac02523e127be14191e293cb0a048fd49e384da2f2212bc70104ad0ac613f82b0933b0a1c8b343d985060f621ebc28307ad0f6e14183da87ab0a0c1ea42b584fe0ad2159c27f05650c9e140832686470a04191432985020ca2192c28106490cae140832a8a0b13cc282450789e6141a284c4f30a110a4613e8290852f09f414b45cf8dfa173a321c6270c8518fe313863e84a71c0412942598e02096245ec6ff1179175637e85d48ba71bf42e945cd8dfa17322e8c6fd0ba10a5613e8294851f09f4147498d933a26324ecc9ef13b123d64f788f4926327bc49848e19446238248dca23123523f651188fc8e6b28a439a49a1945226824a1ca29128527865148a0680cb286403249bb943226ea48aca19122923de51288f691db289447649d5945e27524dbca2f136d275e51c89d6930f28e44c3499b9336285a4efc99b140526a64cd89a891ff279447f4985942a261248eca151239236e51388da93bb289c508490f944e243a39ac9f50e691b0e4f186c293b7277c36149d993c21b0a4ebc9db0d8527564ee86c28cd3275433449d393b219a247bc9d30cd123d64eb866880cb23dc03248ed91ea0192007c8ed001d2396472800e91c3238400752218f9a0a04458916924422812962c783056f09fc15b42558e020952961c6930e1f1bec38746518d3a1bdc32849758e0e25d291ec70324794a663569298a3df0a2c8f7483f808220fa2d1c2870b45126e140849aa41f0a1c90751a38512468a2a9c79b0aa545f6382917c904f0a2c413481985122062154c2850551144e27a85128a3313d428c48298c5a20a20d3c62f034d0b3e14382ce85a30a1c168471b8e061c6a38cc7030e311c5e38187168e2b1c0c38a42cd850e0b32165c28705950b2614382c88cb318a432c46538c52194a32bc6290cad15ee27c857a8a2b13d428a451789ea145a2f4c7050bd11c76381871c8a5b13dc296433b85120cea2f5c7050bd5179e38285e68bdb1c142f645ef8e0a17ba462c70711890fb614583ec87df0a2c1f743eb85160faa1f3c28b07cd0fa614583e8a2bf0a2c8af52c183e245aa134c70904d14ab635192aca44b219c9124877850e21da8b8c6a322e114962928684a57f094c35f85cea57b148c3078564a57715bc2de52b9808a02c295bc17f017125d64358974a56b1c142918684a567262449b41c3843a08840e1925c9f871c247e152b18a9a1a12957c63d1e9d4ab638186f50c261c5a4d1c861111923c647889a2a5571bc411484b504914a8e41b92a2a5531dc43e152a783e2087a952c9c90a7d499e34c86f124cd4a8e37884bd25154a8637a86090b6d4a7e30b8272a53b1c040ef8254a5371bac0d991e8935f28944d746418c4e06cc8f491830c8124ce4ce893292f3288c4bc529990ca223284bc2ad212d03e607c802ca52f189c320529581ce092a949c51f0a854a464de8910a4db1bbc9364a7f8dd629fa947c6ad11114a3644687930d094a2e0db8a7ea51321844445287836e0922474c00f13ca23a2942c76b0ea54a0e2b986dca50306a412451638e02458a93fc6ef01ce056c127927d9256244a48bc99d122d26f651c89bca4b31c0c13692588d631b0435882488ca318a4328527b81ce17dc0ab46478c52191a93cc6710d06222293bd1010b12403208ac1ed0e1209ac1348221043a045493b516fa1ee0bec8b75277838249724b3c99d12cd259650c8964a4eb0c7425352738366092232ac6290ca9499e31381b324cd49c60e681c5005949be11484b103620922936c0e7048d49ae2b786dca4d31a8410e52679062190a932c6f10d3220c47f352638e064962930c5df026d497e0559186a4bb028404a802c931328bc4c4525b8c4e13f431f52598d4e1c6292bc51f13a328e44e88668a4ab219c4358752947728ec4e1ca191385088e1e982228cab072c32a525387ba113a928c7950f85493e8b0802ca49b2194444524b8362492625e8248a48f020c10452418d22181438752338c5248ca49fc99d127d48f637a86170e2d24965128924a477218c42f87529fab19a44908a3913a1287e5118a1e9f9b1bec115870f13ce28e40ef8fcc926b3f5449a5237913a226c3a952258c5a226c4145223870244ba90bc6290dee1952900c6290ca919462858650a3ff037c12551fd8c5219428f7c19f07cd47a611484ad0491476612491cf9256248a8e3c22703be249c12a40bb83be3a1a05cc0b9002202ea8d6c78f233f1dac3e1518d8f4622327f6c807101a1d4a7f5c0830a813fa642188470ea53f9e0d98a7f8c4e29fa49ec3d3127a088c4f7898a9fc71ab410e4fd59472279a7e6c93504a93f2635689589f8708c408a82689f7707ac0f7802c946f28e451b4fa9827e091a7d0c22b112a1c040f483d3091e2624517893704a93e662918564945b28bc5164e878e0208ac12a4e838a8a27264e48a2f1359272e51289ca9a7f272451789229a132724517893694ff)))) (q (q (ReplayFast.packedGroup 6 0x30c1b88326a47b1a9c138923ca877147c2fc85cea81b1a0c462879b0756112c16850dd90460faa83fc04502ba5032836d06d20fe103486e506d87ea0fdc83650df881a0fdc86f54398faa1fdaa1bc5550ede012c28c54158d5a072c90b94150cad50d6321918324d94b8634592e0a5cf1dac97354338676033c1b654318f72222aa17c81d2429505643281f11f7f222c10f8fb580961dbc2aa85169f673ed417682e105f23eca7dacfb505e60b6c7df4fb5a82a3ed2915d22b01fd50b658280e71a3950ae02380b6a853004400e81d0a84f0b6c17090d2a84b096c0698130a84708440585421803e008492a533d8d124cf2a0fc3a105954efe34493bea83b12c47f3541b81ce056aa0cc6090e294f069e08936a82f4604125533b92564ceaa0ac2e72189504e93e8156a823008c0eb499d933a438c2089068933b103c20690828d6701340eb424f8f362672122c2450d66093a35bc6b711ed503e028940d819603faa05c0cf01fd502602980570ca5501e39c8814a80b24ec4e189390e02042428f88f70d6e173a997d32f126d500e49b80e70dde4cbaa00c51f11ed4ffe00880fea7fb18ec16846478d3a191a9fdc04d00a2194a2e6c7fd0a3e15ac2e688bc823b1dac18a4117822e047401653f98146025c01653f7819604d29fac7a92153277c4a550a3a15242ac24290a2a7e727ac95f411f8a56047c2f453dba7e64f6c20083fd21214fce82f90b10826423a7d0c4b31f414fc69c38504972f1d749694b8997120f4c5cb53ef8bbe187a9f6c0cf27d7011407f53e98ad617420fbc1b516a907ce0fb81f2a7c31bd49f04bc783c6077c5e353e7808a4c5292bc6fd24ad4f9635186190e394c1637e851f26094f8e113929ca7c3185c38d52cf8a3e4b3a9efc57b0db94f7608793b3a766094a970c6e709fa4b829edd06107f6415a993c51f264d4f668e18906a7af066c0fe53d5a72e271a993c083264d4f4e3738642a7a3155c2a58684a79f1e4c3c88684a79b1b8432144e98e121c1c27453cb89fa4a5a9e4c0c706e60c8a9e3c3350ea54f168f2896aa78708a437884b504953fc67f88f9b029640b29d7d3af0ab94f06495824aa3b3476410449319262262a9dfc935274907662b5810f2621074e0ec801503a54ef63ca82d0a77724ac95553b9802602ca7d4c1df044e1a3c0d986eb1a7e190c4e389cf236e24cc7d48252a76f275c49452e38d164b8a9dac2551a12190a9d0d3a112514ece98785d2a7631b1c38a53af8096282a9d6c77b10994eae4ef800ea75302140ac53a789f616e29d2c6e10e1d4e8e3dc8886a74346dc99a539f908e1ecc91b539d8f1e1db43a9539b820e09629ccd23711894e5e8db9162a72b08ac12b47b58f6a1eec3a942bb85760c429c9c77327231f543a9538f875a2052999c109266617429c6c7bd11194e2e0848252a713470428253879352252a9c2c80b100a1d4a9c1c8c50ff24de42e95381805a08c6118812904d14dfe1138254a6fb14b434252e18c7e4b842cb537b912a275a9bcc9c5127e095a9bbc837036e12f48445375925246dc4de9339a672094a986c07b261a4a629b9c76d22ca4dc63a1884ea6df1de4289536d83e208829b5c5230bcd4da61138248a6cf0e9c8c95365813607bc4d3536390be20a29b0c0510a294d7e341821ca6bb1b642de535b8ef214628ffd1ff0b7d4d660848256a6af147c9615355823e00b2095c5190eea16f2093c127025600b24cec07113394d4e49a870ea6a302a410c534f90c223129a6c0a904410f961f28828a69719b4340821ea6931ee43a953478efa282a9a2c0af2311469621791a5086d4d0e3418220a68307b4110533da67a190a99fd297267b1ebc99dc9e90e1d4ce633285cea66f13ec2b153358456458a999c6bf04a547b634d91eca66301ac189532f9256091a984c0e726114cb603d8152a633147498c532b89f61642741c4fd0dce3a0c94b532980a2145a993c1df021208244929166a64b147c084932522cd34fe69f8642a64b26bc2a153238d461c62990c6e9036a20dc32145458d2e20ac32c84fb10f6151298fc6d70b7d4c76160886f0f414c6e06f85bea63301ec2b153178f7a1ee428b531580ce02ca989c0b3003a073a988c8c50ff209642e8930f938624ea986c7a30a854c2e2db80510a314c26377892b136e091c35f8590a60f15c43a953058cd226c42a153039faa0822980c7cb0eae1ea497fc7ed25fb27844fe52fb808e02ca97cc023039d4bde2a289c9939218fa97ac9bd0ba5459e49c89c122cd4bce3328540a5e3462c2f1857aa5df148c2f452ed8a3e173a975c7a70e6a27f2974c04b0a294b9e3b9888aa5cb15c436e51c783f6471a51dc0ad0d521ef495e45cd94761732971c4fd252e163c970c9bb13994b7e2eb86dca54b1b9c27e92a5252d07ce0f9802ca5bb09a411984e0a5b71de428b52d990564b5e3f488b690af15bc2f3485190ae1cec42852d58d4a1c72969d15d0c8a0f12968c6bf0b9d4b3e4e889c6a59b462c40a52cb8d461c52964c76f0a2d34fe69f8208a58f1bcc34d8714a58715ac2e652bf8dca4b0a945d1fd2402073428b524b8f7a221a922c67f1119490602a8516a47f15bc2f4522f8b361b728fdc6f50e2915863de8560a3e3148c2ae51ed8de61c628f1c0470096194a8f0c06d0d09474628791fca393148c2af51c783ea) (q (ReplayFast.packedGroup 6 0x391aac7c2d10a521e6c2f7558d8c760b3aab4c7372ad122963a7874b09f22292ac5c3110b460c6aac4c0cb2b0f019c09855858aa2153c18d934780ae4d1aac1c5150a264774025876f06352e4627e8b90ab0315ac28f89db91ee276aabfc46f08c634eaabec053055155ee2ac87c4aaf30e8c8d15577819604c2abac19f07d955ce16482cb00ea18ea2cbc69b24664b6ca7245178aa2478c28b42bb81b60cea04bc0970575164e2c986af0b2d55c614c8362aadf0c6c188879522c94b262a792c8aadb1ddc154556b8fb61fdaab4c7410fed149e293809f0ac5559e08485ceaacb019c05855638e721d24426556188860fbaaadc77900a2282a86fc73b2ab5420644a88931b9d41be86f906f07ea4202222c447088a1a1239dc73b0e921fdaaafc56b26214dee380937aa6ab04649aa555d8ef60aa2aadc7731099556629585eeaaaf04942f555558e0a148c3d55553857e00b2998c31b266202caaa8c5f51be9553e5458a8f0059553612981010bdd552e29194e8aa9301ac05a55478ef6213aaa2c5eb0bde148c311554381061512aa0c8311066356aa9fc285085d54f60838256aa7700440098130aa731a8c3068f98aa6f15ac08482532a6b4c3c2e7486f90de14a48cd5533aa6620cc4188d46aa67353c41a8e00aa630a64188552f89ee18ac34240f781e203dc016552b87c254aaa96c66b0cee086aa95c1eb034d54a6335867704394d7e337935eaa4f0a2c143844eaa4b19d431683ed089d548e89391290b0a44b2a90c5650abe1dbc505551f80ce011405a49c98c4e1b9c4ea453f8d2a1bb427e88310127272429f409181220004049537b84564dea9a6c1f12699547621b842f10460fbaa8dc1ef013a086a977c60f25dd1b6630887170cda19c42f486d904d14f2e37393caa9230a1ca4853f585da4fd2a1fc2e1287d4a5637792949d071a2c74152a58d164a92a5ec2872979508e0239422aa330fe4a17533d8dc24cf2786c4111e194e6e0f4939aa6d31b949b455078e0e541aa71c77929c5507e3cd941ea8331bd4a0c540d80ea50329ebc06927ad545e3529288a6431a3c990429384fa0a4a508c03d14214cfe34486e1267d539634d94e4aa2b0f8c91255138f3220523d5c6290f5517868cd87990bc22052a88d1b70e022254743822b0cc2275a978c6dd01ae4bc28dfc56b237d543e21b842f10462132a86c23304d1542e13581ed04423f0c92e55098ad650eaa83c62b09ee1ab44308684a54313d427c92a0aa0b1a6c37991fca9f713e43a584f70e8a1844a7d85e8aa071bd438c550190c23d22a7fc4f50e9e1cf4350865323fa072c42748a5914a1b72106c20d0d0953ee09288130bcd3ece4ce83f520e1280e7d994fb140643241758fc48947128c36e54fd8c024b82a19d43306c94ed637593b4a9e721b4a7954fb9f663f3c86a82d921ed505e3709417274953e61148fbca9ef1a7c32954f58d5a18ac27b886529e707c434254f183da3f8a8c0d2bf230249ba9dfd3bf04a94ed60db8227276953be25b81b70dd62512a76d4ed07ea0fcc87654eda1c2101c89c54eb898e0a6421854e9823215dc2f454e7a8721fdc3eb88c4a9cb1bcc32954e38c9e14629a4c7b326913ef63478fbca9270514a4948eb80a21dd447554e189ca0ae422754df99b6335c4188cdca9bb1ff46fb54db9c96394c4648e54a9b320a43a954d78fce1d4a8fbc06123ed53561ee84e6a9a701ac05854d1a1521e9aa67d22d28a553360b58276a91705aca4554cb8f2a0b2aa64c81d07b5531e47e895ca98b02a413a54b5860e52d2a54c94911fe0222a3ad4750e0e1c0ca5494c39cae2344726548f86620cbca5e948f059d53063cd82cea97f156405a54bd8e8a0b1401654bb8f2a0b3aa5cc06b00ce0ec2a5bc22924c9283e3b08a0ea96b1e54a59c06b059d4a763e68326926b4a7449a92bea9631e6c16554af91121f02a56d1d5132d52ae03882c8a9531c1c38194a928ea235c72754a9919651d2a53c1091a3d344e6898109160552963e587eca9473c147a082d51e39523601c8241291952463ca9490a94301ac166549f80d60b22a4ec06b29371e54166549982820f12a4bc1ff0111525609f949380b6022251eca3d11795246166948f80421d4aa46d1d501d1522e1cb813682770e7c09d548980ba51baa43c06b290b1e6c166548380ba0ada728c8cf11b22354728545b8e0a1c24065945aa903041c0858c94a8ff1f44193545b82ba516a9fac75d0f024fd4148547d8f021ea2a3dc061070651baa3cc06b005951de1ed800d13f151d6383870328e7383c70688c91c0951c63c787050e0e1f5440851f9a3f20acaa37c789056951b63828707102d51ae3e89442a8d31fcc3a9546781aa2062a32c9e7274950564249414a74b1a249d2546390e21202a30cbe128bf337425a8ccaa8bb277c4ab545b80ce04caa2cc0c728af0dcca21d443077951563cd920ea8a700ec147413b8e0a1c2406a807102753d26356888c9e1b102420690ee9dff3c347a482f11dfd3c3617482f71e19514635486ad016d4f5e10693d6a89f00d48ae544d80ee01c42f4544b8ec6511ca24d1c50fd951160619444a71f1f543cd85df271d511e01d915ca88b1f441ba83c128874f14193543f80c250faa20c3c1241a03aaa1fc78323ef0ddc1e091f705691c7e38f87290fd924064d48900a87b) (ReplayFast.packedGroup 6 0x5a8e90882a90ee2158ab50c0d506751f1e13787c6a15f0c6c189806b05a14236857908cad3f486c39394830e560f62480c75b0a7602444808504ad3b234c4638e4ead3755b41b4569980925a5e3b882a8a1431ff485056958c5e18a40eb569390f23e22b48c82307d14cee37680e726764f0aabec42d2af95a3e02d8031027e0232b46c14b1f5d5a2e9389232ad13019c059801302695a1e34b86650406150a32ac6a10ca93bc677890e3080e44ea778c3f307ea43ba777ceef1de21b72b42c6e909765992b41c2ad070d5a062f385eb0a5604c2b3fc85529ee213ab3ec039048203a2b3dc2ed288d59e605f80eaacef01841bb82b4aceb01ac17f80b6a11b423417b9094a15f0ba417890aea52318ec9be4b7796ee2e1a8f8c1b11f99181e30391f08ba315ac2fb810b0ba24a4493d5673833a073ab38c6292ce1555695a95552ce318b442a52dd84da07b496e566f815e54e2b07c6052c1d1b66267886d06761f8c46246c182461b6413786c70d9617a434082688d731aec12941398d821ae409c8252acdb227c46251af8ec216348d7566b80621d5c2c6853b0a0959a624e881887cf0f9c1f4801d0e860b42b33c13d2a17588c702541da93a113a117c2292839045608a822f2a154eb69d68432accb06cc7e6554d83b61a04aa65663950e59860f888652a4d597ea1b85beac371edc3d89236a66726f48db9332a7530eec9d4551f803e0094098551ba69222328e8c8450d3e474236cc26f0db14f3634493cca91f1a24b0d43e590d20f929e5c68b2795284e0ae951e8fcb1aaca8d42bb8fca0aea500c443073a12745008a13067551de143948e85070a0ca3b54358dd650d28d7c03d235d50162fd94048b9b17cc2e652f78d164bda69fc68f1a7d01fe03f8540acbb15c43f3565b884659464118854a48b19b49224d218212041c69054658bfa5944a3256598be24cf2b2bc89f269d595618283ceaca7021494956518bfa58aab27c1b5267959369a48316ac971dec42a564990c62232b23c7b1111959163b98854ac870cb41e48368a08b228445193490ace218c4454ff79fee052c82256418c5e18b41f54125901e0492b1fcd8f021e342ab1ec10f04b158ee707963991923832aacc56f2ab158deb028ddcac6b182c0c456339b0258c622f8cd8812f0f2c04b562f8d3e485ab16c021004e13dc09885e8ac5726f48db810925a3096412b866525a156c61dc8b0e9a6b34d45bc84571705552e08395b08c1f183caa545738ae60372a87d50f06d54eb69d6842eac47588c6ee56298b7e16ec2b78620ac4f07c4a70562581364a9ab11c605163d54fe145953eac4302748c44125824a182cb0fc56f0bd5587648e89a4ac371b8431f56198c5e18b41f756178bfa363ab0ac07b043d49ae382926a8a2314443294b31821e2cc2999c109266619942e95613845654f2b08c56f0c0e4daab07c08302b1583603d92a6a67315ac0849338822f0f2c08b8184a49f19dc0f7924ea68719bc9a1560b8366190ab04c0170052073ab03c5811391196690086590d3a4772b02c5f91be932c63ba8a0a88db32c45b3846d16f132c623784771961580e02981d6a9c70154a71560187a2113a96dc99b12ad2e4632992db24012e3e5c88b8e96c311a4239847516c108d60e08234a5034a0490055ff85460d8aafec2df291157ee8db8e86abf3203c9b555f780e20b3aafac7750ee647f2af9c04d03a157c603d9292a47f182c91f532b8ad64caa3d2c7a519b14ace9598490abdf019c01655ed8d5618542b255eb81ce13f451355a387020caaa95c03505292cd662c8c4909fa313a596cdb52b4636f2594cb35165213f45964235846a54aa095c12b0b7157a669783b91675579e05483cd04420c6c18881ef27794d8605281c70431348e2d39360960f348c0848b06ab43568412b55e587720562455c8ab13a9578e4ec898aabc315bc30585bcabbf1d7414b528395162a3c941954ea6b308ac9ac55dd85322d0aaedc58d169957660388130abaf4fec07f53578be64d5a8ced19d15bd4a0e11b92828e2f1a9c38b55d5846e1b72287c50f2a090ce62b883390fcd574e25b8c30aba3176c342495b8ca6256c9005375821215ac9ba824aa66f147499b55cf865a0d9aae6ca0317cd572e5ec83bb15cd2dde22e846908ea2dda65dc47308d232eaae4c4fd2b75571e48b89ceab8b24540ab55c39b02118466c55c19b02115c6a555bf8ad656b2adec60d1bb956ee34686e70c7d1eae1dd8cf48a931c1c0f8886d0f5615248c455b98eea144aadbc56b0a3e17cc08785cea68b07c49a2559d8d465672adac7e50af556ce2fb917eab630ee40ab465d821215ac37687010456225412b865d126e19844ea55afa28216348104905920a022298cc4fb263156b62fb85ceaa8319d446252338d3648ca41ac8352a82359aad5c6a30a4618342af51f589ee47d269ac46f08c634d2ad4c91102ad3fae3008feaab4f1a6c9fd8596a75f183429186a3275e54e2ad2c07b2a71241648288faab4713f46e155a1a372055a32ec7010cb954de43688c48cbb15ac08485f72a6e094c32e89d5126d567e308811eab3b183438a559b8ed61efaaccc56b1391543e21b87732a1d5356a6a84a6ab2f0c741b15595815a1592961c56b137a275c32e92c2ab2706342ef8184ab23013caae53718e6e4dc241ad541106a))) (q (ReplayFast.packedGroup 6 0x87a2f5c8490ca9173e301961722ee362a27fd72f184107960d4926c80cb3604032974d1b25038e3b693cf0f85032603d89a680cb30840648b0f00ca07b413684d51aee366487792630be21b2c37a82691b16137408080e72b62504c9e140c99842019413684d51aee08a46cc889521de17c491e8d8b0d82363c2b586fd04da07b4b5791ed27ca1b2c6c88d8704d2272428f8101137e173a032cc21151a2a2463b974b1b263604aa58d77095a0194587923d04e2362c6cc889511aa365c96a91ed27ca18446c88d871b1e189c071406598ee552c6bb974b1b261a9c61080650be21c5436386f51b32362c07385f70c025d446c78d872bf2342a032cc211b02552c6bb84ad18ee5d2c6c986a7044e01940648d0b23f6362c37780e704964dd44948d8f236e203c12b8101276217aa064cc21044e46e4073975480cb552c032807f86de137a032cc211b02552c6bb84ad18ee5d2c6c9822711722a34544807f01ca039c0708d8b0c2618246c38d8f0a3e0424b159395125224dc49d89891386174cab387cf0d7a1abc248848f23d20c9c0ca895d12c623844cd807d03ce490c032407f9b02552c6bb8c772e96364c6cc8c21095a089c5468a890de222549e18929125a46dc4c3962b2a2226bc12b8e870922363c06487d30206196c33281e5064e1824306895d1b16361c47084ff00fd552eb1f8d98a37354f48dc954aac7f58fc63b8d812e96364c353973ea6eb089c07385f726e95d0e99c8928ae7f308425d86f1161e089cb9f8d8f2832362c073824b125246dcba1573f961e5cfc2f885f72eab1c5437a8d8aae7f5cfc5878109113e30841138861269e134c9c187f91a1656c428f85d11b0e5d4e8b88d8aac7f227c6108c771b025d2c6c9822704e2366446a8d9710c2134c87793e50be218446c38d8f2c7e147c9c15751ac26239c9e1574f80f60a64ab7574d91ae3662ba5cd992e93235c6c05747908221147f657458152087aba1cc21044e134c12b81071a155d064688d9aae7f23546cb573d8412190c041882b2462361a2bdc7df0af55cee46b8d92ae731aa444657378ede2212b9ac7370f1e5b72b99c57f116d5cc60f58fe2ae5f24acb96d2ab1b315cae3548564ae53169ca0757278bbe205aabec77b2af95c96005800708760f6439582b6ae47486c8eb91bb0e52285233cc6790cda1a0433993cf061e15343e15721a23243fc1be904e93e727cc15a571f8ed61fdab8ec6f70a1616da35bc93b138624e4380851f021e1adc2ea5187815e461ab41c3b72d055c6e0f581c11fc55c6670588d31c195c5e9af9343035201ec74157158c3e194431040cd819a03fab89c7cd24515c460f68268ae1f5014129570d9a5a0ee459c55b1ab62342ab85cad111aa2b327d6d001027e3eb2a99d1cd01d953ce38394f2a3c307bc8f04dffaa6638446ff88371a9954ae3b3952aae130a1c14483b0906b20d47298d65106e3912a89c6852316544ab83c1f103da137a927c1eb249d5c16073926d02a658360d4960cae07219446e49d39266274ab80c6a704e24d32b7fc791279e151c28c869f0f8928863e187c110ca2882b7ec68f03be47c420593b4adf7239c94356f985de0b8c86356f7a1fa0b5c87356f587f2103c86c56f386161f0a97bc60109fa4bdab78c51f0bf604249d956ef896e089c95192872bf7196cafd8928a50f1bac94356ed8d5a21840f6870904da498c36286c90d961a149a7920704d15bae13690eeadd31ab49c656e78dca25129b1c7530f82159c42183e326c5522e131948aadcb1d8ca2356e383da09b4a8656e18d3221fc98256df9f924b0402381d6adbb21544455597845212d49e1849101be565a9eec51f27b95b6e0eb821eadb3225425a8229091d5b5e14c85cda6920c4a09cc7010a3e043c09c85cc8d731c044e089c511ee24fc35c56d5a5ca1d4ab69c6092c3d5b461b4842706cd263603b82cc83231a944d1410d863a0d9a071c56b0dde089c38089d70d862754494893f131a26fc12591e9272a3a1c24893570072038c0c8810d09365b3e4748960ad9b19dc335821ead971bcc8f18596ad931dac44356c781ea03f40165229a4522852b62c39f0f2a483aa6bc62b0c5a1b4436994d6a0cf419c8308411217d419e204840b20cd5b0e3b78518a9b7161429b8504a277475c4f250ef8d4e1c72871c43913dd233646694daa10742d480190bb141e429a699c7cd06510abe3ca82af059e01d43424d2ba38a0a5a68acd2b1a6634a446a8d149a67235c4698d189a5734cc69588d91a3510661dd8cea882b163457d44138bde1872201c01b002602d21ffd0ab05aa426a1fec3fd0826100c20a83fb21050ff61ff83fd21de101486c43fd87fa105c87143ffa0d241ac1ff90708807104c83e84032111104e20c8413080244eab60c01b002602c2b5fc19503755af640e83d8ad77006c19782ccad731d7414a569f88765a7ab5bc2d705295ad64ab8963056a001c19356b3a81e41fc2af56b184de4f9212cc1e904b14b2e30c92caad5f09c493151f58d5647d4016809d0abd56a603393f6a667042499995a8a67326f48db822726711b0630886c0837306540dc56ad8ef24ca2b55c42522bd5aa635486a50c455a9e3b68881109d394658283bb1a2d23367288e0f119a3812b52d6a519e91f96008801d03ae1f920cec19d04715a9667b88d319f1) (q (ReplayFast.packedGroup 6 0x20c3968d810e06003c5458a8f08ce34dc46e88490a56217c4308863091207340e28d9b0ea6096c093918b1a165a243fe8fee92472c3c0328b8509fe45c46c380830d2e36040078c210dd606ccb058d3f139a19944d885430f4611d46cb86a5111a36644309510924301945c284ff0dea360438c86a508ea365a396c4ff001e2c3c0328b85184231dc1398fa923da3642328c1b30d1e50d22c9c0e70de61a6c94a892d124a08240d496cb2b4e3e5a295c8492c5d13feba58d9284a7006c07f4113a57e279c8db93e2801f30840328b85161e20ac0078c7703be089c27f81130106361c2958d930dca4afc4f389e9236e24ac4db938b04a6363c080813f22ee0784123824b1b1636440d4869d0cae13ec6cc88b30b2514ae5878065170a044c0418d8700f613fc0078c7710565d4c610822700ca2e14073852b1b2206cc3478a2703c213ec49495ab2672363a295cc2101ce1bbc1138065170a077ca82923309f606a4984926d126e24bc39682531376363c08085910ad245d2089c4ff1842003c63b822700ca2e140ef882b161e27c46c881131b161bbc073852b2a0a48cc27d81a9261249b449b89ad124624bc3968253041226ec6c781010d2e16447f58d870ad245ca295cc2109fe003c63b822700ca2e1449a8d9282272c3c0078c7709fe27c46c88065170a077c4158c210ca2361c34b8113041206a49198cc51b2626bc9f94113961e003c63b84ff13e2364441586511842089c0328b8503be248449291b713d64e2c12992bf1b1e04040838d93232e182468592330a564bec08949f19842089c0328b8503be1bac0d9868f041224844918925236e24ac3d789eb271607849369297257e363c06f8d8b09f6364c2b786f50c1216e227fcc21001e31dc1138065170a077c4158b0f09fe27c46c881b30d1e08244908923236e24ac129814303c127c6587882b0be203849638d9289ff30841138065170a077c041814d028e361c1298937125607846c880e10ca2364c6c581e52465078637581b3048d03963de972a801f36040078d91105636644188d9701ca5cea0eec86124610396a8b9510801f13fc080882b184201945c28b0f146e364c3498d77025e038495f89eb13e236044d78925122e56c4007815701ce362a070c6050c06559a007c631105630840328b85151a2a242be8651198a361c0d4808302aa082407280e10cca07740f09687001e15043ac89a90a1135de0328b851b261a4c4158c21161e2a345448d8f2c2e5c5495f89e713d627c44de89af124a245c6bb81a91d0e362c32886f71b0e020ca1d851f2526583c0aa82090a8a15b42e982f70eb21e043d380e503ba07849d54e8780ca2e1461092bf13e2245c4f489b713ce26f4073856b2a1a56b4a84815509f614746c3807b0d3a157a6bbc065170a3084b0b92bf13d624944d789e9136e279c4de8d8f0d2620ac6628d8b2a1a542427d8d870d3a195a662c82b00ca2e1432886f72c5e361c6cb80830a8928de51b95431b0128de4159505246606a427d86f30d3613fc0808c21161e28dc122892f0e5a24546c7812f1b0256c40ab85f10e2928de415950509f613fc0328b85161e2a2c5478a370e5a363c094812d2d1634dc2338d80946f20ac6109233035228dcb968d76946f360458787090de620aca829233046636640328b851842039c6c5850f00aa1a6c31484ff15162a3c46a8d9708ce11c469b8cc5038a0a64a75904507c61b74941857100ce01c4b2644ff905613fc92584891b2e26ce6c0866791aa3662244cb0f091235dca82923300aa13ec379869b0cce1cb46c794190e2a22f696488868ccf3084afc9232891348cc0d4950509f630840328b85161e2a2c54782331b023a1caa182450d62039c6c586512b66361c6c78697010617ec28f8541135626cc51b84890412199c26a84d11b36342c3fe88bcaa87550c6104e8784663604a8284fb0de618a43848b0f15162a3c49789bb0e5a363cad98d8b1d0e5b4e2f892c69d0f308407386ef0b2215a436e889f1d0d3fae0328b850a3a148c6c386971fd556ce37986290a1e5b4c93591970f32159a396c92f137624b44d78065170a3084a868d8b0ca2361c34b80830bf61cb2a86c6ef01ce56ca925c4ff10562c3c6c88d812a1a36644188d970dea362c6108065170a06cc6cc84bb01ce091449689cb2796361c238924b1989543627f8d911b0220ac587950d1b2e1a940328b850d1e30840d9870915162a3c38a85f108e222244438cc50cea217c3d187bd0f724d246c380831d06362c30485711b1e4a4c4d6892b253635dc11990450db958fe1229543897636629dbc6ff0dd6189c114929b112e4edaa86cd911062366227fd5431b222c3c6c985cf09fe35dc6108065170a06cc37286930e1e27ac49289e90f5e360413d950d03b61a0c23a84711b2e5cf466244ff984201945c281b30dca1a4c38784ff13d157e60d4972c8a8b15140d4820910f65a1aaa1d5431b01559e6c586511b0d550e6c98b0f0b9e30840328b850dca1a4c38789eb135e27a449595431aee1354ba05543905630840328b85045212b48f492950352362c328962f0dee361caa18d96aa9746dc9bf40659b020194743ce871b3554464658d9a8b9f173c3028d86a4871ab408a50ef84e243ba743c8cb1b311f4e10c935f0ab23d2235ec887251e1e8cb8b40a5814a) (ReplayFast.packedGroup 6 0x10b4329474ba6ae26fc4db86ef0ad61bf427e850b139208ec2c84255955609543a58a9695771a3c37589370f5e5a24b05474b95761d2c2678ad4958b089c12b474b84aa2a5c3a584d315891d2eb7084df159a5b843a587452d32139a51ec85d147a34e2b70caab04aa2a5c55d84d515a95aae0559188ac2b06a4b0a569f821e095ab4cc89f102a4d3aa97c4f509f2185c37a80fb0b71541e2f8937b8ad64dea9c5c6e524e54d4e13581ed24bd4b5e46a8ad09f671aaca79425584aa5c2c555412182425c42778c62b09ee1a84a79425584aa2aaa565c3ad026926767d983f913392b0e778840b2de92afe9a9937e950b02a405587c2947f17cc9bd48a5a2e62a7a12acad104aa293c535870329ea003c5358acb14d22afc51f84af090600ac013823903d22254381822b090613d427c862b150a297455c938b0de21bd449b88a5125628b49e1951701be20ac96b85be947f225411586fd0ad628fc4e4893722c528fe376865d095e2b0c27a94e50de606a4b578945147d4dee376862709fa1a2c9bd89b5138e163c456863e95970954527870f158b2b5455dc8cb15a12a16522923d157124d613589348e1f07b4a83425584aa1c3c535cac911ae2b42387c6a52a5e17d622d800e84ab29a412a88d7159207fc8b98ac30b9e297212ac1ff14d609548b98a610b9e2b1212ac0bb236e279c0ef8abf15961a4c2fa8abb14c212b42e786e504aa2b148f881a90a562a122fac5f50e1d5a2e7de96899056545a8b9c4f5003200aca7291732a09195e4248656a9ff1bcca7f46578d42195a7d9c99d07ee3ecab43c30d2d3154be432870903f254bab32c1a91f91596e34588371fcd500e113940326fd1b3636986cd0d0959363e587630fd64714a27563f90624ca2b17cb3d1946042471e51818dca4602b0ed4092d2d585e72a960f91aa395aafcc77b2cb5571e13183a32b0d56ce0a783c4ab631f34a1e5567aace349a35ec82b0d793e4e0a08f92a7ff032c9ff93f697e72fcc5fa84fd17f156b6214955ca4d3072c93455679a5e232469849f984fe1e244fc554f9f720b7c86353bd86224ef418d493583da24d2aa1c9c326ad54460738227237154362ed88168caf072c32b5509839614aaa64c0af22d552764da8594a64b020c34a81df10fe4c92244c10909115216a0288f70d764e2aa2ec2272e8649b2923c697248d4dd64e889c72b914d7e376856b0bee4ce40739375136a4d7aa1dc463001d4fce2fd9324a7a7184487753c1ace6004c0ce53b18dd649ca9d5c6ef01ce089c9e09162a70f13b46c35291943a4a42049c68b09fa17cc28f8092a70306cc04193cb2b8e506a9b5c0e72ea14d7e4588594a653089c7de5313802e58242cb5309a58e54143b7854f0f850956113936911ce095297dc8650d094bde40d844ea5a30c1ca4e52bf8dd23a1a94bc8232d55427684e82f12115473e8e78208a507011c98952718196456a925d1c5052546ee372822726a6458a8c3c0a904ed45ce42481cea08b008401581fd2a5d3fbe34f888c9fd72184354961b11193a1e34586429c675be47e04d9b8c2a16f26ccc92b2529365e87a904306fa443a6c9c3ab2961364602a85149b1f1bc425e91f09b171b9c97b4d878dd659926bbc6ef26e934fe2fd80832dc11c3e371870e9a6f0fe4b5e4d0b9a2e349c681c8d71a5d33162d392c898ef21fc3d64c218ede4ca25f6c78305ca2fb25d6c39529092e161028033011d2c3e3c187a928ba46ea547c281018e016c46d4a8da6be3d22545c0411a052a260ca969e936720fc020863d136528de21c83ee94630c149284a27832a53224f9c78313e527c631e803d143628424f5c58d0c7a2eb24d9d61d037d26b64ff895c926b02a48b5492f91aa38ca491c1ed26c2461c110821d0c3a026c0e0938092430e4caec472d8d4618349d8936a8d6326fc49b92d08c0f1aa4432938c8ba71da428393870525142e28593ca8b9f1bac0d984ad1f9913fe43286ad25321124444448983d22174b87425b8a3e17ec2e941c59e7a10ec78b40e19e7e22cc7a7406583664a5a007cd9901c2366427f8d811b3207146c884890d921bd46c5825b2a2230840328b850366003c9a793e525aa1fe46c386112796363c285c9c7137a4d5a12dcc2100ca2e140e28d911b32096c00744899b32122427fcd9711aa3602244c00f038a36446cc8065170a3084352871904b709bc6c0968518ed07166cc800f00ca2e1427f86f325964b1c30b8d81119623546cd8d9710c2096c379869b10925414b9b928a81c35d246c9400f95162a3c58781c50be2003c9638d930b9e1814301961701c2361c6c5856f0a465844285869d0c8e1bdcb8e86070abe16e43b987d50f1e478c03380cb0ea6553c938882103365552007cd9109fe3664610848900ca2e14347800f18421bac0d98643139628c44e78933038a17c458786b1048a22dc06f80e70fd2362c37a91710b7a361c2b785fb1b1d199e375960a891312ec6c041c59b0201945c281c504b7119c69b41c59366365c5878c21038a362c0738d8109fe003c0328b8504b612246c8868f27a6273c499963e891313fc4d98d970d4a071437992c7109248048fe81cd1179096e3528065170a30840d481b31b221bcc4249200838b36040e286671b2d07164918d9109fe1bd48e8869b2832363c3148921161e01945c291711b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x84038809b24b70c5c1a9829d0fce4952836c26302d60e5c592926120da139cb3684dea0db098c1cb80d702d609cca458b2504ee0f3c35391b90bba49848ca953b0e0a07c43668685233654dcb9686d51242075c6b292a7061221442f1c5e309262672490c39702d60f3c13184c729aa0a641a183411241384e345925a9c0739546f7c8cb1ca524860b5826306d6544406a8920964b05ac131827320da035c131816b072e522c1d981012d02139c94c81f12a7209dc96386a728325bf4ad28def1c062c947098c4301ce1a344188227286a095c0d4893b043e245499655a5918e2c8c68d8c411bda089c073953d2b4224ec30089151bc256940a956fd991e231c64655399a322c846458277187e1a9c11394192a7a37ac49d80e7122a56840a9860100f654e46ef5681a0da035c131816b072e522c38282772e7e1a9c1e7871523721b1c36493b5118a1794a798685049e083c18b82992b82382a7ccc6ab015e3e62b37c451001d54461cb816b079e035c1b595c7062d41b606b826302d60e5ca4583b3020209cc13b86a7079e5064b3791b920d94ed633f88c30bcd46e6b7e888ca0db41b49da91b911aa38729dac8d5167146e68dc88d5193d46e68dc8d1d17f61804a169373844e56828dcd1b911aa38b28dcc6012a2241c646a8c5ea0db31847178ca1167634bc70f822701ce18048dc4f0d89ca3c34a6a88510bc64682786c4c709262144b4045e3a0e23c34835840f211115de6f084fd1c01035e131816b072e4654a9d83cf061e0c2c06b85e309261264263849704e609dc35385770e221bcc37a81d726964a9c10f952109ce076c9b9951710565cbc836800f2e6e324c7138e15189a1a2c9da573788a237743008b1eae5f5cbc6058d5518e62c346a595111a095cbe6aa8d510c022c329b9d3732d0326748d0d6291ac9465600e8023026115de0b5826304ee09cc35383972a76522c382857709ce4a9cb4a91950db915de0b5826304ee09cc353948b0e0a0e5cb9f973b0dba46842bb81308bc705ac1cb826309be139413b85e30cd65cf22f1c26302d60e5ca45953b10ee0f3c18780d70bc609dc8b684e509be1c1413997070d4e113c34292a7033e01cc20e8827284a075c37986dcac53352c46a8d668bc7098c1cb84e509be522c36b85e32a6d494e36b9536a34301bc03991a122f5469eb148622a0e33c34203840b20e145ee8bd91958bb21c5206bc39702d60f3c185830f2916098c13982770d4e465410f867700de509409880cb01aa035c1b5876b2e5e5a028cad73702d6098c13982770d4e0e5c1e7830b061e54eca4591950196035406980d706d61dacb9796810da65cfca6a9694a32b05ac131827304165cdc13b86a7072e21dca4597430396465433a973f24a6139a8cac39704c605ac09880732e6e09cc13b86a7079e0c3ca9d948b0e0a1a149e796fd2e821b1c38886f5232a179ca9088c30b66469aba0c3972dfa54ecba0574991de1fbaba1c397026201cc00e953b0e0a075cb4a919b0de64f3cb7e97418e2a1c142ec86090c1a128c07f91a6ae7f1b4c33a86c502d6098c13982770d4e0e5cb9d88c4ae6f05ac131827304ee1a9c1cb83cf06160c3c43b948b09be1394b8392a710da113c40d95172e6e5cf636286d32a6e5cee9308714ae6f21b438294f3256a4f3c039959b0262032c06a836aad0309cc13b86a7283209dc1398705240a1b2438886f30bce5a0433f934b0026008ca7381d729aa1392b97c76b24c25c5438a572d89be54dc272572b86fe0c92b94c4a30d0a45b68b684deae3b0a4c87b9144ae2f16349f857158dea50e2252c7d106fe1292b7ec86510c2139aa44c7d106fe030c252d48923ce0c9a251c4a509455b2e0a6808c975b0c0c5d643e788860ea41f34b31966e0ee46934b07960e041c59856a78a264dbcb9b55c990625722565c0cb02c6177c0388acaaceb1bacb7e4901806e240299dc60326754fc602193f0a92b00c4a4a55c781aa571a049c6e701252b3634b8acc8ba7010c2e940658d1e0192b34c69b2d95536e3b094daaa4b18bca92562d8ed25c52513c405144d579e0b19728ab130574ac446678d1e199a545c765151556d6024967490432084b535585874a59a25b0c4f916c153eea7d825481b7036cada51d18dee4742950d2a104a94d369a695e6a5871bf49615583ab0a560a2a4c1cb0a91549633b9524a5c71b9c9714b61ac5a0952236cb6108d9569e37995a6ae2b010c284571191ce4a52274c4e905a201d450e570f90c61e547a4570b8e6e1d0c43187b32deb3fbc42a4abf8dca2afa1f2c8a107c9540e102808ea8ab1f34061899f244e26a48eb8a0d121a0ca43f784b501d93a063ad858d1d0228429f8c76927e20a4a5d6c06b17594f6630087eca2df0eb4a2a50f78ec6457286ac373018e4a72864d0c927b25b92864c03b0b12050c07550c588aa003a288c6f70a213f3e30e95030c413f167e7916f05ee0bd47e24fcf85ba0b941718fcea187430c16b82dd05ca4352861d0c305d20bc487b50c3a18a0bdc86450c1a186163486054678ec6513a84cc3a728cd422e84583f521315b8643d8cf6ad33003c1568cf8a5af0a649de41c383ae00b40f781c284ab095496b8aaaa34b0a648d2560b90b64dd60f488f7127234e2993c68d0c4e1bf428f9374959b17ec99349d190b6078c4e84a97a3fa) (q (ReplayFast.packedGroup 6 0xd648dc8f36845b01fc74b931d0a2a3cc4021894911fe2504393921b05ae0aac146822d1e5e19a443e8e7300ba520c15887891e7221cc75983771ee521ce7398f3114f621cc7b9c3551e5521ce1d9831115f221cc9304af99ce63cc4339866b1e66157c29b815115f129ee09e8163011a14dc799487d8cd20d54795887d05660ac4395800900c20f647598f2d051648e243ec3771d665624439c2631dc919a61b782b305621e240308f39075e3aca116cee5095201fc74b931d128e26144a0921b05ae13b423c81ff22da3b3453d82051ce605c491c8eb300c24b141588f3506de0ddc795830f079d01fe98e85151e62010c4a48947130a24744a0872724360b5c13e822d00fe21cc79d8669087213b443c847a8cd33b94116827d05ae4c744a4894124361c9c4a3891d0a2a3cc4021807f09520a34439862f0c5a19a479683eb086e011c314917a90e70a3416b931d1282486c39389490a2a3cc4021822d04fa251c48e807f0cd23cb44ca862d0c5e20f44398ecd087209041f7848309da12fa439c28d05ae4c744a0921b0e4e252428a8f31008608b413e8947123a261403f86691e5a037c314883d10e613b4254828d08f621c4a874873895218b4362836b0ee659fa41ec6290c5e011c21281d68cd312a415586d50da618a431786750cee0f4421d844f094e19a4766804703a21e361088ee48f17011cb4a4669895218bc0d482412a3a300203fcf2f00fe3b922c5c87108fd150e28485810b1620f441d889510e621f44ed407f80f613cc9138e5f0c5a18943178e851d9a01fc24992e307de3cec21c883f0c7a3dcc0738587037e06f4100820700120adc962878d0f1619a44d88543151501fe15586750cee113c796843b2e4a06544f788e907b2120c030872b1d660acc131807ea5c718b43178493083e0fb27b9c629107e18f42c38b3302fe3cca742c6290c5e011c8bd422da63a14547988043129223fc8ea894711e62504393921b05ae397c31286291ce60174a1a8f730112023476681ff0d2e080c2998ee525c612a40e9842b083a3cec796843b1a6e2074a8c82b7045a1e2c47a898b0922225474252e39ce614dc799943501be010c146862906c6060c06b8b331d6613f4b3c40c59e6618a407480ef017e03142c692e31d664cb60b68b328a2b252447f932d1d2e514c4a589df05ae18a428a948b1ce650dc2a88f3526b61e0c2508f3aa91700ec16b86290c5e0174a1a8f7301123b340ff81d0a86b04fca1a545385ae012c02a8e731d9a01741028f73292a50d60a58eb31dca035c7954515a65a3a5c01d82d71e66145402580551ce63b3402e814d1ee514567998e971296277c4a488ff0da218a436294351e6a1e0c3d4852f02561452a1ac629286e5b0c739852f00ba5b2a996c94b13be252447f82d70c5201449968f35286e5b0c739852f006a0174047950303fe50968b68ecca65b18a402887830f521e9c297887b26b63cea98ed31d05ae18a43b487631e623cdc47594531d2d4c76b5b802f006a00fc7398ecd232a3b9296dcf35286e3cc292dc3f107ea59047965239808a18ac31780cb2bdd46e62769238a32b18a4317917b8422074253dc6750cee0a2c143953f2a4e3cb478a843b14f545b6314862f2be5437e76982051cf541b676782051ce93dce16c8035081a0814a5496b690071e24a3d92db10053c368ee957d23f9359617e844e964b1a2c31f49218b1a3dca434c7732ce11c4e2388cb88bb31cdc39c8812888f16247bb40d784c605ac1cb948b0e0a2c9493085d9088e139c26f889f2cda19d406b94250dba1c4413b40d784c605ac13b806700e2007c1318397088e139c0b58b2524c2137cb368675113e522c2ec849901ae1c1438883cf0946496a223d48b164a17642ee8705072e05ac2228d650e221c4c223862d10d21b7434281fb2849111e131839729161c1406b8b250bba17642238871088a05ac930972d1aca1c44304860d079e437ca9b91952a7645b4836813101aa09cca1a892103ae3c32836d48b164a3594131839701ae111c438816b0c1218341e791952a7641b28b6c16b232a54eca12906d80e2019c8368272a1bf05ac8ca953b0c521b74a12807100ce01bc139919b10d241b6a1a83169acb098ca66468390fe5a4a222c16b072e0f3c222828501ae098c0b58397164a4984a4585dd263a126434184e5053a48da341c445050a035c131816b072e2c94930948b0bba4c7424c829d0acd1266010802702611116a458b250bba035c2228499062e112c22686cc8933098c0b58b250e2609da222cb2504c605ac1cb953b2916019c6b2821704c605aca4583972a762c940338d65015e0844369844710e21774382844529e6139424c842f04ee18242cb885115861a0a6b2c2790c1a02ca341d629088f522c59285d90bba035c131816b072e4654a9d870504e609dc35387110c1218341e791b920da1a0c33a916d2e5245ec273844710d211349968499286a0c5cac4821106d659a49d690df0bc63592a1ac6a706120a648ee9547254e54140eb532da0da098c1cb8b2501ae05ac139948b04ee0f3c35391b922f6139c22688690cea183430487110bb24654a9d87050dba509404d9625062e0a648ee829d03ae213ca82517b84c60e5ca4587050bba05ac13b87110cea09cc35385d90d065ca41e7926101ae45ec45f9425003e) (ReplayFast.packedGroup 6 0x31479a83ad06ae3cda1d6c03b0a2a5ae44a589df11de1e043ae86290f961ea43d387ed0a5e21ec2be84fd1e764dbc79840c59d2e1b4431486c5286e0d5c7988f370b7e1052060cee51e5603040628e851d9a00fc0b8807f1e2a011403582e90a2a18a4147894b13be0eb42898f35060e50dc05a8f3106c215649f88f370b0a3cca289c2e918ed0eb67428ecd007e1454174828f128e261403f8f1500d601140b8852f016a02cc18381ff25c503160608f2b051a18a473980c51e6a0c6c10182078a5e14ec29e8f311a463cca101c0350a2a0ba4147894911fe01fc78a93f503263ce48b78eb2818b39cc01a82e90a2a01fc78a82870c5618bc1478949244e23fc06281931d6601c4065802d009a3b34101820510e5080e315862f050e01c4065802d009a3b343ca83611e6e1d8caf38acb1e62535c283876d040318f479d419380b6051404640c59ce600d428a82e9051e252447f858b00fe3c54314852f018a3b34215916d009a3cec0ff96c31e6214dc79983611e6e064c79c8acb29263aca0c9c8ad2c99031673980350a2a0ba4147894911fe01fc78a8795050e19dc33581a9040a087c43e8f310a6e3ccc06281451d662b2c79c83611e6e535c3b6964d115a3cea062c5371e6605e431586290c5e0224599805b09fa3acc56e827315b603f4093919c81833cac174858b0a2a01fc78a86291d2e00ec14789411292250c39391d511fe25ac0c982011ce6052c103852f01823cc43b796c30a2601542be8ecd01d608140038088818301fc78a879500761454147894911fe489c8ea894711e624744a087270b161da406082050112001c00480eb09fa06ea060c5370a5e12a472f86251d9a0314215841d1e763cb440e80c110762844438959b1e6d030629985390c6e13f407580070016030404496bd0492080c21f89d2840f052cb478091011a3acc10280091d9a10ac20e8f3b1e5a5af421c845b0b460dbc1de42018f2a3a5c1468629060e50dc79883670ed61f0c297855927e2161c79941939d2e00ec28a8f2b05d20a3c4a389851e6a064c92d41ad809618a49ad92e90a323cec2be877510f63cdc38f87a683273cd479582e90b160a34314862f0ce619d433581ff032639cc18d82051d9a10ac0e88f3b1116015443d8f310ac614ec670419383fe3a5c03f8f15050e1b54368862b0c5218bc0358e851d9a08040d681931e62012c01680dd02ca4c545998551029e3cca0c9ce851d9a1d7474b803b0a2a0ba4147894b13be2524913894711e624742c5807f1e2a397c31286290ba62844284852f0a6214d479b857d1e6605fc599814101ce3acc0de938f032a064c79c8f2d098e1e0420f8b3518561e9c79d882d0a8506b67428ecd0402081c0ff875d00761454174828f1296277c4a491d512821c9c2c584a900fe3c5472f8625036606b44718eb302ca19a40258f310c7a3cec20f8f2d075a3ce43c093f50f4e14c427e846310ea03b41ea83d911ea030444c898b09210eb61d682632a7519a601d851505d20a3c4a491d511c63acc03f8f1500d60a1c315862f005a4c5405e852f01d203b49fa814f1e723ccc2a8938f1e62163479b458b8a2a01fc78a86290cea19ac3348ecd107a39cc2c58f731e560ba45ed8f35196a3cec445887b1aba06cc6064cb58cd23b3401f858b1dca3dcc79582e90a2a0a3403f8f15107a39cc5ed8f352d722524913875d237207fc03582870c5618a43178cb5008a05c401693310a5e03d498e955b0a0e3cc298ec1b3181532d6434836697b718a41838cb503662f6a2c5c83d1ce619a4766803f0a2a01fc78a862d0c523dcc79582e9263a0c1ca1b94b5196a3cc421c87690c7a0a5479d89470eda26142c58852a63b19a47b98f2b05d23b3401f85151e6a5ae44a389851e564b8e79a925b90fe13c424051b99ee63cac1748515196d3dce41e8e730cd23b3401f851500fe3c545d68f391ee63cd43ae82f122f75ae43c0894b13be301a65ccf350cea19ac79d888b10f632e27b9c30300d62be63ca8a7b87220b3243ec62900a25b0c662852f10e73ccc0a88090907b145433586690cee01ec10f8ecd040a2df2334c5150c5218bc3b38e970076075c0e9804700aa07fc7398f3105de1da414a894911fe525475986691e621da428a8e9700760bbc14a8949244e01fc78a828d1e6e59ac79a887706cd19a628a862903a607fc33b866b0c5e075c02382211ce60bbc02a8f310ed21d9c74b803b052a252447f91d5292a3acc31483571e56052c0448091000e14dc0758f3309fa4cb228ac3f1081a103c1fa8ecd1e763cb428a8f3505e21d9c74b862f078620f479886691ce51d9e02696948cd321a479b85151e6a14ecb8b45158eda59c203fc2ab00fe0fc420383f524b6549479784931e5901fe16b8629263a252447f807f0ed21d8c3b3875d1e623cdc79d8f3511d650dc74b8e7300760174a1a808d011214bc10294e31d9901fe334807f045b035c772407f85ae4c744a488ff0a2a3cc4021807f1d2e08b421d8f2d051619a491c8e7300ba29ec065862d087218bc1f784931e5e0aac14686770cd63cac18884eb15f20d942d680ff009a3b3410f820516cd19a616b931d1d6608b421d8f2d0c5a10e431783ef09263cbc4a1896b0cd23cac2758377077d19a698e822d08763cb431684390c5e0fbc2498f2f090601fc74b8947132a))) (q (ReplayFast.packedGroup 6 0x1fe0218efd0c5218bcb018f2f0c5e18b436986d500fe129c1f5843908863c540ea8e9704063cac2758ecd0812090460241d584063cac27582dd00863bf414281d52d0e48e479a8eb30f060ddc8fc41d580863bf402782031e5613ac314862f1ce609fc0ea8ecd040a10245bc427f8c5218bc33b866b2db501fe316862f07da09fc03f8e971e5a3cbc10180431dfa19d433b83f3089e1454739804905fe5a6a03fcf2d1e5e010c77e86750cee013c2e9844f07e601fc180969680ff010c77e804f00fe162a13fc62d0c5e0fb47968f2f07e618b431783ed1e5a14c474b85d31ce6010c77e804f04063cac17a86692d2e09fa334cf2f0ba6010c77e835f1e6e01fc1808f15087622c469d407f9ce6010c77e835f1e6e3cd403f8637053a59c46a988b31e7518de31486730cd6158c2b285a7268d174e1018f2b1e5e010c77e804f050a5a1c91c8f351d660fcc27582f70b160bfc78a878306ee10ec8fc458b84063cac79a82f700863bf4aae8cb88a6718f46af45318c5a18bc1f68f2d1e5e080c0218efd01be14c473980492d360bfc78a843b07e63cbc3c58ecd04823002298c62d0c5e0fb47968f2f07e6145603d8f2f00863bf433b866b077a3b3410f8241040a2d121dec6290c5e580a13fcf3500f6010c77e86730cd6484479885630a7632ca101c0431dfa18b4317827f1ce60d441a78e971e5e080c17e83cd05323c541de83ed2a4a3cb41f9843b286a2c221dec27f1ce6010c77e820305fa3c5402e830b1e6a0a6416983511d2e00c41a98f37069e1b54369862d0c5218bc253943507d610e4962894f12aa268447f966b011a3cc429791da8407010c77e83531e6e0d3c79783511d2e09fc73986d10d8a080c79d88b3077a50d457f8ee503063ccc2de858919d50ef60218efd040609fc73986750cd60b8c17d8f151e6a1e543b894ae840709fc73980431dfa0d4474b8031069e3cbc33b866b2afa3b3410f8409048208145a295dd08460b8c17d8f2d1e2a3cd40dc8877123a3acc484813f040509fe13f806700863bf4024830902ce02c41de851381ae54a21dec0431dfa09fc033830902ce508c772427f80863bf4184827f2afa3cec02482850daa1b4431586290c5e1b141a8834f06a603747978f37005a102c459806b077a3c5479b8e9700863bf436886750cee1b1479885bf0b1a355c210844f1e5a10ec6c6427f9d66010c77e804906120a1436a86d10c5618a431786750cee3b341a8834f06a63a5c06e8f2f1e6e02fc01c8241005a01640358f1504fe144caae8423089e3cb421d819517ba295447082e5120e3cd407694370b1a3cc2289cf371e5e18a479d88b317d63164172863d25b510561c894a0877b4d1c8ed85510b790eb61b783ce852b1e0cb3b42078eba0b6c3c187a8840702fcb3e41ad830205d41b340c586f257f2060c78f075901fe314820680870a3403f8f15050e14540608f2f018a3cac27582e9035a1e540218947128626144b58203077a0dbc14a8eb306f63ce41b283ad8c5a18ac3b59390852b1e547978f2b09d6168c9078439060e11e473981ff040a3b348b6836284073cac1168eb300e23cbc2759219040508b609e8141028a052474b8e731e6601140358307297d080e3ca82cd05a20c1c21c8e7308f2052c0ff8205284a3a5a021c0c51e560ba428a828f0522010c3b18f36835b0314060828d06ca010c0d68ee4808718a4021803b1e6223ac74b41ad80fe3c541018e7300d6031479582e90a2a3cd43ae82911296277c477894923aa0a1c31586290c5e08b402581ad0aa232c4475802d1e6615f474b80bd029e03aa116c2031ce603140608f35051a3cc41b1807f1e2a01ac0628f2b05d214543ae8291128e26140228171232a3b34116852f016607fc92d422d818a3cac17485150eba0a444a4922700fe3c54143862d0c564fd45458f391e761e6c9c942039e6a031479580c1051a18a403d831b04060d8c29d88eb1e6103160608f2f09da01fc78a80c51e722eb4739879b050e18b431586730cea19ac11687d50ea61dac3b987751e6a3cec4458f310ac621ec29d8dde845b030479b8fb11e5d08063ea8814818b080411687f9018a01fc78a86d30cea19ac462829529421e5479a888d05e221fc67f42958ff21b4c33a88c51ce60bbc67d422d8a2a01fc78a82d306060c147398f35006a1d748bd4201818a0304797807f1e2a13b4100822d0f2a0c14a508e7305de32ac3fe8cd4845b19d43358f35111a21fca6e8d1884031fe43688673045a17ba062c07f07223c52060c0c106aa030428a8e970076031473982ef04023cd4b5c894911fe0a547668205292a0eb214acf351ce60a541d6c22d1d650a56314862f2d1e525429d81ff1e6201540e84201818a39cc1778e97007603042c5851500fe3c543148795060a21dc759805b017e0804a4a81ff040a3b34a148a7a840309f447c88fb12860a54a9587251e76236c20f842b1e5a065476640c5818201fc78a806b060603141788af91e690316060807f1e2a0c0c5d68e97050e1b4431486c51dca3a1476680c5075a3cd43ca943706ae535c79885bf1e6e1db42c6820119c90eb603f8f1501822eb479c830300761454314875d2d721e044a3894b123a23bc4ef83571e6e1f2c1d687a70fda335c23a80e7037d0316060807f1e2a3b940be8bad1e720c0c74b86291666) (q (ReplayFast.packedGroup 6 0x32a41d48e70847f0a140608765007a030c1f887710c4a0bd416e8e591d1a39ac7388e7b0fa22424210879509d625744b1895f1cee1f044bc91c1143e2654242881d0f8621c441c84bf07b60a0c41d852f116a22a411f81970f0e1e143198505056b16044ed422d905618f41ae866b0cee06a410f8629086608b41208be5169e18a417a82dd08be39c42218c1c845b19ac33b821f0c5239ec86f82f516d5080e02180c307e20a14024830d040608b41a980c1056a21d444c857d0b0e23d44808f6091eb18f401e8043018618a412088f513522a2c297891f2cfa241c481891b23ae06fc48481ff1efe4adc77b491f97ca04f41db80b529722fe247ac0c3121a247c4b188e3037e242477b8ec30a6307fc2984899807a030c41f899f1352475c486890901da09047b54875905600f479f824110ea54cc41f48758cea19ac2c388991e8d0ad6142822d01820d4c101830d0eca13cc02180c3050221d42be8587056a3d3479f8ecf1e8e1f4421085591e7a467c242881d0efe484c19442b5861a20ac02180c3050223d43e8890912ba0ad47698f61084215647a8919f103a1dfc4fb42b5861a012414282b508423b5c480c5592ad2467a15ac0430186037c36a86d10c5618bc15a879500d6528447dc02d0752037215ac90912ba25444b187d106ea0a0447d872b103a3c647aa84eb05ba1564a2182b5027a016405a48fb93ee27e43bf8f210ab2467a47ac28501820c3433a866b1efe2266444957a90eb0a1411680c106a6080c18680490eca00f427d80430186037c1f886d10d8a21d447a8421113216e42ac919f0f2a23ec483890312f2475c48089091eb63c9c242942e92130dd4a3f49019e9a3cf478b87d1090a5caa47dc0eb027a02e405a821100ce3b9c0a08eac91eb00f40618edd1d9e0dd43e8832712ba25848e091d50a0a03ac29788f3827a050405a80671d552266142822d01820d4c101830d0eca00f402180c30daa1b4c21084a71132121479e8f5b06ea1f44193895d12c247048ea850501d614bc09e80b904223ba244cc6291b6e20ac33a866b111236f44188dba90eb0a1406083530eca13cc3b882811da63cfc7b5842106ea1f447a88327103a2574416d1c113ee14143bf852f0f8508b6101830d09f6037c02186d10cea19dc36285bf105a21d42c687c51da610847a8822d089e3c6c21d88ad1b1921f61088eea8f8b16343b2882b007a19d433594550a0a14bc44487c490eb037c36284fb0da216fc02186d50da618a433a86771ece3b6c21084a7045a3d642278f25090a10ec6b98d7109fa161c6b785591ef920b636280df09f61b442df86290c7a20b47b38241115e3162416c63d0c5216344568e2884070c3427d80df0da218a4362834f084e106c1ae85bf045a080c7ac8ed11e323cf42c6863d05ba3392101c6750cee08b422780df0d8a13ec36885bf061a080c31e8ecf1db6163476582dd08763302116c30d0ee20a143ca94a10756535a101c0df0d8a13ec36885bf061a00f40218629040633946f2807f1d9e3b6c1da8a0e84070c3431486750cee161c2c68f4b1efa1564101844f1e4a0b7421d8cc284070c343b8925080ff1d9450d883e808718a40218efd00fe08b41019687286e0d6c1ae8429084e106c7988e971e6e3cec7668f2d0eca27c23c6c62d0c5219d4335877b085220b2101c0431dfa18b431486750cd6080c3c68f3b10e71dec416c88d10a51e363c68f31045a3b947428ecd0c7a20ac1018f350c5219d4335888b1059080e116807f04063cac7728e851d9a1e347988f3500863bf431486750cd610a479d888b0c7a20f617b887b053233ca416c41110f635723c6c0431dfa01fc1ad862900863bf48ed822d0aa24d1c03f86d10d8a1e2e1ae85bc8ba71634480422d80fe010c77e822d06b63a5a116c22d1ce6010c77e807f0f163b34102866b0cee087c1018f2b0c5219cc0a585d3268e476c2b2861515bd174e1018f2b1ce6052c2e9822d1e6a010c77e807f0f163b34102866b0cee087c17a86731e62158c480853b0b1a2dec79b841110d23cea2e9c22d1e6a39cc0218efd00fe1e2c76682050cd619dc10f82031e560bd433a84291e76222c43d829916dd08b673980431dfa01fc3c58ecd040a19ac33b821f04063cac17a82850da218b431586290d8a1dc41168e970ba60c043ca8b6b0ea61e342148f3b0c7a3cc49a391db0a9e1fcc2de478d9d2e01fc0218efd0da21b14908835d1e6216fc79b858d16d11e2e314862f00a6109c0eb45d39e2a017401882031e56052c17a807f040a022447c85d30e4a3cb41fb8a888e4b18b4317849307d9174e1018f2b05ea01fc0218efd07e2106c5448f2c845b010c77e835b00fd075621d8d7a80ff174c0ea807f1e5e080c79580431dfa13ac14c82031e56010c77e82850c5618bc66e82f705ba0bd479a8f151ce601ac91c80f71d6608b459146698afa4d1a2e9cf2f00863bf40ea835f11623cda28ac0c506f20b7c90541d580fe010c77e82a30c5218bc0ea81d10a29162e16e843b197d14c60b295648a2b07541018f2b1e5e3a5c03f80431dfa0a1436a86d10c5618bc766824109d62d2c14c820517c239cc77282dd1e2a01ac01680b102ca03720eacf2f1d2e0754766824104063cac2758c3c83ab1e340218efd00fe080c7958f2f09d60a6436986d50842129c73982f528c1) (ReplayFast.packedGroup 6 0xbd423882cd1d1e39ac02c881d007206541ec897d14ea23a2290c4f116e510f60a0848b01860a0431286291cc63b747c78039032a207448f832712ba25844bc91c1143e4754b5e80eb087a15f49a38f7909e61d94545863d13ee14842a1491f8f9a2552472c4290a361e2c14f800d0906030c47289531dba3e3c0ca83a9123e10e469b897b12be4a744aac35d1f152396214848307a2030c1408eab1d863b1401c81950f360eac48f84391a6e25ec4af88e5253a0c9c15f87c905410a7e142800d0906030c18e828101be1b54368862b0c5e0dbc1b9891f08722554214897f01ba3aac7618ec5007206543cd8d3712f6239414f955291cb3aac33b866b059a528402c821f1cd2239417a8205149125fe1b786d312a63bdc131972c92ef098c13a49559ed63aec4a9c29922dd247e48f824f246a3bda48fcec3053252c23c5c00d09060f4433a8677089e1e2c45ac36f06e20dcc75892351dc520ee48d81b88f17146c1f8878b05ba10ec41d88b5120225ecb5e8009032a0ac476d894f23ca56c2480c95312be23ee41c8729287922d641d831d0766037c1f888b508520da245ac43b1dbe3e340ca95b112ba25e44a883d90e5620e241dc43b050a0f441f8862d0c561ddc41d88b50faa1d4c3bf8839129e25dc8f2943d0e5e0f640ca8ed308523b7a45acf6b08523e3a41dc82b06ba10ca3c5c22d1e361e2c3af80c3253a258c47787cd0c5222d228dc0c30c520dd43e8890912ba258c4a888ef0a3620ec1168f1b06ba3c943af88b5941e1fb444cc6691e3d20ee16e843b0f120aca41cc2dd08760aca3e2c2a50ff20a1418e86730cea1e8441d878786ba535a28dc0c3121225843fc8299054a0a8c3e28795107610a41ae8839018624244b188ef12c225743e886290f0e3e247c193470ebe146a41cc0c31212475c4b48375107120ee061890923ae25a41ba8f63107313c410147c5850a030c18e828101be1b54368862d0c5618a4317875329ae1fcc1ae8cb11da63d7c01c819509e623a402c88fb05991e1e061828107e23b647b18f75007206542148f89103a25e4279876511d227dc3bf8a2e8e671f44484878112c6266c40046338da65502006c3d101860a041f8800d0c66250415a8787007206543e28a2707b627bc399872f087210ec194895d11c20164116882d8f360eac16847c5850225f44bd895f1a660ca419187c90e620dbc1b888e900b20a8478d8efb0f170d7479242a18c5a18ac143879b059a1d4c15084350ee63c3a3c3c3f1018600343198941056a18b43158ed31d920a14214878712f6257c699832906463b6c3e483710eee3b2c3cd87528f0f3b7c40e83f1018618cc4a082b51d9254641eb8ecb08721e1614c8d928c67475c393832906464f24397837107ae0f6c21c81951d56093c765400d801a030c1f88edd1ed606543198f11056a25048eb872706521cbc1ed4633818618b4315828508523e3c513897f12f6277c4af8d3306520c8c7c587c90e421ca41b887770ea63c9c3ca8f8703330bdc680400d81860c7406f83f10da218a43628375121225748eb91c312d213c400681991da60ad476484291dbe01fc76a934723b6153c3c542b580760ba4147419992f2470c061828107e200e40ca8a2713de0f6c21c843b0e461ccc14b88e100b2066416994bb045b3c6c79484291df5066690e81991d5e3bec1d485a2801b0dd4061890923ae25a4278820312ba25e48e187d105020fc40068ed91ec63e2401c819508520f6c785872305d24572101c2f7077d003640e8a2707b63b6400682f70f021d6443d92ea83330a64a5d82a31e3656b47944197853201fc1018043045a0a140608765007a13cc06183f10ee20a04312835d06a63cfc7308f4d0fa21f142108f3d090a2074194895d12f2470450f89f707b61dfc3c38785032e06643e087c310e214bc41c883b0a0a22d4454863305691f1679f86290cee19ac10f8ecf20da18f41208b4e845b01fc1018043045a39d4745834f0f8a39ea116c20300fe037c36284fb0da216fc02186290cee19ac416821f045a22647a5906d13d5226631e80df0d8a13ec36885bf0c520d3c44c820513d522663148f67048208145a7482d8086030c1f88771050a109c210882d1ece3d6424288990f2a1e3c7928f8b11eb0b8c2524899903a010c316862b0ea6535c3e4832912ba25e41eb95190872364c792482d8eca00f4021858d0f9a1f147a8881d105a282445687ee905b13cc3b88043050220b2116cedb1d9e0d3c3e28ed280ff080c1d9822d05322264745858d01be00f41b496d1083639ac03f8e769133037c02183b30eca18a433b866b02965b4410f82f511323b6c31e820516d5226601e80c30b1a1f34075890d11de1fb203fc63d00fd08fe4598e7a845b0a641018043050a0304116835d018608fc141814b113210847698edd09d621d244cc203050a0304021822d06ba08fc141814b0eca00f427980c307e21b5436984a7113213ac7b58f511212129440e895d1e3625e447e8795145e467c297808c91331dc4142862d0c5619d433b88751ed63d6c242881d11321f243a98795089e3c9c21d8cbc913321d414083292886515c4ae836f06e23b0c4fb8f270efe483a43ac37528d50a0e02180c307e21b543698e8d1cd639ec1ba87d112121084275944312ba129c73b814112f2121440e8e69242a)))) (q (q (ReplayFast.packedGroup 6 0xc74061807f01be065c0cc87752871066618e83b306cd065e18e83b301be16941b3409184760c74061807f1e0212a401c80df07e21b4431686290d8a3d4c3b482971282251c4a4898523aa489c47f80911eba0ba40cc8fbd032e4fc4075852f027a053c0a08f551d6e177c30e85bf0ee621342789462832f15f42c68196833358b4508857d032f3d643b99438812313cc77480390c5218f441f80e70b0e2ccc7aa817f02da39dc75b82eb151e06aca4a407f8c5219d433584291eba01fc7a981970c7a222c41e8f5680ff00e4314934723b615f4297807f01d6241c4ff88fd033239dc17a8205012106662978629286e3d5c17b85ae80ff053c0a58f550aa239da004c00d01860fc43148199048601fc254841b08523d6c7688f191eba0dd43e8890900721e2416e895d094a48a44a8891b1cee3adca3780091dd20594131827303fe06ec31e8f53286e1f1203fc199001a030c03f8f5b1ea23c641ba890923ae25a427582dd077d01fe0cc824306460a64275807f1dba3c9c12082dd17c101fe0cc8243064613ac21180c3063a18a41ba890912c2475c8ea896904060a0c7658f291e4600e4120807f113203b2141c19904860c8c2758375018624248eb8969040625744a882a30532108c18e83f10c5a18bc3c482dd018a0acc43a946f087204f40a7805907de120c5148edf1db20a0ca5f8ed68647108c061831d0c523c6c7b58f6f05ba146c2528f631cf601fca1b8f5e84870664006831d0766037c1f8832304860d8a191c0c31eb63c64780890905aa533a121c0c307e218b431782431e223bec1ba890905ba1e244ae8951056610e424983ee8487090c4a082b48487030c316862f2436475c4848f2705d20dc4a1e83230e52120c51b82b283330034121819901860fc424585210e42107c7c785811e251c860618f6b1e061606484922d05691486211841b1edd122e006824303320a1c18e862d0c5618a4245852108363d8c3ca877100fe535c3a98f5f0fe64d1a290c00d048620ac0cc8437091b18b431784932ac1122e0cc80c307e2146c20d848b1e220bdc15a89411296475c4ef84a10e520ca4241848c89171d64245451b8eb23dac245c909135a0b3a0ccc0c3063a0fc47ad8f51121225748e189ff056a3c042148f5d09163d5c3c087590331122e14387950ee21e1a167c7810331090e275800d01860b3c3ca82431dba3b641ba890923ae146a121c0c30486120c24683751212122c8eb8f570a3725a4101448d8c5a18bc28d4243848200e425480c3063a0fc436a86d3097e090c5148993131e265c25383dd06de0dd41b991c323ae475476183292cfa52ac390814b052e3a3417f8f10859f1b54254800d063a0fc436982cf091a120c25383dd14520dbc1ba837305a201c4761451baac23d6a246c241007212a4061831d0766037c2458f5b121225848ea967d11c6052c75b8e770752150c1b1448b8c5a18bcab042cf89520034061862d0c5e3b4476e83751212475c4b49561001a3b441ee831d0766037c1b1829905960b3c1d4806b1d5639ac17a921c801b0c7436a86d307a200342548485087b129c150c4eb1b550a7e152843c848712a4061831d0766037c1f8824106c60a645ef8243076e0ed4b3e94ad097d090e0618323145225841dd948c801b0034121828d07a2030c18e83b301be0fc421a82b51282486c8eb89091dba0a7c765828709150a7e1b888fa801b0654121803b051a003424183d101860a041f8862d0c5618a433a866b056a10d44a089492436475c39391d512120a7c14382a1253a0c9c3e487310e5e236c1ec8059087220b47c58773109a1d4c3ca888c85430034241824300760a341e8843507e20ad44a0921b23ae25248ea80c3053e0a1c484831d0766037c150848b1ded0a861b9800d0906090c01d828d07a210d41f882b51282486c8eb894923aa030c14f828712120c741d980df05423b0c245c79b06ce10ce316862b27250a861b7800d09061b4c131972d04c60dbc33b86c50cd60a840b2816d043e1c5413a42a184c61b14335973b04ed0a7e1e886750cee113c45a83d10cea19dc22780c312124a74193872910723c9c7718f250ee60a7c0a08eb1075e48d214fc0c301d615f4a1c424387e20a7c764819504863bec1b8843b120225ec1ec872f0e5650f48f3883884870a7c764803907a210d400680c307e218a41508f11121225744b088fd123647541218e6f02960bd4102809101d65afc297857d09fa4dbc78342438072030c484896123aa3b84143882b032a3974245848d063a037c36a86d10c561894314862f00d610cc1d480dd1d5e00b40a088e3009603ac1218f070afa16342c0858713b23c24519817f116e2ccc5948fbd014e2b82219c483063a0ecc1f8862d0c520d9c3b9884d10e210cc9688f0a886724244ae89ff12f20dd417b87330f021e9c45c872309c210e41ec42a1850e0c741d980df075610cc28d806b06ce1fa43ea82a08a373c2c17b8ec9076619dc3358e6f043e0c6c102916f16be0dcc757443381820d9a14fc3d1063a0ecc06f862d0c560a1428d878b053e10cc7b5877b0f3610f63a987d506d10a7e28d878b053e00341f886770cd610a4472843d0f360eac2a1821f0a41150e17f94a08a430fc4006829f085210f43c283ab08721e6c290854309e20a6465545438852030c14083f105a6) (q (ReplayFast.packedGroup 6 0xdbc1808795241e3aaa121c29917c5001e7b38e7b1da63dac7af814b00621d842c68295141228348e088fd23aa284407580ef000e06cc044422d85ba0adc12180df0da218a436283d9045a4d1c8ed829f0b7a3c8c2a882f91ce108b612183d91e4a0adc1468ecb0072066479382d307e23c7c3b0858d052a282450691c11236475441f822d1e52090421188e301de3c64758814b054606e473885311dc50f6615b832380120d2402142b784860ba477d42958f961702141c8ad0fd5080e144862d0c56080a121c24305061e5417482f71e150a0e12182d30506528414a4297940210ba14ac2e905ea39ba141c009073a010a121c00900860a5414182430012010c17a83451cf5090e0048043052a0a5c12182d303320a2406f86d10d8a090417a96bb056e3a3474582f71d125b1414f8e690b7e39fc1ce837b0b1a2fd215bc62b0c5e0124a3c42b59f060ace4598f88853f1b4431486c5268e476c2a785bc852f0a24316862b0fb61ddc3a9429585ea1e5414a82f71d110a560048043009218ac317828900d600b406a8795052a0bdc75f42958012010c024862b0c5e0a24035802d065e0d143ca824303320bdc7c38f6306f609045fd424384861e5417b8ed884870fc4004804304860a0c17a8e6a85070e742a1424385a60a24316862b0c5203a476482ed05d63b6473596c50f2a50dc7558ed5017e05043b482971292475407581bb04071f6c94241998332002402183450332002402187e1051218b431582030f36090a101c1990012010c3f082890c5a18ac1018243854a1d4a101c1990012010c14483f10c5618bc3c781ab052a120c1018f1b1d960a0c27582410072265c4ca91d512de238c75880d5054600b403383c5029639c2101c2950f1e1dfc0cc81ab0012010c14483f10c5618bc1a4829905460ccc196802d00b2080c0338243053e3b4c76c8edb1cd613ac3ab814b00620f144b689ff12a223f43d382b708c6022214fc66b0cee087c06f86d10c521b141208f631ece39ec86f8eeb0296174c56c8f5f02da16f49a342438cd619dc10f8675168612742278bdd08763b441028e768407120c1598203048609044c98951056e10e424e829e852b1e3c0d581990012010c33a867721320e9414c82950566080c1208bd906ee3afc0cb8423089e0a7a101cebb04063d8a159ceab04063b6214fcbdd17b210ec1bb8eb6852b06ac78d8ecb1d6213ac01c824111c64834a4c41ab85ba0bdc79141998012010c0cc8295074a06aa14ac42f0012127402142839e363b2c121c4eb040f090425f41ab8766002402182890fc2066421b800d01be0db4219879b21860c4c3bf80e907e218bc84c951d087206ac15a89411292486c8ea82072cee238c78d82411d95081e75d8ebf09d60f7a0d5cf031d923abc77d824106ee2f620ccc00900860e940cc82d305ba0bd41748efb290e39ba0ccc0090086131c0cc8435035618b431783ef087242643f0828907660fc4368862b0ce6206400d8013040e0c4ca98878f0f6a464c2f484f1048611ec23c81ff016605fc43c8ef88487260c4c2894312de0ad47578efb06ee4872103c199091a10d20d5c1ab0f360e84166801b103106ae84c86290cea19ac1d28889111e081c33a866b111218a40d58ec4840f0ddc79481ab89e2537a0ccc0090086131c84c834b01d21f8414483b307e2107c00681990626430c0d58eaf1df63c2c101c141287d06ae33a8677089e010c14487e1001a426415a89411292486c8ea8203017e050407581ab040e3c6414a8f56840f15f4314843b1e4a16341d28f1f10321de40098a0a840719d433b844f1d6e3ac421d81ab89e232fa0ccc00900860a243f0841f098e42641a580e907e218b4315879b07421d4c40c87550ef2006c05e82cd05a20b4c21c8199056a250439381ab1d6e3aac7608ebd032a16341ec872f289506ee76d858d1da906ae0a080430fc20a24315862d0ea61d54048419981d23b247578f0f1e023c1c0a081950b1a03ac483890d12f223bc1ec872f0fd90036316862b273900261d980df063a06641b1800903561e6c0cc800d05160c741d980df0c5a18ac14f41ab81be0664006828b00120c741d986750cd606ac211829906d2030444581bb040e0bdc1018be704821482103cf631e46090416e8be684070bdcb7041bb8cd619d44458edf1d963b6417096e08357037c0cc831d07660d8a0ccc00d00121234278841b05160c741d980df06ce030418990c319b1065e335867511160bdc3418be881d300ec01c8ec8812313c4969407f8b0e111a006c009001a030c18e83b301be18b43158ed100fe3d440488f55029e59f48ea897101d21f541b182a5050a1d4c060879b1eae3c641b882e1078103a606f836881230034768800900fe3d44120803901860c741d980df012259f44838369063a0ecc0748f5701820a141b140e992a2470c1f880e92bbe3c02074c7d50c5a18ac142877705321d4c3cd8f1906e20b8414a8bd9075e3ada048c13d02823adc77483af04c6498203fc03901860c7406f807f1e0206ac4a4894b23aa277c04888e301da03a475b857d027a053c0a58f551cee177c0cc861d271e14bc2ac8f19040e3d5a048c039063a030c03f8f01035625248ea86290ce619ac04881971eaa053c075857d0b123d6465895b9002e012c060856483570fc415a41978122) (ReplayFast.packedGroup 6 0x227c1ef84c907b1174e1ef88d70d92466433485d31b1e3e840078bb90e471c1cb308721a9ea0ada334c8d70d92466444f8dc48c57136c44f88d708a235d214bc29721fd174e1ef889f0992174c1ecc89f1136136c1f484b907b1174e1ef86c92332235c64d45c191ae30b22d7c1b120c1160646b88d51c9514c634d895a8a4312e442888352112235462f81b71c89146e3cc852c897f2114919448d8d42256a245c02b003213d40e794f6888b4b2c13943df89160f7c44f82950992226c26c844508ce2e241f490b0888b227c264841b07be111424588c109b2218444d889d0db61b4c364870704ea09cc22186a52a2e1c54822876d030605e430b816d10aa4814b8493492c3a0db2245c4450d5a21841ef846509b211444468a911992226c44e84d9269211445494457a4221decb3f444587be106c630889f1122111422b8dd109b2367449e8d3888af0f7c26c8457001d12063649262888b11a465243df9a5e23041ef4443911a3d24352827487cf4d247a443df913e132414a841b09e211a41ef889b113a22fc26f84432d42120422290bd214e0dfc84d82fd07ce122a240d12f221e0dfc87a83e722460fe41fa913121a6551c14e83012de9110e44f84df0992226c44e8481225e410c1c08383221e43d414486d908860b0401391230ea60fd414e90d28903227c26f84c9090242f481883810706429c84d833d0886122e84883f52161120644f84df0992122c8298481223a111c17e844329d9122e44f84df0992226c24584bf207a0dfc81f86d9067a27d424644bf85fa110c246d03907ea4122245c89f09be0e041c1848121e60bf422190cd07ea4442240c89f09be0a2436c8027079a09cc15b8ca5020e2cfa1efc45108ca119c1ef8a7114de332415b8b7088f30e04248444786fa0e04881441b89b659ba08ec77702390f7e2328cbb19f90f6685883d3001d0c8e1c1837f20925a8488842b791362274369870703e21ab494c8feb26924f3c27f42b59f960b9c895429785e6431a14ac4ab2ba50a3e25d84af180508b6304856f26164aea103c6ad24990666138935080ff01fc4908f7c832f1d8c69587ec81d3225411495e309210026131816d04ed001e00383b301be0a541b6829503321b4c33a88c507e208b400380e9032e0a3c4a1896b12821c9c0048043040e13bc7698f6b1dd60a5c15a8eba852f0e8c8d182630906127427390e31ea1081e1f8822d000e03a40cb828f128625ac0048043040e0f14a4c813d02963aac73595c71d8d081e1f8822d000e03a40cb828f128625ac4a389950012010c14b84832932081c75d83c5027a052c73d95c71dd50a5e1f88009008608b400380e9032e0a3c4a1896b2432468ca4c800701d20fc41168197051e250c4b581990012010c76183bf052e0c8a14ac00900860d2c0cc819707e208b400380e9051e250c4b582b70da619d44628947130a0f643e5944b09e20a5461e43d98c523b742788c3d1c1e38346fe88c703661202167ce0f1c1a231c70542b7898e0fc4116800701d2065c147894312d606648f58f8b0da619d446286c50cd60dbc1bd972d1d82098c38c84f128e50a5607383c4832f001c074822d0332002402186d30cea3c440cb88c5056e0a5466c8cf9119633ea14ac34b1e1e131c1d98629052a3abc05f814106f651042be85890b1a3c24ac18f06856f001c0cb8ec9045a00240218f0304820adc2778be0852b3c2c3ab878105120ecc31586290c5e03541ec839f00e20cec016831b00963c1c14a8a0913fe1e9c16788712ac63c4a1ecc3b306250ade1d9842f14020c4a15ac14103770dec1e04197800e3b2415a8ee10766065c0cc81bb045a002402182890da618b431586290cea231426382b70eda21342788cd91bfa51cc9a481b306622e8c136972c856f001c0cb8f0f045a3c4c4568cf91c1a395c15b8337919e37ba15bc3b3000e065c0cc8f1103760024021828901be1b44316862b0c5218bc3629349086a0cc419b848d1df60c441bc943727f216fca1642b5833230f463086d30cea2314101c8cb18c506ee06f836c832f001c0cc8ec9045a0024021834b1e060904788820306963c0c3ca8efb06f21dfc31784ef17f647e419684392a39001e14c81970376001c11681990012010c1a482b5056e3b641208be6856f066411680070376065c004804306920ad45f382411dba3b6c15b87810eae0a5497e87a6856f18a476e8edb1daa1e049a391db0afa14bc98042b58c523d9c7b58f630f961e043ab87a713fa278414a87ed0cd23d7a0cbc22d05320a940048043069221c40dd80070c5a18a442681971db221ec76f419790e218a4316884d056e09045f5819705690c8e1bc837b1d610ade7b1887b1edd090e1218f82851b3b6c7c6863d1eed090e43d8f8c837700241a28042800f0024021834501be0c8c14f822d0332001c12181bb04820a645f34243833208b4191800701be1b14368829f0b7e090c15b8241051a39aa003c0df0d8a1b4414f85bf1ece3d7c003858d061a339a15bc30d0092037c36283230da20a7c2df822d0332090c1208edd1db63b547638761052a00f45048a0d23824754282852f11e62bec0758165017e3aaa146c0df0d8a0c8c368829f0b7e08b40cc824304823b7476d828d1daa1d8414a428d8062052c5028a0d11de486c8ea8973018a03ac1e08ecb017e))) (q (ReplayFast.packedGroup 6 0xeec59c447397ba11cc61148b9917244941fa90d69173103c1fc90d0916b19d48c5923a914b4d244434899aa0a4904919488f84da53c243ac4b7036e4a1c426d183279520f63b0803d0a0920e606a8134905b20b45b391b116dd20b64168cbf08c6336a416c45b2362331a413c75d05e645723e7c2892b0a53623e2c6f724d5146634f868481a71e3c3ea881311862304a38876f0a321d64069859f287114663b785470d0a1efc34f85192b7254ec132859e8f0f1bdc95d47858ee25bca3bcc6850eb301bc8f9472b8ee20c2c3e047218d52157a36dd0c1200919c66818d168cd305141b990d5278a0f0232dc4b5296d18ae4259200891b1844aab448ba17622b485f44119252196caa5410d8922037c08643df81f616f21e9c229124e584a191d3bb126d0066246841100320c8cb31848b1b010c8e3158759091a10443568861113e132433483df0e5612d444d889d0da61c1c21c83d307d219c40f688c109ba44e40d190f90646342a338c3df0e561d6400c8fa11911115eabe84568c571d64246841107be1cac00c86c924b22a9c644862b09171c1c3904297852e3f02240c2f3212110463ac801917461234430866907be1cac11480190d92288c208892d13964c843948dfc8823006433483df0ef212042088d7f09b6363c643441187be19a43958229144624b44e59321003212d444f84c90ef212040d8867111362274364848d09161d4c43086d70e0e46042f88dfd0d3e22347f584110f26179cb1b448b9546122c34992a3153d19c654396090ce24182240c48d113e132433483df0e5612d41148019113622743c281b1144624b44e5932109021e1c452951710aa1b6c3a982852c1241f41fa906a8db71b248cc87470db61e2e6c78c888f0f16bc246448187a212023c2c0191745088e2b595e304451de63ac801908aa2e8a36dc89b113a1b2434f88610db61d4c369870704c24a323acc0191a951cf60db81b1173d1cc600992f8891b006424683df0e621cceb8c8e068e63234c702448d8cd20f7c39580190d921cc435392592d5e1c548d087330c26182425a82291136227c36986c90e0e32246ee8fa12cb6003c6fe886d03e21232399cde919122c7c7d080e7001e5d4426c8d168e63468400c8ba308de382a246d291091a55d4227472b8032227c6d547298d3e1b6e23c8845110919c626d82748cd3006461e462b9f42003a2e9c80f0e59172e0da8c388a4319c429092788b83042c5ff44798ede1db48fe4443896247c2208c6db0d921a7c3ff888d0f1e25321f3c2290dde4b0c494926e87bf006470643d99fd6387a0fac6e51431006600c8d6700321b241ec81f511ae49646b041f5803231cc44f801903ea0f641478c0b11ae003c69c8937127624546b0892b044e226c44e86c90d4e5abc38a85f123422c345408a8310c24a546aa941922e235646a8810927520f9c65b43d983ea0064007845b16f907de09f8fc083eb07d400c91a083eb07d444f80190992224436484db09b21c8c13982750d4a1c54308861702da34141478c73181635045be8d591aaa1c0405d86f1044e043c2b589371d7227520fac0190d92466446b8d60834718ec2744019913e0f640fb841110c2226c44e86d30e0e006414583e9104e00ac0d184db04ea110c23c86a5279e1d4a00cc3d903ee1044b37801909b611e200cc0192cde227c26483d903ee1044430889b113a1b4c364870707be074cb04869f0ffe1d4c446970b279e55f40fa81f909b2073c13a82730026013438a833b03060d8a1efc8611136227436483df07fa215423284670d3e2234526889b113a4d245b643df850a1d4c1ef970b08ad0f7e44392790f2a113a00cc3df03ee104444d86c90e7a00ac00c84f5039e59fca8b88d7159116be43086a52a2e14863b6888c88f3218413a84430eda545a208c7232cdd084e3bd923683ef0f7c23c8c5f03ee227c20883f90902372a0fbc3df11ae11e41ec84b903ee21441098c5f08a216bc49491b70c5616041388c9f1672003c1138257020e136469641f787be11e40fb821384262e1c26d8c9e8427317c6c78bbc83ef227c26483df097223048ac81f7117e11e41ec889b0d921c1c62f86f10ba6084c24685208427089c7b88f6d11221b4c0d495750426082c4a2824915861b34494846509e246dc4c389d72262095c3e785c10b9612441c08803220a01dc31d82fd14f5174e46b889b0d9219a42e9848c8cd3390c1368c988ba722fc46b84b91136227caba820b1586114423284f10ba644c20fbc8bf07be235c23c83d90972227c264889b0c6220dc42881f718be06dc844957504162b0c228846509e244c42e096ef0ba7174c315c4db04da36522e9cc791aca31aa2e0cd791aca333a0fbc63103a642240db81f68b5f1bc444d889f0d9212340d482492556089c6bc84db18fd120695589312db111e646a83de87b30f7c1ec847909b61b2446b88d5170e498c2288d9488f30f7c46a889f09920f7c1ec85c108f212e446b8c9d09022d748f681d30b5d11e625c88d70de2226c44886c911aa089c6c788c1217a174cb778fa10c562eec7218d95091a13640d48d29049224a48db898708f24e52315c48123da2eda2e9c89f1b8e12045ca45c187b241c41ef43d987be174c1ec86c92332170446b8bd31f42307c391846716a1170644f85c087b31b248cc83df0c56) (q (ReplayFast.packedGroup 6 0x307a35bc5f90d5a218437584dd1702235c5bd84d91112089c5688acf001e20ac42388431a7207a47f68937277e231449587af0be21b2436b8b69291e037c2c384fb0b7238ba2fcc6890d5a218426a889f099e003c5c088d72cda222444689751a7246ec5688acf1056211c42189370be22a149c287af1c764f34a4785f9035213ec70f934b0e4111060d186b71ac211046e28e4d2dde326c49a846519e91ade0d184411b8a12b45c68ac715921ab44308707022a326c444888d1056211c527444189aa326c2208d6129de2dfa220cb8d1a4e135464d8ac715921ab443086eb099e393400784bb1a7225140f4893b0352259422c8cf501525d149b28bab2cda2224b7485210ff2210c70d93850d1638dc08786b708820e1a5d5c3b325ad2e3626e8c9b09a637145c68d6117275bbc7264b8d89ba326c2698dc5095a089c1b78ac715921ab443086eb1c9a225426c8889111a003c4158847108634e44bd8fed126e231449587af145a586c12588b71c362c965078b2496eb12dc50c4b718d9609a25b6c20710561232527d707091a06a410f8a85149b25d436993ce891b089c37582492bf629fa0d1c48d171a2dc456f8c77233a2dd40d1827316b6466496a8227020e1bd42f895a101ce2eba0d1cb7118ee2b7c26a84db149a2ebc37a919904c609840d18bbe949b136c00784d5172612b411486a510c21bac94a892d08b2272ca8b888d16da20ac3de8e131755068e8ce800f17262dd456f8a4f149a1a944308707283245c45d98bab0216259c3fc88c50da6227444d81a32a362dd41e78b6d055a40ea4b3c10b04b626fc4e2898912ce5b6421d838698ef2dc456f84d309b22e4c0078229095a13741398b5b2332458c37a89371b322eba5b8cbf916e1307e25d8dcc97a708a4b454b8d97a62e345fc88d7270e32825c6cbf9270e326a246c48d183e1354352826f0d825ac45ca871d233217c4364934f0ff22e345c98bb317562efc5d788950e9506b60d68310971b4664364934f0ff206cc5c68dbf1b66142c6dc4c6b8856545a60fc48d17f22e2460f4c238d52221260fcbf91771305e3a4881497f3116c5f2c4db001d2f76091923e971f1be4978448d891a2e3c3528b9519261a945ca9387175d2e3e5c7800f08b62f4a5c7cb8f17b72e0464d4b8f899e2e3c5e9cb8917712e3e2e78b7b171d2e5630b91fa971f5a147264b7d896e12ec6b143e59fd20f94a188752891b2dc45ad8b7117122ee43528227172a12345c98a4d177e293cb77889516fa2eec5d986110e2a1b245c7934e97775a7c5dbc997126d12365b88b95044e1c045c48bb90dd6189c5ba84d917262efc00788951a7224dc4cb89d5176615a4407848c972b089c5c48bb90afa218437584cf177e003c25d8d3929de24dc5be892b0496116406f8b6d098e0f3414c85af29ce0db25c7c80b100a3fa4a8b4b8991ae2efa5b8cb711702326c5c48c7d171b08a4256968a9713133c2fa4b8191ae32825b8c45b16e22dfe267800e96e3173c5b88b7b91ae37325b8d3e30b9e5a1455d8dc89157203c24686d7269d1cf625b873c84631bc4455412d846204b4016443586ce4b6421a4b6fa83649f494a41c181ce571208bc10b04b5025e14c8271033202a404b93610382045a5b1c4ad16c5045e07b811696d7046c03c4b69845212b41254b638976370a222c44526452d7e6fe8e4511aa391a5aec1ef04412d4614c934c969f07a49ee42538022094a5a1c0e70dde15ac99c949c967f183438e4b2990c22c2697394e695ff4e849e14afbaa8a187a57cc5ff23752b86443885f10a92b76084851f0bf64e0a0adc24524fa056a56dc7092cc253d4921495f950a257a551cc972c26349254bc70b04a24da413b9664952720ac9474a9180324d3a544c7710ef6222a07ec5ef04a903e607e95fe81e703cc07c4a879c8e235c6fe4a83912a565a53dc5fb26492096055882494eb56fc99b917e94e30ea49074a33946e28ca537c36d06c657d4ab54a5581b6128a524c44b089a4a4251bd1dd152d28cea048f0d2aba196210dc6a704da07b410d4a2f8dea49aa514c017003e1ab435480b2943f53942d392c694330a3c50c4a1b809e5a5a14ac4b905290a3e1478c0f095a350a39ecb8109762d122e5c73d0b962d2a50ccd3d1a9e12d460249f993f21c4a508ca1108ce11445b14a11997e11545b349f988da119c2328b6e8e2711b45bf87131a9927de36584a693eb44741bd903e93e30c043ca95f693d713dc27c85e704a9276660c8c171836024c60e49d38dce384a4d6cb8f17192686415822e932f1bf4acc49958bfe2afa4c9c99308120fdc8914993a0f20fcc83b421586ee43ca106c2152d2a08324c5c97f0339260e356882b249925fe009941092fb0fe4780497b84564acc99a497389fa17fc99f4971876605440a28ff6834300740d0937c92df1cc4b3993de8f831dc43e0496190c25ce24afd09d05ca0b5c84a495b8d1246ea498c4c123be34ca0a9c93102a5255640b85d9275d04a6094917c92a72bf43018ce6927b424c1fa90b291f733d447d8cf8926340c41209028924f07bcb1049218dae23042f74829803225d21f1c3e31051247e37b869f23f9241eb888d3892031ebc33348fb919233ea412c6ab25790fa61f49691104a4a3a479c6ef128923a6352941891cb4a4422748db8ec220f447887ee917f) (ReplayFast.packedGroup 6 0x50646aa4723844e218400c88c509a61364407800f29de35046ac84ad1aee2b746aa91711aa108be430852102a631cc228800f08ca133c1038c6918fa20acb74822f0d163242290c95f02a61ab437595170b5e210c2908227148a299c5278723156a50645349295125246dca9e8a7914ee4e1255ac8610d5a22340a98a450dd6257c2908a670e461e3c5278227102a22743ea87df09be5c1c55a8ab7125246dca9e94a715892ade1138861252a09246dc8e2f1a3a38940d4961315ba269c49b8e1513125ba4b6c94a12c012ad611386ad0dea47ec2f88a6d125246dcb15953d1a3d29b637586310492092c0d480df2cbe269a533c2272a2e210c43086ad111a16bc44f84cf2cda25d40078d3903d224dc4958a67283220145349403252a06a425484bb2a7e2b443a94a6995722adc9c24a679a7224ec48a889f12ea59b4113813d102a464c3ea8a67097657a471d8b0724f62b7471791711c3d299e1138d39126e24ac09e824b01be131c1b4836b06160f3a522c521044e545c421882b0b5e257c0a986ad0dd60dbc26984d9149e003c69c81e9126e24ac3d78a2d252a092c2e8934f11222914a0c872d1b7238bc70a897b164a22da522c5af044e136400781e909a6293c69c893712564a542e88861111a04f4522801f0e8e009455b813322e25c241e387c2948b09542d7822709b2003c0f484d3149e34e449b892b252a17449a7889d112224e44c4870110c222349a48feb14da11646768ccd19be5b644e0c68b087e50122e8c7f9138a203c55e8ab72de245c455a452190c21ab444687a32a2e210c41585af12be054c5338a69194212ec2908c7d0452291463787232e0e0ee43fc9385192a52042e88c9322e247ec64885f10d16096c53f89c1035226bcaf889a6948b054c5348a6710c21ab44469517108616bc26c8fed001e4d3c44e934908b231a2290ca6914ce210c41588610dd6227c269966d12ea31bc3fc93851fd20ee464a87d50fbe042c2e88c930dea45c48fd8c910be214824afc63102a621845228019118a1fe44af800f09b2081c2d7882b17022bd458684b71719257e4af923d04e24f4c9f28bb31a7253bc49d8d551ab2550c6a84bb398e6324c64a8c91162b06dc2854a458c62054c35688610dd60f64a8b85af111a2bd45218a45167620ac421822709762ecc5828c17162a1c8cb838895091a1e3c9c281a91fd22cbc4d387d50fbe5a7c5dd9437126e2cac49586f523fd305e0a983d915ea2ceca8b884310c21ab452185af148a2ecc582822710561bac267966d001e1fe49c28d3903d22cbc49b87af08b22bf4b748b271c264f742128b2a976712ec11395171056291452185af0dd60dbc26984d91fda2c54007934f112a34e47f5897b126e2c9c49587af145a1a2c12588b7141e18fa5c6c22717192eae180943297272184a8b888d10aa20a460b4b8da50e10447f34b818d5a2184a8b888d10524f4c60b8854952f1d0c60b4723a69e1c8c26f4a6d8c4e4a5422c8ceb19a2338ca0c848f0d1633bc21f9400938b203c12a8fec922f1c8c9a745218d16096c4df89c50f5e245c31f815709f64c6a212c5f123f50f6643086ad111a16bca8b827121de5abc9f286110d921b2c4628975150a1f0c9608219044231ac212842d281a0c441e584df2326129a0a9c6ad10c21c1c0f696ed2dd64964362868527a2491208ac1a3022a054c1ec852092bf2bd4a778b0c8a4329b42908bdb12be293c20d8227001e2a5c49491b709b254f46814a6d8a42133c007895f92be2f6a1ecc1150346054c29082770d121bac5368a4f08360f645c0867116f60f4c0d486059f92137a1ecc6ad10c22e0446b84d911122b44567800f108e210c0f48fed157e4d3c30283d896d348dc9a74a6d8d5a106c4308b8111ae59b4444946515a22b3c4238843270a38ea290c52111ae136c526d66f1acd17e622885f88a431c3c0f686890d5a2184318841b09aa293c46b8b7b11122234114882b108e210c53f81a909b6087c007807b286e14844d0c45919f114863d18acf10c25ba43d993491c3e48dc3028d8b118a505c71793850faa037c31085ba8837235c59d4153822a068c59b81531ac212dc2908d270836326c35bc2272df654f220dc15308363582290c1531ac2137464d84d3172637120a9cb37158e2b2435688610dd6393425d85211a4e2cc435b82771936089c083953d126e24ec444892b122a211c421824903523f2410c84df00f6131cb36815312cf4e1409b46b79662349c59b84db001e13546e286b708b233d235bcac715921ab443086b7111222349cf934e8d6f39345638ac90d5a21843fc88892dd2211c4218e1b270a259c71b45219c9a12ec59b8ac715921ab443086eb0c62189c26e827719361c0411384d31b8a225426c800f128a34e40d489371fc60864444888d125628b44ea8521286e20ac4218b69252a15a445b8fed01be38ac3f4934f0d9216fa220c8071fd24a3a08ac1a30882045435b8a4d0d122f6c4af800f11ae2dec10389a11acd2936267800f1702257e46b94ef1acd1ade356893509aa09ac26e870709922dd426d8eeb2ae6426c33888d72d3117e622c8cb6822b068c35688610e0e17e435b8a4f022a2e045bd8889111a20ac24681a92e0e137cba296ab149a13fa08ac6ad126a09ac387811526821cfc3a38287050a257c5364a4f895a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c6c02386cb024e09a21c3c4c508fd0e162f88158858345ac7f1807b0352056493e8248825b16ec2de850d260d029653c8095022a112443a8b3b014a359c25b812d1a5e239435b8ca0825b12dc2688ca129de173c5c640a5967604b46508227134257a4697953d020e24ec4b284c7014a139c352870310ca07c41ee844f055619041c286d30daa49d2052cb3b025a328411389a11a5e54f449b892b1276259448a81072bd21a942738235159e2b4443281f107ba5c14052844f29d638bc15582c1057e211c4218387070a0f9455b8567005a1fe418e85790fcd268637584cb001e34e449b892b098e0cb44d0822705320f1c1b180df09da092a2fac0cb076104b611a8acf15a2395c26896e303da09b44478d2f038e04b471d88170ffa13b42fa422d8dea08b24c6c1092751215e304885690eb045404a8a790892232c25d88751ad220dc4728b8d19452396266966e90eb2b4c56a887509761a9437588e51946089c4c6886503e20f7422784cb055634c41dc81072a7a24dc49d9299040e5c3c49589650eda210c7f49295070e0e142b38e310ff20c7455b965c931b328c11384bb001e34e49d58937127638c449589150496037c27384c7065a47eca0c91710be258bc71093a919f6260e1e3957091cb21d425d86a509a209b44478d31268206a41dc807b0e321c7437a85f124fe38c243ac8cb16791d3637a8a6c8c831a1431d898c8beb131c85e4449812a045422485f5177e2cec32086cd88ce359a320c4cd07ba32847d48471105653ac67c45f591962f0426696851945112622484ad8bea2efa224c1150447003c465845b1781028637a836b0b7e16f430991da812b04543188095089229e413886cd01423f2432081a9194237342568b6c8143138c91e86eb0c4e1b040508e570dfe37346b38e2f1c76003c11488970445190613887030c8102860f686c104e248f4a7d86ad24864d043a3874d0142204496e82692e121b2c0c0871a8c831b0432046cd9196045404a844914f21b34138923d27a643bc9f28dcf194638c471095071c791b3646586310e0609c43608ab50c8307b4356886515b63f24b6f93530c5e067c47245cf9306003a224c44911962efc53c844911961a9432085cf276e2e546508e2f0d8215ac71d4641812a11244658dcc889329e43528095022a1bac5ca8dcf178238c42e7868f19461904b5884fd1c41066644484491119028649a86ad24864d4c9a0873f050a0a243a6816714261fdc1b34095822a29e435294fb033221942668b93176607c4b30923d04e25c04110925f014202542658ca1044e38bc70f88751ace131c11b81f107ba08d4227802d29420ccc3cf86cd094d2ece5c98bb3182f4e1c5df4bb3833213346508b9394f206642668115172607c491e82711f92497c0d488cb09761bac6518e311c42089c4c8c99127952e4e46584bb0332133408a8bc11b0e328a0ccca790d4a1c0c08a86270332003c5c9827127a65abc9f286c51cae38ec70f868b0a3e2eac65084d1126a205cab98d2f2d3242825d5c85d0dfe4dd25c9c45b177d2c9622d8bc2833329e408a86eb0976232c0078ab51946251422d81a91782066422c8cfa956b003c56994fb08b62f0449a92430bf129e608a858fa986235c4658e4e822b29e42c78ab509b621b426781f1022a1bac4e48b2509b2095eb868dcb193e095c7298e2d26d634b212bc2290d4e47eca0c85f11a42095c49b893b125624548f4961502b12c9653c858f03e221b455a8bab13931a9c383827124be5abc9e982210d8a1b2404a86850a3623122c0c5811ca5163e08a858f0976394a2c7c00f022a394c55a858f13922c945c98bab022a4eac64f4bab822a2ce25c9cab5172604547164b93822a29e4353917123f6506459c8dcb193e38742f891a91c7234e40f4868b0d6250144c4843f2db12c9608a8b391ca629e40f6826d24b21b2c13481012dd617c426e81151726039c6e593c3164a504a5c9d2590dea38b24e4cab514f2045491e827127a65abc87793e50d9617c44538c9f1b96394c7168e3926f63872453c2710d4e07b413481692681163e55a800f09aa045464f811514f2163c37586a7113e089c69c81e9126e24ac12588a71c5a039c59c48a7a2e2506459c8e1d1c721a2c56e88592809163e53c84d5022a1bac91e827127a643bc9f285f1193e394c7168e391c3a1c041138d390ad613f449b89c9136e229c2c74b518d4e09c45a84b81a1362d0e1be90a6964b0454b864b0d8d1657aa57ac4ad0976374255bc7f528d12ad655a81151ca502960e380a4956b04542c04a79822a2ef455a8a79022a133c55b8c9e917f22fc67b4abd8dea182495d4ab9a6d2239cb4f4ab78b9e372a55ac4db14f304545344a778d8a4ad2534c00f08b62ef2533d0432446443a522c0a32779286e2fb8b42941f089c56e495f86ca286c1b44829803a07ac9be472386ca56441b4452195764f8a117c4f12155068e1b88a0e822b218438381a30d5a04544af813d0a420064462822f0e46291400781f12cc253d42679299040e16bc4148a67283220149c2800d10461cec95a84c9089e13fcb2a8baa94cf14842d7895f045e1c8c4308019118a18c43568b92948b257c290822f0e46089c4308019118a1fe435686eb1a7253bc49b893b1a0a1ebc4b281072d0632dcb7495171aa220ac56e8e131ab2) (q (ReplayFast.packedGroup 6 0xc8c0cb86f302a606bc2f581cd001e2b4c00786f30bd6232c18f84511ad10c7e007831f035248cc42094e509ea12fc25d8d391276270c0f482270de617ac31486a50e06218400c88c5258e5abc2f885e12756174426f8451150235542fc85110b324d94aea45e18ff221045219747270a2c14597810f27ba4fa4593864716550f6637996ae839b1bcc2f5800f08a231ca0d7c323032e054c0e681af001e0f642f0874d177d17864658bc11b1e35a21ecc00f22e61bcc31486a50e06218400c91990e524b1c22288c504e618440bc8183172a539c44c93132e8e137c52a85e103520c7c1ec45e1a9ca47741b343d988b61cf44798bb0870b03ec0c4431f897625120e6c153035e003c5ad845518e506be0cb832302a6212491981cd2a0a1a948f692c704e62e5445e419786461a940a9809507b221940cb81f1192e293426c84cf13922d8c6e08b331c8e088c3788d251546041cba883d31276039c0d489151c4e087c8fd807b0709065e0cb8b63099e29320cbcc97044e21943528bb5149a13642f084cf1b8202ec8f88fcd126e2ad44958989145a545c4468e471056092c06f81af112a349424888b7063a0c7c3f486b708e2081467883cd05320c3c59982731f564a540cb46b786d210a41b343d98646054c04a88e5149a1adc1ec800f08a2356a1eccc9710c20f6459995171e9216bc421800f044e1a940f48d39275624ec7138915283245c48fd82550be22b0455c84df138a4d3c44e934919e238d44c68e1895732184269966d0ff2349471a93dd1c312ad65da81b11ab5293656a8e468d6f12ec72345e18dbe1bbc38c8715253e389a2bcc8610d4a4b9cb8a43238d6e054c19182770bc215e4372858f17b6235c20d84cf1ace13645ba8b7b23e219c45c4966507a515e62c7809502a60c8c35b85e10af21a7c5be886504ee2f6c26784d909922cc485583cf111a0c3c9608bb9156a119c6b146b78bc229342f086b6928b1bc44a247e78be64bb22e7c8490b9d0c8e2c7815315a217843f3832317b6089c34f86290e0e218400c8b25149a3bc40f89661099e2dd446b8671118a081c94c928d108221145429385043e38ec0d48ab8964b13642f08323149b235c5264adb83921442564c33107610c8e3f385e115a21a7c31481530b1e2f6c4308019044e23146b08e4d158e2b24b3781f129e6133c103929909b21e4c6e28841108a349c5429385043e38dc0d483232d3d1f9e0a985e10fce2f6c37288d71712359c25b91f0956b2ee46c78d608fcf393464d8b7d0de22ee48f88d608bc32b4446f858e8b9f49e43f34223877234920a9c5cf012a088c13691ed1c8e054c56a422395b6088c2568bbf2e061b3223cc4792515088e2e78adb164a178411188cb0bc25c0c384cab51781178637986290e1221848cc88df0032231412e82612316178436e4b2589ae13741114adb812a391c04a88e509b62b564658e4891cb0254472447988f2221a55ac4671ad11f9e4248ab48b9f2b442c785cf17ca21843f381ed0cae235c569c4511acd1f9e26d800f11be1f9a2e7c5cf17c906960d2918a8b9f2b540f688610b9e195e34f884903962b4c32b4ad588b62ee2569d5091f7d2b4604a8578956b54240e58657134e3ed44434a798c52474437b85672da929b6431923b0ace4b924e0c26f23d926863658225250114b634f862910ca1a14303928d0a592646131904292cb18a4afa920491cb003c22d8bb490eb38ac46b8e2e909b17a412a47e79712235c3a6c4551acd1ade00785cf88a235822bcca871c81143625b84bb1ad512363758990822b13ec2464095822a02546f74115812a045472a44e5aa76282a0e3c6012701046e08d827103da3f0c3608255038d13160549340891b15a42db41c7a4ba00b40e3821a8893089c1148c7e87cb3f248c392a685871a2cb2942c1909a0912134d14b21ce0b6c87e40a5964a367a04ac1150dd6025453c86a5014a293c2248dcd167608a416195e907ca2efc27281ed04da4964b7586cb0be209a408082c087cb37341148a4f09890e1e415847e858702542248b3b014a373408a8e57112e2b3c5688a4f14f21a942868bbf09e20f946508579001e21940f89299040e1e8c4158b8d091a06a410f807b070e0b4c1618937272a4d640808e3b22f2506470f8d8b1c5d0b0e0f88865045224ac4c49295091e38bc1e89171089e0b0c27f43879ace2efc00781f106de33e418782b929c20c3420f90d3070e43d22bcc85d1a7207a49d58e2f283245c471d85791c3d143611484c48893029453c8095022a1434465844889cf0c1c2274449949e112411486a509ce420459e8d310e9a328c38096130b9e24dc00781f12532081c41586b68e9b1a9438181ed04da138492c96eb2582219494c86c50d961bd42ac868504d2177430e450d822a029453c80950a1a232c5278449045242043528b3d15aa2b4c27883e519461c042e7800f03e24a6410387a3105612340d4821f00f61adc49b9395020258bc8bc94191c42362c71846b78dd6189c4958a2d13aa4a5445b85691c621fa43a645cf9a7207a49d589371c622624a0c91712db238f44e08e208af31a2ca0243e583da09b41f2925909921b2c855839704d1143608a80a5149e29e435284e78892232c1148bc1098b3ef4415845b08ff493400744499196373a1f2c6a503da09b444792592682) (ReplayFast.packedGroup 6 0x86a039c095119e01ca052d22d065501ce04a80730c4e1a340d280a5043a1c0472b81cd023609c49e993e51c76387c26c851f2c16003a0e6c1a5014a087411381cd023508d6b5790ef0d96229a052c1a500e6305c0d280a5046a136c6504235834a12b2052c0a5034a0c7c03980951682329c5e18dd304de06cc94d892d13965ac49f08e23279624ba052c1a51cae134c052411b863e069459d40a5834a029408d8227046a073691e82711a5e38bc9e993e51c76073470f4235812a0c7c0d28e57099e1174588411b834a046c2688ca082371d340d280a507a60c7c11a811a87a713342678ca682372d046538ad71ad6046c96e40a5834a01cc60b81a5014a08d626a8ca0814b069465384cd034a029208dc23502350c7e1e987e7012a117418f43d3843a01cc3f39387012a235411386eb100610d46e68a4f1a5e2efcb09810707a61a9c49b893b035224ac48a92a7252a01ec71784252bc910d621a8094900702542678434843b01cc10e87e6863f1364007421d812a235465084d5063e1a9c26d81ed04da293c04a88d50d1a117443c821d1af606a41148a7e8fcf583c04a425796e24962039c25700e62d7a3a6c46901290736b4f810f039a24ea3a5d32b29c91cf694196688e631a6c37993fb01fe1cc4ad347298bee5172384d70d1c150ce64518338851f0a5414746cd817e432235bc16f27dd1a662c7947284d717dc99c412184d6048233ec035104d191e2c6883c87c722841f145f982ca571a032c6eb00c9178601b94da8ba31d74b3d45998d422b6a2c9c0511989152e46c809480e721c40394549873605bc93045458afa164a262c4c5124514b634a85448a231cdcb7f450f8cfa493a286c69913a112fe2f9874a84af095c8f644bb9fe23eb40a28f9288eb1bcc34d836d06ca033caeb4449a2c2575a1f3c5c90706200a0e6c9c303990c8e496824484af02541918257012a46ac191c31f04da02540d28ca1044e0f9c191843588ba003a191d2c70be2072ca7284fb0de61954425826d194209c459d8acf10e253fc34d862929e607c42a483230a3a4d2c70f923700f61a5443785411c7658ac4d543e7863e09b40d28ca1044e09c434d86290032359c963966f064717c443694f32a6e14742ed84d91c762c1c9c1431f812a0c7c23a8094863f23545df4257919e395a0d2c8d50129054e34d8b94812b054c04a807316bd054e18f807304ae054c8f6832304da11241388af5258e17c4379869b1b96003c59c8c9f1a724eac49b8e2d12562624516941907ce468432a81cb29ca287c2d281a509be01cc12b800f08b20f9c8d08153275638b48b88435112a33dc4bd831d078e1ada21ac07304ae003c69c893b122a38fc67e810902b20f1cba741a580e6372c57a83b3117e069472943e79f42394a191c07304ae29a218fc32309a60f9c09e889f02a610d426a807302a653fc09e82572e1a003c64f8d3908a224ec8d08915063e072ca7292c70be21bcc34d86290e06506456d85991a421b740ac807b043e131c0f7953f046d10d625d91ec87cf10d40a991ed04e20f9a21ac07302a6134c96391ed0de612fc26a8273088a327c30884351a7224ec4e18d2d1c5a38e4adb8e1c897f47b4963861709771354139441d883a107c91944b79096143a21ac257001d03ce0798188864701cc701425780e6095c26c8e0284af01cc04a8b5f04ae01cc21a425780e6394c19181530d3601cc3788e0323da2e542678273167207c412b432380e634b40398323086b136c701432380e638b403983232e1a0c7c1f3c07316710c8e0a986f30d3601cc64f871525965abc2f886111c3a2ef471c851f27c6043c2b59534863f01cc0a996d31a5a38b464f810701ce4dca08bc7fd022d07ee9fd940906cd07362b587e6835f429c1b8909a834b1bc444a92ab27865b6424881a901be0f4414c831d0869065e27b84f901f9054e2c080738646054c0cb81af07ce0734a0a84bb097e14344658d670a9650544658d67096e34bc0d2886503e2466c11386a52e022ceca9e8107126e24ec963892b122a17c4a8692952bca38bc03d831f28324a9c0fd80731c76206c24987fd20a514360d2941507ce1a942868d311cae35a43788511044e5c0459e953d020e24dc49d92c7125624542f882492c1a579225fc323032e06bc0e684bb282a054c29688cb1ace132c25f854b88ca33e225fc1a5097d14b60d294151ad2132c25f851188ca33ea25fc1f110ca1a94b13881b254e58949a2831f2cd112ee0d78207039b054c1918197035e0f9c37986a5039a2124420852d0a2212ec8cc84bf099e4b1c1398457099205e430b818314dd12ee6b484bb03622f02296c8cb0d9a2efa288c4d9039a212438444bb9782395c25d86f11f9912fe42491730de61c0c8cc8019097e4b1c22284cf2e165cb413986172626165c9e0894c897f005400b801310921bcc3818019099e5c2cb968239129907ee0fd82bf089d0f9e65083e70a2212fc0d2c845108213640d243e79942144442484bf18e62d6c43286f32332006496384cf04e623142f8861118fa185c3fc8c95112a0f9c6494511aa2e12fe4658ca2834b21940f8919b0e0653d4b3094150de618a435284cf003223149639299251a4e1440a854b25220694227431f8d4a1c0ca0c852c839b219435292332a0a01548f692c7110a09cc30b92c8835f))) (q (ReplayFast.packedGroup 6 0x11ec0a485fb28fa413a23dd04d15b6452a1e0c36d01f616d2132c4a304c903162be80cf1f723f647ee8fdf15463f0407d8aef02923ebc0628f9e800b02441b68365000a3ee423d93ec800b00141b683c108f705c41178c3c87830db413ec04515e904463018e04800b06f40488fd91fba3f7c0028f9f06f605242e483c112da25a48e1890f21ee00040018110800b02441b6800502be3eba002c091037a3f647ee8fdf000a3f0413e8364873f2c143018d2686f314d452a427d873e2c22002c7630f9609f43c4837915461efc2c290f705223f5c0008005007e51bc7d3894f054e278439a8fe1105e1faa0dec09106da06f42be85a708f6455c8768fdf228e1d8c149894b11de277c38f89dd20a61da4603915493bb0db40ba85b594160d9223dc36d037a16ac2ce85a70afa02441b280cf01f611ec7828f0321d63ee487287cb0ec21fb4502921b0946099481c947b218e0e74584426587460994ac3447b837a0db407d85a70afa02441b289dd141611ec56b90510b6a440223dca8108f641448a9837b0eba2b5223dc76308f628248e182932096450c56dc37b15a92b5e23d8a051412486c8e1829321ee43ec0008ad386f251ba505c3a3161127767ee8fd7249611ea0dec09106ca0db406781bd1fbe251e022817501fd1da62c98a81228e440c1498377141506f6048836d037a05e40ba8fae837b02441b2836d019e03fc017804d008a01447dc8fdd1f4e3f5cb8e87cb0ec625044a3894b1286277448e88ef13be25ac23d87eb0ed23f045008fd3080206540de84fd28fa3f6c5698adb1f5d2b563c0887f09e2341a2dad14528f616d41494ad38b262a047eb8f9f05260dec505c94312d647aa3dfc7cb1282252c4a189dd11de25ac3df47698f120de43b44091812206ec50549d1a086587c4e84a0ba25e15f4869912d0f96261207ec4f701f926163b1944928cd19668aa90ed228e168e29d93f0818b098c062426584ca196223dc763294903161cf95d88123024403d831b17cd02461b6809108f601741b680c52252434c896912f28ce59344a488ad244e23fc89885e1224e3084153852f170a41e2062c05d018a455c8a790ed02a200d4a338949244e23fc2f0808d228e14bc61040c5818a0de44a7921b128625a41e0815121ce519c8a6447b86da02441b281bb21a644b423d90f48b1f1614893447b806a44bc89480cf28ce59344a38949115a261491388ff226217843b6912700a2308450582a70a5e4b1c83c847b2086016c0a3808c88f70e7c2d184390db2163cb4e840d08f5255e1ce8bfa907305440a2904c8c8b057c84d41bb89e230f209dc8cb18790246048859306ca04ec869912f006a5c744a0921b28f6410c56d90aa827720e409d81bb20a643b41bb8b01006a1914b8e41bb818a253c90d894312d2519c0dd90389073455c87580c5006a16d4b8e413b8276439487687610f961e240628379129e255c90d89e1133625a43dfc7eb0ed3200446583be82770d9401a971d1282486c0628adb2179024609d8b070b260d940678ad70b26033c01a971d128e25244a5891d11fe23bc3df9127208644b4897876900b61f2c04887ed01fe013483c840d040a2e1427e81be8f7f00d4b8e8947123a033c569876915aa13c450092d3209204f41fa81f922b640aa0fcc205037104ee1b2813b15b6424209dc36515da164c01a971d129623bc0b18365019e1e5409d839f00e2168c41c81310db217740fc8b09224e3cfc3b482830eda1a6430687bf2d524bea584caef17f60ee461e4b07a1ea431c8809103207a519c32281ba960305141e04283a25a44bc89887cb05052bd6a05836495db426c56dc3a302c6033c131922a95af434c87290ed2072051401b81bb00b625b447e8089040a41ac848804d02f203fa048c13d02f202448554ad5828a0242569c035228a449c825876309e22b4a048c769006a0242569c14525a50e3e1c7854909aa5c9a568c0c301d929360338a4c958315645224ab98f361f841d0943305a2133c4094ab582920ddc8fb83c116021c7a551c2d50ec652941bc8a051412486c8e1946f000243da540c06b060e29a253fc54f23b9290e2ac8a4294d301140ba94be94ab16149f847a986e21e0c3d489df2d6906ee0a281ba8aeb15d436e89211025293e01e95330a0903be01e858d0c8e47340774a4d82d202d2522c78f061a4aa2521c1810c4527462e48c5293932fd4625810f1799263627e8c5692f70ed472849458f5e274a497c5df26cd1eae59b87ab1c09248e02295649217042c61b48f38d462cfa12bc1ed04ad1f8e3f196a091cb23946898107021e2c6a472caf3190a042c63648d9917e2bb40878ae6917f041c0848bf6914f2f345e584fd17a122863568b2890972184b548b088cb30d94a1982bb1215109e21484270cb120f603986ef0de237b2195c0830d2e26bc492832a822b189c03281150d85209e6d38dad106236ba401c04526611ff632687d88fcf5c3c27f474d87ea406a346c2ad2015152e6bb8df0895b377427e8de8889318a42244435ad1a400a212cdf50ffa345a1e9c01105362912195d2f3248d0c7e0738b0a843b352c41b8dfc839b23640e6421ba17a0dfc853411f905620c432a8b5e81e715bc305811f01e506760ce86dc812b3f2c09f904280e7152c0398095039b235472641a5877232b208dd2e91b22) (q (ReplayFast.packedGroup 6 0x16c87a8d97142a2fec4ae880912a21d4c91d82b10ca6222421d95f9224500be56b81bb225a00141b2836d21a61d8c01781fd225620bc43886a523f650642d38553224e43d4a13878329a20a4a0fed1710fc21e3c02886a528322e4a028d165226222b443c8c64805f0db41b280cf000a1f8456b81bb225a2cdc101802f22563184456913100a22ec407f81fd0aa643d4a138be7062a2cf40b892d483fb2974405861127a63fa40dad2c7036a315a028c1bb16da00be00283650fc21e3c5c9802f105e0db456b81bb225a184489492d502be45e42c78c4c805f20bc002878f040606ec8968ad721a61d8c1b68365019e1f8407f847500220054017804500a22ae47e5912721ea0b6402e944f1292489c47f85e1225224bc8218b930376449c7e5886115ae1a9479f8f41000a203c2ed95ab119e2fcc34284d5099e229c0fe8107292d2ec6008804515720c54ae64b9b8fc21e3c5c9c3a510292e265f58b8917fd2e3617782d71f96528487a41b598162d4c0e981b520f11e1e3c385ba97130ab46124b8584ea42aa5bec581270921d643a8de896f737145bd8daa96eb1634527458f9842163a5b8ca6b1a160ab40074a0b9416181c3bf4b6da25621fc62f4b638602365a5adc2d91f95025604a901496830b948954b3f828e410a59ec36d02ea0c5259cc217041e1a1259bc28505120d92307c7e12326183c19d4b31a17642d42c290b6965f220c342413b8276318a572cc3d11ae316a101cc3d04063182467c3650fc250ca3c3d1dd0f0e476a350c58d2019194e42087fe8773233cae583b9076a2b920cec6290d42194c8b0819c96572fc45fe88d517fd233e5f88be1076e2baa176cc6518ce233c62042d585da0b5417090e885db431c17690fe964f2f6c644497b8f1e1e5c446422da2e2205c2ec8609258e08b20d2c1a512f639441db8b1e834b2bf40d28cd8964b01241428b25110e3fa4aae4b2580920a14b4b8a450ab63fa494447aba1fa161487d46718f5619c453583b708352c6e3a197349623387c46b8e1a961737a44878ba2960f445c1b890fc88372cdc20d8b1e943b1c1c18893bd281a2872580c4cf21312bde68b88d51a5d2bd6b85888695db42e484d943f20612b6e1428fe92b21282e23d92990efd085610a903f06e240f210ac373042926360a8814b204120e681c9049080240aa401c8391fb205247cf477f86261e6c857426584ca40c223dc803063500166308c3d15ae263400281bb225a44bc4569131105e1a948fd877b254245c437a828508f6232c4408c63118a2da436b80190efe1ecc3ca88dd21ea476c50585be931b06ec8968005105e318456b88ad0d4a44c461e877b14ba3134142847b1196318c9a78b691fd61b243d98c4723ba28cc4c6912695af316c42bc85718792b565d188cb177d2b4e02494d294d7336467a88d719f116065358aaa839b0f9c0e685809547471c2274a818b1a16248938a7f225129565e288bf15cd282e2be87cb0b4e0d1c893910f0ec20dfc3f68a0511de475cb5a849b05c6410c5098fca93eb16345cd485791ae3182099c8570cda5062037c13300de2bda4eecba313a311546a548c9967a2cec4648b3692e7168434c4957963e2cf44658b3a811b00c404643378cda19bc3d09398859f0b3c19b9616929f37a46fe8ddd12e6381212bc26d04ad251e0038e9c921f243c1028734921f421c7ff858d210920be61e8c5f11aa31823dfcc35186630dc0498c388eb303541d187588ed34d1c2a792c68e6b3e5c7ee858d1fad16c62d88f9702823e7a31dcc41187e231c62145b5829603ba2d8c14502963fd22d0c887269e218444d96f4894302d405c86ad23c111ee46588d711aa318c62d819118bd0f9eb8c8e0486f30be416f90fe80df01bc09942eb96762cdc4698b3884f3098c13c427d9ede3d7c31e8ed284cb05147d741bd85ee0bd47ed40b193ea0dd41b99052800b00140de90d304ca02c416b90f484cb09940de809106d902c6132806b04fa0db402281bd1e7e3d0400282d306ca033c14480b1016a1aacb088255005a07ac31d82ea84fb09940de836d01220db413e8265837a434c00282ef1f9506f6002836d06ca06f407d826505d20b74863426595de0edc4ab41bd800a0d941b680cf04ca06f48758379218e509c8748fb521ca251c1e090e686f309940de800506f20bdc87443c18b0a31321bcc00505a60d943ca82eb873a5282141c2831f720be4874428385da0bac7ed4265800a06f417a8fb8837b0ba400240c5aa9e0bac16a8fc0812305c48554005800a44b489790d30ec61f2c0488fcb06da031489481bd0afa03ec3f68a0923860a4c89385a10b6227441b68f3f1e820d940678264837b44b489787cb21a60db483f904307ce43d40de912b1f6a0c1c893858519cd06f6896912f0ec61e041bc9127037a27f4250947d226214bcb5641bda25a1d8c4a189e121ee0a0c01f82a720f103161b68091000a3f2c022912d225e1f2c8698365019e05d407f87630afa169c3f6924b224d00161b68365037a001407d8aef018a439c0a48a0b207103160de800506da03ec5778365018a453c0a48a0b20a503160de800506da03ec5778be706ca0244062857d0782587c62985b50ec652945028a092436470c87b800115a611ec81e814921f911ee183847a8b6b45340a4905088f71d8ca528a0913fe) (ReplayFast.packedGroup 6 0x1dba15ac2b505c20b7c7ed4a4d82e2426a3b7d0f505ea3f0237bd1cd01d51a86088854785ba0b8c7e544f58222121c87a82e9218d121e08882d705ba434a173c0c516b6434a15dc0491582156431080b5149a5562158c5ef0c41084e7d7812da006053485b411185760734158869910c2061c446821307920cf40888d0b025a18540b78bc5004d04b60e682bb05621a644308187111a084c0888bfd05ce04b49a741878d3e1aa48ed412d983e2b5c03983c9067a1df402b84f50d3207344308707050a0a7c09691bd0d8e1bdc2a385551bfa061c0b5826101ba3eec13a418780e6061c1338b271b0e426c5d192c116e10b9e36484868563084c08881cd0d3229ac15d8bfd0b76122c30a818102de4d3c2ab833d178a0ac456b8d0b00e63774b9082e70a763f022abc399269d122e364931e84270f3c1b782bb067a04440e68699050a2ff42c08ad700e6383426e82770916420c3bd957d242214ac1cc91db04261ec45b441118576073434c886102221a84585816f030606045358bfd10ea155c19e83c9004e342a350ca7f268e477434e888c8aaf1a843b891bd0aae4a24abe876e96170f3c311861f101e148c5de88c482232ff415d8111039a21d40289211268e0f24b818b7124ee43f2088c87515ae106c073807302224082487c5cb16f11dbe10c890f16160b6e0398b528577312c1e782bb03022fda15dc2db0d3207344308c4b079e29ac5fe836b0b760aec14b83cf0ede1e3c8de91930aaa2efc8bb42bbacda231415d86c90b790b6e62583cf14d62ff45ed8bb904d20b6c43a4bb9977221d2625cbfd07160daa621cc4d150301cc6f44297852e05f45404bbf82d62efa60fc6cb26b92b3e0b38ace977301447da8bb924ee305c16c90eb0b12402260bcfdd0b123e5a607d00d1f82053487e42e785ce287a5fecbfd02e605dc1a88bbf14d5301e66c807317cd2ffe702807318b52ff61e7839706a22fdc0228a6b045a1a640e688610e0e0f3c1cc8197118a18cc2508ac72c352fde5678a6a97eb129c26f4bed80ea28825f2c6212ab2188a5edc18303022efa5e6c79b283e2f341664bd187220f3a05cc88d0d5202e25e6c01b099e20625e2c771237904b6af082850ee21e3c8de88150c2a1d240964bc39e3610ec7a840fd8f722f0c3a784f9138a03f25e1c7b30f720e645b44bc182e60114aa44bb997723f625dfd09b1f5e0b648484bbd872e2482567ce332df20b5c7dc4ac7959e2b1c46b8aa693c715bca2640e5a48a0392109c285042508b611689e305ae43a25dcd0e705b243f25d9cfd91f2e050c7cf4bb190fe2fb229cc5391fbd2e4e0618a4e85b72ec493b8b9305b616248754bb1a2a6162481140d181a22e4c0a1904f05b640e25c9d00905b6408a5c0cff5207a413c223903896db204484d4b63a2a643a43669022967b1d5c3ae90ea95b72e048184a81a122426c16d90b8948b010c75d837d1e35287e7cf837d1f8d285e50a90d907ee41aa50ac3f5081a41f24f2d0cd218e0df481c49e385ca08b24d1c9a321d20bec7dc49a385de0bc47ed495188da27e42358ba48e6b455488c8381209d06d60da900c8d430ac439a86a12201086e01381fd81ae086a028c051229a07f4812473585621cd417391530b1a408a109c861269e221c92287a104251f7e09f8fb88fbb1f743ef4811a006111c84842c9942e0b2416583352cda1cdca1048098f02163a3efc1b503761da4223c7830eba1e9c8549446852f111c14b47dd83760b6c3b4d1550706413a223c44705b60b9c7dc4593ab1e0b4436b879d1189163e3ae82f329a219f229ccfc709363e7a28cc381217914267e38fdf07023e7a223d0e91fb60b6487f43c18c521462158d1431fae0b9c87d421b8436426a116d0ff05e2431a0fec587228906ee8768383207106d681383831fe90346806814320790146ad785890b0a407a017d0fd1f82051c81e4027804e440c87983812079009e013844706fe414a013d11d070640fa002cad700a21a9400281b518c1001656b80270dea0144352871928322e548fd9171254200bc0dd8f3f1e822cdc002878f0ee246f418080d110c22e6c91b836922c2167436e81a104ba08e42698137033b410c6cb8a5481a306ec01780050ee22b5c0139171237a29147e5878f0dea0144352871928322e548fd8f3f225a3d04116881123220dbc3a487e10fbe1f74112910f06d2013c2c99127053200dc068885522622224456886518922bc462a8c25181e319c29c808308a212244f18b5681a31d8437a857d0c62287c2849673133e49640ce91d709062792028cad7004e45c40dd912d000a2db43c78050804f2b5c0138c6101a21a940dacc3d1196268c63140d183762db4013c1bb225a2b5c0178b37000a1dc441780d1004e07f40da91bc83fb1da430c83c1224d06d614c90ab02f209c40da40d1805e06ec896901515023132013c7710f1e3cfc7a0804f068e03fc887801b004e02f406580d105021f3482181fd246e45843799347224e13cc2c782b10f7a545c56d95f92afa201c8919079059a01040ca90f500c25b3c50a458fa68e449c3b8880f22ea2fcc5b191bc83fb013c07f80cb068e443c3e680d1004e03343c78f3f1e8207f48c886f3268e449c2c783c1878244a22c7c71121550ac630e8e17225107f6821910f0d4a1dc43c79175148a46f47e582d30602)))) (q (q (ReplayFast.packedGroup 6 0x194c6a58dfd036e253a048c1630002001403980f517fe1784056815d02ea05c40488ddd206242dc1bb96370bfe2ee46f481250d31178607a8001093700140e68bff00e62d041e2803f10561a644b088611bba22347a481f50d3e2e8c4f489011bf90f165a080df0b1e00120b1c5e101f6073407a800106321ef418885e1027a0d1c1e2861b02c608545dc83b1101e1a621e2c00500e637a45ff8aab166e0b4c3d987b90f7a30846ee95230bfe3f648a691410ec212b401b8dfd0d3238345b483c525a622b44b690e722a247041a3974709360dc45dc45e1839a037c000800501ea2d0418c858f97fe1b9403987bd1bba07d44f4892b0496089c1148c891b5613d626a8698893744542f09116873f000418c80f484cb2314b2e9254826b2cfc894402f84ca42aa000c0f5079a00bc00090ff213604b613d887f052202267a4806190c21a6201fc8870399000607a83cd0002018419e803f005e03d4169839f01ae056a030c03f000200bc07a806116822ee419e812d05a604d40ad827b039a3d244318088852320bc0dac0731c15056e43f8810826b21fc3ee412d85a63d8c7b2904f20461da45b190b9027e452c13d82771fb602bc0f682170c42176c34287970113230c2d940618716000201fc341000300fc5a18b41007e03d4000836b061200bc16983c7177207f41cf87830aea035c3ab812d214e1adc43f87cd0afa4bfc3d3403f81ea00041b58309168200fc8129051027e3f7201fcb4101ea00041b58309005e0b4c04483c717725c843c1875710fe1e9c4fe89e1007e3fd481f87cd15c900fe09f837d202100060008b4301ea00bc000839f0196040406f83b316820f1c5dc8bff007e17c4af38157122a27b49d281fd0bbe188409a85270d521a745af403f86a22cf4169803f0aea035c50f403f878e2d0406582d3008a41fcad495890afa2ffc3c1887f0f4e27f44f087ed0fe21f3446b8043222e073456385810d32599c354886103e64ad2000c02f01ea000482883512236454c1be8061167a056c5dc400186a200bc07a82d30002017401f87830eae056c5dc89e51762163a0adc2d306de2ec44f9403fa232413c0da90e88003037c1d982d309361e0c3ab8b4109ea0f1c5dc89e510fe1e9c4fd89fd2436250c8ae8291000200fc962845108aa30f47028ba3015e588c0ad44f59f8e5c4c7cf449bae420f1c685439f81ae42e21c6c43b1fa502267ed8fc709ea3e7a017c0f5079a022407a830f005e0e7c1c6834109362b9c6078b4089370e7c07a8089005e0d043b19100873f03d4044802f0616431c1878fc122020b4c1b590f30f9a0e7c49789850afa503c3d5439f81ea0f1c10d402f81ea0c3c0448fc1207a00bc1a08bbd201900be1878fc1207a0c2c863803522020b4c1b590f321ee0f1c4a0894923ae23fc24d91030f1e3f0481e805b1e362d04017839f2135022607a8089061e3f745989025079a2d0c8288bbd827e2d02598c08901ea0f1c1a0911b166241445a1c0d721752cc61be8d0a960705dc85d4ae78f1e177c8c9492f879a2d0a1c1cb0300e62b9a0dad7231282519a044c0f5079a0f1c187830b05a602241b58b41036a0e0c3b1878f125e035c096476386160f3406b838f96820b4c85e900321221f2cb728763238a2b921c1cb4106d63ee47cb87632dca252c47783831fb22b943e487cb2d420e3c7ef4ae58fda1fac0738ae487073e5cb72894b11de1d8c60b8faf2896529413b87c91fbe5a843c784d50b6506d65a0836b177203d416983830d9a06d43c785b3232651b42ed81bb04f609dc0f688c316623aec09f8e9c8377400c09f9030836b06ec0da813f20a61f2c4c280e715ad1b363669021027e4132366c14d028e3fd21c1cbb91cf639f47dc8f971f3e1b341c18fd91fbe1e3c2d991931186176c7d7827b04ee07b4598c6850b571ab40e6408981ea0f341e38341043602242d58b311687177c31087bd03992cc61a083cd0616035c1698a1fa122429c3e689850afa503c59845ab861e15d606b8fae811303d41e383cd0682086c3c78bb9061e0c2c16989e5148a022450f805d006a519c4a488ff16860e7ea36827b04ee07fc12e808f0a5e188431185d70bb616ac2ba40898ec60f1c5dc83cd061e0c2c169839f006a519c4a4894b11fe23bc044904d06fa445a044c05d078e2ee41e682d3168609ec0ff8089011e051c9ec87cd207d2d0e5a1903097732fec0398d16873f3ee47ec8f9f1f8e1d8c1be87cd2e460e7c8e5421b8436342a5d8c87103992d065778073163d29360a29458842b08546cb46a18092557227ac7571761121e43f858e81eb03d45354111a5a6439a07ac11101ea43d424382f721fd121e35084f500920734b438771022203d487a91011e3a3c6c59b800500e61a645558e0d11be22b4a1b8dfd220a43ecabe884320e606cc5d184870156293454284ad091625d2243c69910c219c425089c52c364d3a07ac11101ea0b745a040f585ba0444350848701ea073480a912d2d0e0014039869911be50dc893858d17722b049a7848b1bd12ee68969015224e16345adc5bb1bd103d6088912d0d42121cb438049166e001403981cd012203d253fc881110629fa07acf3f28ea1a6443088df094250dc35485590a9a449c89486850b0a01a46f48aab257203d40f591f496170b5c8694a7fa5621282350c1110d42) (q (ReplayFast.packedGroup 6 0x83a132c07309b213740078aff1911085e34c8707006a00140398e05010e00041b68365019e09940e68861042e0e8455c855310320afc03b807501f628ec26a800f078221d46ee8c891bfa1a2c57c421790c2085c1b24265806a0d9434c8001047607344308217a69e59b41ce889d2865021e34c81cd10c200d4043836d000a01cc0008b1f042e0c0417f8f4904f6093e21a90aa842f00d434c808706d2000410b823b87422f3210bc035000a01cc66c8aab0d320734430808706da0da40008287118a59b400c889b113a3fac1ce82a5067652442018134841f526c09a4087806a126c04341bdaace02c60588a66810f00040438035037a52c434c84db04ee19c485541bd810e06ee1d58000826b06f489582fb1f95021e09a8347006a021c0d28d0b225e443c8558381132209da043c035000a04d400080731556021c66c8287007e1dec0e6869916d21364b87800f08be2e8a043c3470ee2021c34c41878506434c7e582f3225504d601a800500e62aac66c8365019e000414381351346423477f806b008a4ae4107802d042e18bcac6929907cd04d601a800500e633641b280010f2a0e740d28b8d21a5049640181351f95021e3ca8287246e0994a9b8253297500d60008035071204943cd85b3010e2c041274087810e000401a8389024a1e6c2d983cd06820c0c1828b41039a21847a4816184f604b60dd8fae824b021c1e68087006a0cf41a08125071e42ea092c001010e0c1413d81610d3102fe3668bb281731e54a4d807717d9021e00080350712021c3cd8089979a16ca043c08714d6000401a8389067a02244d1806b29421e7434c87070c661b642258641002651440e64089811229aa047d299017102260008035067a0e24a4f89a2810f000401a838900a3526ca65801b0db21a6201ac001006a0dac17e8087011201441ca94b1039a1a6494c84db04ea42ea044c0871ece3da4000803506d60bf43ca872b0f0a1aa404483952962526c43280750c81021e000803506d60bf4028879b072a45bca5882cd00ee01d4047946d010e073434c88652532223426d8275030e1aa485c90b50a762c446ee40878f0a021c297829f1d763a747af8647017e04fc018858d0ded023e000803506d60bf402883950f360b3403a807729622eb47cb8e7d1cf6021c7ed8bff089a00fc415957d10fe3e9c148929907822b5c543807304763ef45d140878ee22882028c001006a0dac17e8051011229ac0e6869915ae2184039888d0d5a1aa45d180871bb9016e0cb805a80a30494000803506d60bf404783c900a204b4035804929421e740e681f5a8a22232096c5750a110496000803506d60bf45e8408f806a0dac0008089850e1e543b88877032e1cac02dcb690d3100d60448b03011200041a890eb024a0b4c182830322a63f7433e887f006a25244a588ff13be04b40fa8acb20a2016c297853b0c46169c8a2405b80b6023c0ff827b217507d68a9914d0a7a1eb2096d1531012455a07aca7f040d0226044800101ea2eb40968177079a29ac1a881f51f5d04b600080f5175a02245a0812d0d322b5c0e6807312c221846ee8f4902e7020c5d1412d9fb604b47d74161aa02073207ac089000205cc17e830301ea05842ba82ef217242f48488781090d0bbe038839304f6073410ed2992e1e0b4207ac08902e60f34044800102e60c0c17e82d317fe2d0410e8d0b0a120bbc34c839f0afa169c07a8658873f187c1298afb24a6164a177c2ef20a6051c8a742ef81ea180c8268381222d08761c8800082e7000410e817317a10876535812502c205dc1e48d0b06a214240fac481217104965e8800081eb1f2c0928381209e03d481c4125a19a446407ac2f31309022600083050f2a105404480f500020c1460340f586a2000443b812501ea0bbc81c412586a200041828395079e05dc177909081eb03d40bb80510a32429a07ac001060a2f42044c001060a02241ca83cf02ee3eba044c001060a21dc2848bd100a30f245dc4001839a21c40289101000243d4002807301ea0b4c044836d201a049487f81f52b66526487e903d0012426a0fac7570bc104960288089201a00041b68369039a44040028073166e03d43de812503ea37a2044c1cd00a24404000800500e603d416983c5073e0c4c1a3821d02ba426c044827a873f0e7c1e2c1cd00a24404000800500e603d42c78045078a05d407d86b68b1f014407a8001000a073434e86450b1d1ade6f493170f55163e06f858f16811a7607a8001000a0144880831100e60b4c1a3821c8bc325b44b589ff13c21eb43d3852f03ea1c7a10ed0f521e640f410a920921a907d62be858d23ba43ea04ac5b10129058e0b893ea81231a444ca40518002001403980f501220db40e68051061a00fc5ff882b02c61a64430888d1e92061c34f8ba30b7637f40d9965882c70c3401f882b17fe01cc6f4869912c221846ee888d1e920a642ff869f1746352cb278dfc81b31b7425180d91031014604881cd00020db41b48005166e03d40288319024b01cc55587b30f721ef40928b410d322da41d291930c161e1a092c0730f7a377403087b90f662ffc55581f513d21ebc14c8d4b0d3238345b487e12692194c6fe821d036e4afa028c091039a000407a8319000a01cc6f48aab06da2cdc3d987b90f7a01848ee80510c361a645b493850532) (ReplayFast.packedGroup 6 0x1e3c4b0402b804e1a640e68861000200ac1e6841b017e0c3c7a48343078e0de4685402b800a1a640e6802700020f3442585a9078e342c1a18a450b361c1c46086dd083600ac4308f4906f100ae18782170259009e34c81cd10c2017405b802700560b6420d402b804e01740e6887105a600ac18a8165050500ae05b80270002001434c805d075e342c0e687d50eee0d241a0829900562bd440a402b839a21845638b7d024603145938bff15ae1c345438073044e352c9518e0c804f0004002869900ba0ebc0e68861158e1c1c3ea876b0f1e03043de8815240e2df43a7889b004e00ac1b1875901aa2cbc3e7402b804e02dc186802b0835009e34c80010ed6073456380050f1e1f5402e83af102a2df43a7889b2e3e21843838119004e0d8c84c87cf099e210c00783110152059411789dc804f1d3c3de9207061a0a6c14c95930ca64d54b618977004e07ac4d340b780ba07345638001000a1f542ef8255075e20543a1878f2dae2bd202ec05d0096106c02e804b039a21c4169800101d6342c10a8349016e06141588b810376431c806875d0ba200ec4a492d323aa01cc47140b7800203ac02e818b031202a405b8699039a218456380050faa1e3cb8f9349102a09d42b785e909b619b4007888910862b5c03989dc81d7017434c8189031602a426e827480bb01740008699039a212c2cd85a9000a1f543fa80eb1a16085417d83770c422054354897a86ef2b1c5be42fb8c5a0c4a075c05d01d61a640e68005101e0bea075c0010d320734425859b0b522b1c38380050ed603043de8621101e2df4685889b01b2085202ec05d039a21c4169800101d605fc1bb8d0b042a0d241414377815204f434c84dd15da2e120ddc3771701061689590ff06ee413a075c31900bb04f434c81cd10c22b1c1698707000200143ea876b0f1e5c7c06087bd0afa16a4305859b0b4a095440a9349246e137426983a51306136436e83632d0e003c14d81850ca609d40ff86ad10520fa411c81d7037602f402e90f3207a3f0487d907321f2525401884f3032a2a3c47c405d871a00c402e890501d5056e85c815b21350de613d8ada856b42dc15a90aa835f06bc5c24341960e44a219bc18b298a062218bc7d50eee1fda189c7071182036217dc9610c410bce3ea82d485df218461142d980560c4c4468f4900921aa498a42d583fa1fda0a0c0d70425012e025814105b10afe1af831285630ac480a40c58d3e210444240b789ee13e4426404b857e3fd2002c00500020d2434c8001000a012c1d191a3113e4d3c0e6404b8d320b5400080050fb60a240cb804b039a4d3c44d85cc8097065c16a86990c661c1c00080050fb60a2453581cd010e5c7c03a8861269e1dacb0d86c90dae48dc1a687930bde0bbc0628793031616e459c804b0a2201a405b42ef8942012c31085b885cf1f6c14492552cda55e216cd043028644a216ac0010686001215fd0150292408215ac1492061006e00d93b88563021c87a90d3088e44aa141cb6d217105060a78141209906ee806843b203503160bf81f6805700ac0629129131a3f62062c14d029e3f2a015d015131a3e5a013c6ad2d2a082c342923b110200ac48f81d6800b073400080270eee0a1414182b1009206ec34c80c510c24d3ca7386c90dae0d7c002830d2d0e0ad40b489eb0b72586ca1b85eb016d0016430800503eb01240fa42b5a69e0124142830d016a0aec4f58fea8563000401381cd0d324d3c3eb8283056208b4535829900310ac634c889b050a0ac42c093488563086c535418d92ee0632116c2b5045a43d2141c02704cb0d4c000423b928e3cfa116c2b506f23f0210dc5470edd04762f393b50a524e6207ec0fb06c5009e08e80fd06c6009c0dd815d0621047634c81cd269e226c00087d701fa0d8c01381bb158e04742d689eb0b9904764308b291142539c35493e7023903f601380fd0796086a07ec21b072e03f210bc25d04ed03f60e68197004e000434c8ac701fa218418b81fd111a28a419b420f8b5a212a0fec7732d9107de1ff9090804f29ac01383630376032c00094a300ea021c3b58045018a29a44f5815d142655942ad8ac70d3248e401681eb279e2da419041bb842a0ec468540c580ce52e410a8d0a81732c2c87a408785aa43d4a13912a80eb0b9c06290f4804f009c03a81fd1a1501d61cb8027804e342c5358075207a0b5c81c407580ea01de0398ad680eb08b403a910305ae43b203ac00100ee0d6409e876b010e19e403a8a430ab2166c15840758bda01d4b7b4087804e02e404387df201102e60fb900c810f38143c482d91f8e14e43e88963133658e4400407787922c7a03ac5c91be900fe3b880358172532a002c2990b4100060438035000a01cc0008e050d32085c0e6886100ea0c044b0803f248a3d24446882b17461a7c6fe81b326524cf44a78c8917ba58da03ac699039a218410b8035000a01cc0008cd900ea0da411d88c52cda006444e839d00a20cec151888d0036514409a4075842e0d1c01a800500e6073470680df0d3221843838e050dca1bec0438001041e1e6c0dd94b1059a133c26d807700ea36ac64483c1045222549e18dfd1252189ca0b91b713ae17c49ca85690b8e51346fa41bb800200d4002808700e61a640e68e0d0376083e06f807319b22184b368dab04ca345c058807102ba))) (q (ReplayFast.packedGroup 6 0x1a3c0d991cf2555023e438811e810f021ca824089a36e34e2043c31b0622153c3ca91b4805700ac939405b898e36aa028cc8b00362e92022cc0b08de2d4a01dc09716a1006e136801a805724b449989cb0229009e3768e26804705240a78f90804305347f9401d940e20b200dc6a72681001646a8b568003001400d801d072600040b3802a80030084002801b003a21dc00089a314d500060e6869910c20084002801b003a21dc00082d303fa539c2be80d7079a0d6420d82130b4a424485c8faf0b4642d2010c265003b001400d80010042008c00e920f0e6e1d1401d916f039a1a6401382e706c500ee907879d00e2526c0fa81cc804f0574491828724720114a2d802703e203d494c402782ba248cb8795f680470084002801b00e20074a4d813514d500860e6801d000a006c038800100460c1c17f821d00421a64013886112c24d3cb36847b0fc60d8a010c001000a008c0fe8307110e0bfc169801b050e04f4010816902ba02b405181650fb608bc5558ddd247642e4446869f26b637f401d85030a0214d4088912880470074002801b00e2000401180512b161a6426791a306c6136cabb4051800a006c00e802300e20c0410e869908360144168827909b655dc1274023800207f400e801b0046562c4328699099e468c07e94e68047007400283010d32008c028c29915e9008e430800103fa539c002801b00e2087414380230b02019a011d38f01f60632010c15d05fe0d8a00ec0050752006e002801d0042008c00d802b86060f3a00dc02300420074002801b2942527c3cd879f0056345446680b10c661b64b608fb3080500ae00280230042006ca50879d00d6526ca4f801d011d006e0e68001000a00740108023004e0c1c035821d0d32342c430934f12c202c4b3687d700360cea013c2ff060e1f543cd877f1026133c0e6877f2532181c505801b06760d8a011c1cd0046001400e8bd1004d008e0e6800500460c1492280010056007434c8961269e24843108359017e106a015c1cd004200043ea80050f36008c4098305003a21847a4835902c2106a011c0210002008c1a6802b01623454010800100460d3401580b1003a016c0288b0480b700840008023069a06f4015c001004600743ea802705d604942d6835f2e3e0c6a011c095003a106a010c021039a001400e80230056016c34c806b10c20e740fa83631e924ae202dc02b00460004043805b0129021e011802b003a04d457e405b86be061c00e800111f62bf4028c20f024900ae0028001057a0a1c1d5819700ce1a62013c01d00021a6420d8125041e0252011c001004600143ca83210ed60a1c1d5805a8047009c0e68197000a0c1c18280010ed61e5400e82870f7a2da44648095024a16b4311401d800201441ac801c80430e44002401d80020144043834d0112021c000802300a20d7c00282870faa1e6c40a94a1059a007401080f30056061c17996a4811302c468540878046014434c8027032e0734002802700020d7c9a78a6b073a021c0c3806b008a514407e8b28810f0a1c3ca876b2c361f0a028c0870046001400080510d320e44685834306a602240e68a6b269e065c1438feb03fa0bc45188734816f383c0398c62811343b481c83812199014604380230112342c0588699039a00140288a0100020d240cb8287269e07f40338961059229ac4b982b7058e268ca15842e8113000400280870d320e741b1819700460a1c0e68a6b00ce2184162879503ea04d2043c0050f3600040118087072a080416680890c16278a044c001000a0d4c5d687d514d65c7c4d14087800a008c00087d5010e0eac3cd8815294258d2043c075062e0d8a03ac79b07420222011c3cd004500ee80f90e5228600ec893405d9f723e9c2008fd2807700ec5cb402380ba065c34c8005050e000403a81cd1a1621849a781fd00ce02c4b3687d70f2a5c3c1a48a010676221c2d0842f0026008c42481d080eb0a1c15e81cd00cf07f45b4405d800a00043cd87d5039a07f4a1c80fb07562054305856f031217a41839244809719b433f92e6804f0eac002c699000a00040138ac7039a29ac03a841b0096019c1e7835906a6203c40685570736034412a889b04d22adc425404b80ea009c002804b07320f3a025c005000201d40138a6b039a1a64025835f041e0d3405c80b7075e19c2025c0050002009c8d687d50f1e01d420d81cd158e1a6402583af102a177c02e404b8096156404a407580ea019c0138a6b00020d4c14b40678d320734430802714d6000400287d5010e08b41a481f50042019c10a8d0b101a2c9203ac02714d6000400287d50f1e5c7c8d6807506a60f241008acf22ed01d60028001004e46b43ea971f0c2a00ac3c78699039a29ac0628d0b102a45dc069836300ea17e40fb40d3a2ee148c5ee876b0692086c5428165035d03163c787d5101e0ebc1d2825503122c941b1405d875e21843ea878f235a030440a86a90bca4ad406987210eb2099c1b18b611649009e000802706b2000401382bf00021a640e6802700ba083c20d80050f7a0d3405b83af1a160d0403b9666816f106c34c82151a16137413b82b480bb009c00080050faa03ec16a81cc80571f5407d971e804f1a640e6886105a600040028027005601741e6841b06a605041878f4904f6056a02ec39b0faa05bc2ef88150c42) (q (ReplayFast.packedGroup 6 0xb34265818d0ab2029c38a86c514fd059656a82cf0406059443286a5111220acb818073095237f403981f5a65232220b2c2cf0d4a080c2548ad52e0601cc0b28dfc83cf39940038e74835f06bc5a28451168d038eb5786c504e24f9435287032532081c0f8970101c506ee01981f88193081c0f881bb085603220cbd6eb0036065c44741bd84562eda0ddc865111a22243d1882b1b1506be22d84671801065e2158559110d03460f489da812f18c403981b3121d021eab7808680fb147c8df406d8ad628fa00ac98900d9001637a80052d5e2d0403e809700e6005400286a72832095437a87150be249648b88e0b19122a9c6ee8df501a258ac44d889d003226ac0c885eb0f464d246fe82c319b103460398e0b191237746fa8861141d01f600286f52d5e2d040688097002a1bd400286a70e2a17c4a0c925922e212a403e418d840e21940f8841f089e53843f3407d80e6382c7078c89154a2aa46ee8df51b56089c28f8109112e4d64b1581330d6224e449d89291312270c036848f04b64bb41e887fb0d5e15b4124824b064e00e40ca895d11c201f40f388ed0556138c0c3c86503e2113a068c6f5000a5abc5a080050d4e506404b80731bea03440848097044e01cc00a80050d4e506412a86f50e2a17c48b884a91c16383c5538ddd0a3e04cc5dc84cb001e07a469c8489276658ac49d868b0ff2244449489c31bfa4bb42e791d10d5e092412581a901be48cca7288410b4a0ce43a9970b19b2115c04291b32b9d04ce08b930f2d3d03460688097812e30f2069c68b010a4fca04bc0050dea5abc5a080050d4e506462980970212034c1018015000a1a9ca0c82550dea1c542f891710522296c6238c2f10c208acb158add1222226c44e93a903224d245f340d38dea0014b578b41000a1a9ca0c8c530406025c00a86f5000a1a9c38a85f122e2042444f84cf0522311c007886103d22b7435f9310812f1bd4002925917a9005600a80d3044e025c03988710dea001435387150be25064b5791710e0612a45a08ddd1bea383434a81090de200ac00781f110da133cb158add099236ac49489c714561b4c448808f27864a4445b80df089e1fa4245841d09f618fc5af40d3802a034603980050dea4964644409790e20b3a015c51f0d2a1c040f4885b290a459a00ac15b1879001604b8b950d4a00540028b5500e62e92002c015000a01cc5d14005800a2d2a00ac097172a1a949f0826f0c2e4b1c254801500562d7c06880731bfe4ca464540d1981a119c61f402b812e4f8400a84c9172a1a94343866f0cd609bc30b92c70dea45c438184a90056034c267889f09a659b424b87f90dba49ac06840d396be20c40698073265204ca069c46f1822232c602402b96be034c267957e802b025c5ca86a50522025c5ca866d0cd64f841378617258e1bd48b88187002a025c9f0818d0c2e4b1c0a68b950d4a09bc37a815b187a00ac644418d830e053404b8b950d4a1a1c337866b27c209bc30b92c70dea45c438184a9099e227c269966d092e1fe436e80d18ad22d7c31388d5031a361c933926501a2321463a89c70d6a147c286418d978e2cac61b8bc9182a30cc087851f10b61ae42ea4187829a025c5ca86a527c209bc30b92c709522d7c41881872652235431d418791aa04ce4638c8e825731940398e10802b04cc2b794e91016465ca97815f2bc216e40958775002e00542639237047228ba0c2cc5500e637e20a6c14d1c1904ee646807317ad034e1768073191a21e499440978dea034c352871904e604ec0c28ba309aa12a426488df012e2ccc5758bd301d5025e26a84c909b645c40c68083187a38346d5800f0de2078c04b8186831b132435284a918663684114928911be20ac7de8dd8830b01cc5a980d302761bd4352871917f209ca09dc13b030a132437a80d30d4a1c64139820300e6062e6a584cd218906160c2813b827601cc56a8ba8827704ec5ab41858dea034c352871904e6080c0b38b410de21a94a0c9171030a061e03986f50d4a1c542f8941922e212a46fe8ddd1bea14ac42497030d2e020c0d488dd110e003c42c87a303c64c1435d91d8830b12a40d9868f0c4e01cc7078ddd1bea1bfc041851f02ca003c0f1885d260505960398865099a22240b28daa82cf01cc7064165905653e2069c6f509520b3c0ae80d30c1215bc38d92c704e62d7c26a80f509f630f45d18065139e24cc9d882291b55034e0ae9171095205940c2827323da2d7c5d18c3d0366034c5908ddf1bee2b3464540d382ce034cb1f8b2282cf06cc0b38df91bc22b34646418582ba2e8c0ae8e0b059e136ca1d41678cb636aa0b2c15d059e12a4267816504e647b45af8c3d1746361ca1d8c8a82cb1354167416188c636120aec29102b723540a6c07318c1009e37480268283549ca3c8aa280d31a6c8f18069016504d6ada844e80db225c248406980d201b48cd411f81ce368a08cc68f0366082208ac68f276206cc8e7411183da09b493440fd8de617aa07ac5b706c216e2079ca9b00e62962075cb1300e62ba2069caf300e62b8a068cc8100e62f2a062cd4508aa35f2051c0a3174502fea1d8ba28057089c38084a916be4ca40158895104d02e669a8b86816307fc503845f1b0500ae25486270dd606cc015824906c224a449689d7139615a49d380648147382c2378d4a812f) (ReplayFast.packedGroup 6 0x21ea8b882b044e01cc5a0818b1bb90146036808500e6029c02895170856223c64440518d4e07fc02d808500e6029c0028deb155a2c846458aaf00a2039c13684dd09b65bac12b84c5293e1c2468c83cf1b0641fc3468cda80db021403980a700da021c46f8dfc810f021402d81b480db0214036805b00e6029c2548087174602feb449328810f01cc6c38ba480db01b402d808500e6382c644826f035901b602d808500e6029c00282911746237c6fe9689023d016e042887100b62d7c8f692c70de60014213807300da09c4965818302fe021c5d1847719b101b6042887100b62d7c8f686f30d364b1c05f8251000a12a413981cb29ca18ac28b821f03b606941138b41252a552c494405b822202fc0428073034a084c9e98165029a37746fa806d00b5084e0d280bf010a0014254814d1062084c1138073168212b494a91832b75084e04280bf095205861138073168235dc94a8df5125245e48db81011589044604280bf00e612a408880731b0e2e9a088c83126522e8a05fc871010a01cc0b08b5f1912029c26d8111017d06960028a8101090586042807302c2322411a80a709b602fe0428073017d0586042807319120214053800502c2006c26e96eb04ae136c54081a501ce2d020d2d07f04da1a9c0398aab154e1314a5583cf001e2ee466c81a50d19058605384db010a01cc0b08ba2841f239c56241f9814e135426441bd8216346a0c6c073030a142c6f04161810a01cc002811f106205820b7cc9700e605ba0aec85b03d24c9a049c7030c524b1c8f686f30c3218440c1918b03f625bc5c84085810a024c60584511879024e053808516fe132203ec4fd0dce01f2042c18d010a47b40ae93e5014e20bc0c887a325aa184463085f1041e131c62b8c4718a6024c35e81bc82bb30f42638085041e09440c680a7000a057435288612332064496a86c9269e084c0fc928f0c3a10ac407860484274b5435291ed042623cca8b882b0435084e7e787bd042e2d5c2388bea819311cc22c845d17d102161078251031a029c0428271105e237c064821309be318445581bd96a630bc62b81bd18a5084e05388df041e0634a8b884318c2545c415821304372d4c6178c57188e02ec68489d2842716bc26c92cb0d924d3c6178a5b14ba315c5dc889504564e145dd8c528193029c0428271099e084a042c21b041e09440c680a704e61a9c41788610322237c94785af1056210c20f842b098e0324042934f237a087426f970709ce4a9a10ec80f042d021644e87a314b6297462b8c4715de4d246c5808517cd03265788c491862316406489d304564f54612421b8d46083c128818d014e00143818273105e21840c888df2dd21ec43db928f085210ac493821b098e087458483cf293608b4ace91790a461834362953b16725482116c251026e236481d903505ae2f9a10ec5d3042d086e0538861251e107c0c8820f04a2297c5308fe916d2201c263949b09be5c1c2274217985e314c32e8aee837b02ec44a81bc841f083c417821717aa06b696a861127ca001435280a7032221848cc86c9118a2ca44ba86c509aa136c26e84e92326205439c87c3079a0a640d64217905e083c5ea80a709b6085cb768213842630f210bc0a7032221848cc86c909ba1b144ba86a509b6135427487bd079e2c240078bb9212e2f9a107cc3d17aa083c1368213801e116c5a9420f89b6029a104c8d50521080e11386ef0dfe15ac361893f27c507e63e9842b110e22242ac934283ef225411489d6832f2d4c8628c0a831b0014626418b93a6460c94a41658c3243ba053c20300e6383c0028203107a01cc16784a9014e13240b28de91a96062c0c680e32d5e43bc9e986f30c3207e20c6c07315aa1e2c0b3418b80e637a441e895701ce32241138209252a132c4948d17236e54f20b7c54b1665059610180a7099201cc16780051bd2352c0b286c12d6209bc26684d1084a205c96a91ed1bfa07dc56a8e0d04ae24d408d883702de05a466c84ad1bba37d4049913505f23f920b2c20300e6029c2548d4b000a37a4264883d059e255c07381652dd6095c0f6925904da13442f886f32e4e37f40c581b71c1a20dc2568ddd13a627344e789bb1266164435f824c831701cc30694c90fca10941e793f7034a40620b2c0730992062c56a40fd93a2003a053c005040620f403982cf014e059407e8197031a09c49e993e51bd207e66448dfd044e1bfc0398e0d1126003c42e81e90c4e37740fc8df4831b080c0538165032e001441e84a9150206340fe8209844e092c49491b71a72003a0fec073191107e63459580832f0b3c00296eb04ae006c0cb81690c3a04bc26384e082cb2b54167820302ca01cc0fc82091bfa21240fe420980e64b2c3798dfc83f3080c0fc84a900e6361c64441f9814e080c00281650d825ac413791ed15aa07de0398dfd0d1e189c37f8073001e12b46ee8df510ba078c967806482cb2b54002820300e60b3c0fc81f702ca37f40fec6a5000a1bcc23c4165800a0b3c10181f903ee12a40d98165031a01cc1608ddc83f301cc4158849023e37f20fbc0a704060b3c03988870f7a58ca0c6c0e712ad05961018073000a37a208fc667139e24cc0d9807309523ef41228229098e047c07540a7859e1a943818865111a222420f842b02ca038c0f892a7111e113c183806b2e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x369c6d084fd1b45088e1118b32823f21b408f4327995e0ce4039832686b32a9c0398a5a869b29f40398a5086870a249e34341995601cc5ec433997c212ac5ef43278962332a190d00921d616248734045808a317a15fc2bf0ac507863d7892b03c2581c032431b844e4cbc9f14235846a10241f99068862f295445f810b179d0c4e3b08b74860707ac86e42f9a8124fec1b642cdaa3e12644b340cd8e861ecc43196dc80271bcc34d8051019a004c16642f38f665922178cae11119033637980510e0611d40668a6e8137026c5ae40898112271a176c6f1036e20dc74342eb844e0b4a0cfc21d033e086a173c8871f8a1a8486142d991d22ca216bc84911ba221c431930885ab218c354964685a74a8c20892868057042401542cdabae29ba066c0cd12c90b261fb908e858f206c103416782ce1354134416782ce0af60398daa82cf1c2c24182bd0e16021400084b502cd0b162fe8df48587218c29242c18c521f1215fc17f0ab90af603982130002286425e84b11b5d03f603980fc84f301cc13c412b80e636b425a812a856f01cc70084b51b4d0ad6039945e856301cc6d084b51bc10aae0398ded096a368a14bc4b51c190a0e0398d6d096a361213ccb8b096a2e9a134c0732c7507de37881f6807f0c0401f4267874a0c4a132c2d312a109563d98af483431b3c0d041a58cea0692127c0852a3906be03981ae80fb17cc03e40b188e202c205ccb77017109361d38ae6846b101c50a40f9810a03e2117c303178108b617f8ad28457217c329421d810a10da10dc0850861085e042842e84270214264420d810a21a20fcc5f714e90776028854483975a544b741c38386073a0dac67514d903a625a80e8814302148d24005800a02820d6c62f1051011e023820c834318bc0d041a58cd622320c6c67b1169062e431928c82df02149d641618b1a236a0aec6f30a61049eb859370819301cc0644123825e095409340e58f7a039208fc1f12a4d021604280f4822b01cc5ea410d85b62e8a07ac0510d3102fe42393a2810b021405ac073014f014456b408580a23814b8c8085017e07c443680a701ea02d426c928f0856107ca0e89a681eb21b402881230d5a0f9205fc0511c0a131c0288ac715565c6443080851e92029c26f80bf0f1e5c644308441010902feb8c8861010a1ab4053870700a24a3c2e7934f0c66211c36b8feb246e4a340ed8ad716f62a1c1148ddd164e4efc2f8811d2c0902d6a808084814f136c053805109aa2dea053c0511c0a021408a870f10c21374383810d1c1a07b432b80bf00a23d240ae8ad7079e1a240f684a9016a058409185f1079e3d24a6584830cae01444d38fe3286e153459c86c50c5e18b436880f507de254c0538d8108360edc0e240b5845212a47a488950dc207b40289623274a505c4f389e901be261c4958a2d09224aac08f831d03521fa41b389a71fc60a8c5e28263094202d40038be51e8d05861148f490dc21bec3138657274a505c4f389e901be07dc4958a2d2556047c0d487e90b06269c2ac943716b5057692193530e7e1d1c3e1410d810a04540f688610cae02fc49a8e0d05321b84430808509523d243de9623274a27a4516811f021a0c3c4d3812388564a3a086c7e9112a01442548ad7274a279c4c38229021a505a08fc895152622da05fc05101772a1c6fd408580a202ec05f80851c0e2e8408f8c87187601442548d872e0637ea05dc0bb017d047e26d80bf974602fc0288d8108be29aa08ac08500a21cca05fc0511c0a045405dc4cf00a25c64b818b7b150e136c5d1805109522b5c05f8929236e02ec6444115823e021402884a91c0e2e8446f8dfb022a221c4158123190e4ca461d412380a2047c0428e07022a221c41588df1bf613540288da9174212a4a7c8c3a822b047c02880851c0e237c6fd8ba1095204546438d871875045608f8051010a381c26a8da90f7a376c70488df1bf635fc5d081151875047e08f8051098e2dea08fd7191746237c028811f10562b5c25482291f7a2a1a08fc69311be014425481dd1b022a1c56b81e30dc206cc05f822923b224b449589cb13d201949d285371bb9045611481b303c601442548115091a047c03d80831bce37cc58e81230c160f341c2411f845222540d986270d2e078c9558929130e495c21f848e817f08a49c540a79a224cec1c14087810614b2042c87100b501b60f1885b1a7d016e0e68051810a029c028801900e6001425484c9099e01b426a811f269e134c24b84950ff2016cb5793d302ca43bc37985f11912089c0438dfd00e6352c6ee8b151be9024e0398d4f1c0206dc0c640879afa378c6ea8b4f1a21016e00c934f0d4a2ca441e8093010e057402d8073173e363c6a3405b844e01cc04b80bf0492016c5c1415d80e6353c5d396751c01047e26a84cf00e6047cb5793d302ca1bcc6ff8b5f1912382c6f48ddd001e05746fa411f899e01cc05c41119a8e363c700408780e62d6463a845518e101b604280510992029c00284a903f22a040fe8227099e2d04483800e80b74e5c494405180b60214053806d00a209c4b5781650d9206d40c8934f2a2e16bc8de842b26a1014603686a700b6021403980a7000a1c0c254805104a2089c0da886111be545c2d78843150205840438b3302de2a7c54e9295270a24a4319934f16d246dc36b954d2519) (q (ReplayFast.packedGroup 6 0x45c3de8607001e21740f18121124a272c47b811926320192090c0e70241045e2b585f7187a039c0d986eb180e045c090c92d137209147d88594822f1a3c4e5845f070e190a05fd1710d4a0144381860d2b3a23cc39691790a461b14097825f2d6617644aa82c328721ef42d983cf06d101560d986a50dd614bc02a8df5283237a425680e7161a180419586bf1372164202ac08303661a3c31385fb0a3e01540078865111220ac33389cd1362463494940558dfe21740f18fd5248d004e61e80b706b21c0c1e586f3059e0534009805523a212d425e8dab06f208cc0da88dc80ab1bcc92c810d258e184c6ee8c3d06b2053437885f10d361c0c02a9505242e13ec0d4832b111224b442f8863255626841d18daa80ab1bcc92c810d258e184c6ee86091bea0d640a68c3d0e0621244208379036201549558a231b5608941d1812708d6301a02acc3d125226f408b80fd09ae345a009c3cb0de6496408692c70be230f409e80511bd2039c02a8ddd0106004c05f88490e621cf47cb40bfaa0a48cc27d81a906560c8a009c14d0de61a6c61e84b5097a36ac1bc8a371092004c44c84d1017e0f3a02ac3cb0de64964086805510920de42358c070c0e431202ad2c72a0a48cc02a88bc804f2ffc0138b41016e03440908c8913820f2a090c0d119120b3cb588ddd0d161b046fa851f04de4f846f4856b187a1bac37f86270d4a1c640a686cb112612fc45d842509a2135c0908dab001e043411481e313b50346465814c804f02dc3808b4102720f2c16786a5172a053444988cb004e30f46f4822701a204340f0c1e1126e4f8a068c6a5172a37a4313870127a605940718df51bba003c2b5851f0d1621740684139859e1bccb57810d03be4b1c30891ed030605e412884450c52014438186a5172a053444988cb187a37a46ee8df5107a080c34b865f0272345c5378a33146e4774a04837929ee0a742219673240a590c6d543cb98ae01cc6fe43c98f2a1f021bbc7e104190d0e1bb8342878b0ddcb63414186ee0502033c37700cd04761bb811c87870ddc55143b786ee2da21d3c377156d06d61bb81b487470ddc53c403b86ee00ea1d0c377114906361bb818c83870ddc0e1439f86ee3faa1ccc37709890e461bb974683e70ddc0f9438f86ee143a1c6c37726c50e261bb961a81ef0ddc07b437586ee471a1b0c377269108de1bb823686bb0ddc3da435786ee4e121a6c3771fd10d2e1bb894c85d30ddc92a42e786ee48da165c3770acd0a4e1bb918e841b0ddc3a9402d86ee00b20e7c6ad26860864110928f03d60f0a0a7ca1108a611942358b82826358dc70240258262016c34f8377004a1dcc0988085002e21040a787d512f61d4a0a7c0510d32595c1094025804a0d742f182128263084c07a84d50426124c028835706ba009407a814f052626741068773010a59143a1885110be1cec16482770032084c24b84cf09a6073c542821f2cda07bc09842c985961034164429381ea00941ae8213010a0144149827505820b2c2e584cf035d0b2e82f83f520ad0b062498212852703d4124c4d50425053e07a802506ba0d5c109808500a2133c26985e32c8a21443a18883215e0b2c1738a6a804b0214028814f03a616ac02880250d32014443081cc804b00940e7c051111a07320a7c05b0d3e0094030c05100c22232052c46d13f2336a02ec14f2889009607a837700ba1e3c04280170ed61f543a982130ace50e401284d3152e125c24982c110a24892012c37700ba1e3c04280170ed61f543a98867014a0092098d4710b3e1e3c3b58a97277a49ac3e185a9239102961bb805d0f1e021400b876b0faa1d4c43382130ace51c4a1c80c106ba0d5c1b080511046210444184d5099e134c0e9897f152e125c935859f0b5202949eb8a8504225554ac3893d02622c24039950a8263400481681430835029650e91c90f850176109808500ba2084b3680f480bb017410980510d32124c912405d86ee084c042801700a2017455b87912cda1a6202ec76b0fee1f24042813122be084c241835d06960d5c1b08051092e03d438384d3039e22e412487d90df2192c1a6805d07ea103c1749113227a44fc14980c306ea02921a6c38921c20d34865438987f2433c878834d86ea342a124c24912fa3c4a124c3f5081e3d720e7c085041a1ff4b2241318426014408fc4cf0d3103ce356888a80bb0fd4207901c80533d0c9578ece804b1ffc94781d2802f005c3858ac6802f00941a6801700e6119c5234025802e01cc1c6834d023e11445294017871a0a141458aa114fa0144079801700ba2b0c52b8a65044e290453e8751050a009439f828b003e2ac442784bd0de2598c8b18fa1126e2a5449584d3049229cc09881a9020e20e200bc05114fa0a1401480170516073c9ed805d04e503ce55080f3154229f41c78271071103ce532805d94fa00a400b838904da073c52b8051050a005c145801f04de09b45208a4b036203cc8b88a990166020c02e8fa307f63e92079c285002e009414580f301fe039c7fd8ffd07f63ffa1c6c38d154d0e3e52b8a7d1496363c558438d871e01cc1c64389a3da01441428029002e0a2c0eb838907f90e3e559807314c508d611a8a16871b232c52f43898ea21cfc42a43858e6e501a1c0c3772a350de66a5807318150dde555807314b90d9e2d691fa8673) (ReplayFast.packedGroup 6 0xb843d44017802e070a06cc3a501b1092e18682ba81d31bc407442458f2e2c6a11bc4fd18a1086636489f684071bcc02882f90b2d07ee6eb8083173907d6687808316e5073e6eb8073188906f603981cf096a06f40c241cf9a1a042c6d241b18b8206120cdc90b17e1046608c8083056230ca095c4eb0162046423b812b187d02c62759460803b20b4064801d01622e920c7cc4900e637820c6d30f0ba902fe03c802c816b3c9479488b31e35008e36986d1016a0acc7b140218042063c01180be82870d341f140bf82863e72010c0bf0041018603087128017475c39383d507ae002c397832882ab1f4406395a280e3032c038802c827308dc2534023804625c40c7411f9cca399c36e40b59f0a3e0c36e402392e2008a054c78f06ed0296039846908ce2d5204dc5d70af501861f882650149011e430801280370214054801b00c2011c94c90dd252e5cc2030c0b50242014461e806119362e846c78e0880c32e8c61e812103621b942548fcd1911011e00d80a9010a011c3bd829b00c21ab404d8a8d023e2a44009411f84261ab40428017046e3d24178864d0319018641580f510c23fbc03040a7824204340d880a680c312a405a810d079607d461e4047803602a4023811f0d3e0182023c6ad00c2006e05480250242021402887b30f7a011c3c283c7079a0d5419f8305061e091409c801b2582073c845893d0c461a64685800f09164d3c12a854906fa10ec81741398f7a011c1e6824500a21ecc3c280a906aa009409082c1023e0b2449e864d0c9e469a023c2c1008d006e4408883010a055494b801b03e24db4183813882ab220c7f189590605011e054808502aa011c10c93512d0e092a023c0a91106055404d82030f661ee4042801700a2011c14d819b10821934109869906c20b2c11b81a2808f02a444181550136080c3de87b311021ee4042801702420144109869905961c1c26984cf269e28749a68047048a146c2ed893c83370a6cb4381d7033645aa0aac2030f66220c3dc8025010a005c028815503a62104326821306c20b2c1a181fb2ce61a640d1c70723164d3a0aac05104061ef43d987b901520094042801702420b241a2835b0602068c420821305961a6438384d3269e0d5c24b8155259a0e8c32488750c361b6a12ac43b214904be0978698834704848ed80b50b96419482e8ff920c641640d1905a84071ee40429670823f048404281d3059102a602880a9023e084a054c0510d320ae4042805104ea09541098277079a09a41e980a90d5a009400b8707003221849a78497111a5ba440a8361001a210450e935b06b60b0c305820285870cdc2dd8b8e85730214028827504aa084c2418277079a09a41e980a90d5a009400b81210e721d243e488a3066a59c442a80f50e0e0edc4308497100a2234b748a1d06960e8c0aa81ad007e0d6c32686490c364d9401680bd1a1621d416183290572475c89b907b226646bc80b42c3a242404c2c6911e85730094090832906e2475c8849075201e46bc88342698426134c07a425f842209ea0a3cb33162e13f458c41438292050c7ca40bf828e02fa010cff702a20082125c12100a209dc164424580a202d4a85423380e24ff2101c8610e0e021402882130df2006424b92df2cd903b601e883f0c7a26a448680ed00e602ea0f9c7052ba107962d4922e83c72ffc3018b1e83930b1458f41b597fe55446f4415580a202d40984025804a048209cc493089d04ce0288bfe825f134c685407da6ae01f44df88ad1289049e2678212824302141bc411984f22d2a08bcc0300e634f2068c4c300e6130205fc9711fee04fc80b40b783e62dac01640658002015602a8c5d187612bc616405580e636a425a8e08804f1d8490f401b858e47ba009c013187a09a400a4013816e004c4688026802702dc468801317fd00565ff8027002702dc09e801304a2034461e814d059e1a9400a8de9003601541e5847f26be37d40738893275628f445788b10ff253f43968ddc80ab4b1c8f69505246609cc0e488bc8037034461e8de926be37d4113825106b21c0c415801b00aa1bcc96385cf108a2104ace8379097a4eac94a800f125207c443291b710de0f04a9e84ff041a176c2ee8d17078e0ae4564405584a2034461e82271bd220ac00d935f1bea1a941ac83cb00aa24a449691b7139634e44e9800f1bba07c44328a772b3901564158de926be37d407386a5044e094409e870324da4a540db88b106f2015442387150d8a53f46ee93af0e5a45e429182d511021a141a681f11471005616786a5029a004c05b80d1187a089c128813d00a21bd48b8941923f61c646ee8df50be209cc28f81092c5604cc4d58929138e28ac68b8065105600541e586270d164afc5d581a9001e4c34953401590561bc444982270b9e16641bc84bd049622dc06f87e9017e0c741968dab002a1ac205fc36906d60f1caae4065827a0944352871904e61bc41138207001e122434583cb0caa48cc1bc81a92491015607385f114364b84ade8df4803704f408682730ca247b41e54013816e034464482cf187a004c375805100aa2e8c92c96eb04ae09b437a85f1020205346f480e7003601ec83f81552006244c458892b136e165444786bf03c901563528c3d00261bac3188627016e1bfc09e868f036601546ee91711bd202fc6fa85f70ad6))) (q (ReplayFast.packedGroup 6 0x6fe3148c3906a608ec27584830c5230e41f88e991e9e3b3c7a18a8b0072267c4d28727123a289c0df8f3d07ba116c60e429b801201841a9823b010a1b54369862900e6098c14782990692335c15b84a707ba0a5474c82411d9d0a5600382f705ba3a8ca5a8e948477021411d428f8052001c008406180120214001862900c201cc131814f02d238046f680110c5201cc70080070052039c03f8181164505a631480f9116609f4713414f9d4a3d9c1208eda80c3002400180850c5201847138c5901f23d9c4578f8c81f302b42c680ed9ef622cc7af40ad9d3a22cc75440618012021413e828d0a5e01144598c60808b021413e8f7b1d5200f432387610b1a001ca2a8029004b0cf402140119d2218f474f4009850a011400880490ce619acb43855d00c20d1405c8043004a1e3402883bd0daa1b4431780ad013a00b406e800900a2009407640b98daa1b44317809902d2037401640ad84f603b2030c0112d0e18b431486750cd621cc02283bd00225a1c02480030c5219d433580612ada02bc056888b014a2d7c13e80b91816351404b831f1d21018602280f9077a0a3c335801100920a14314862f0cea0da403080af01560274154802d06660cbc0a783b904c62a246ff42639dbe3aa41208f6e80c303e40228369077a0a3c339866b00225a1c2ae8049050a18bc33a826302fe22140308527005a0cbc341870884c70ef4008968704c601147498ef51dda3bac1438ef911663a02008c3bd0022011414a8051004a0d1402180ed0cd619cc2b187712ce10a5633586730ac61dc4b3883bd002254b415980b781720de2008c66b0ce6158c3b89671077a19dc8c48011056602dc60580b98816102476f40b7808a03e41de8011051e19ac339855f0cee462414d852f0c5219d403980b9016e22246ff40b9877a19dc8c482b30cd619cc2b18349053a0a5418087bd2a4a02e2159c62904fa437c5da429d8daa1b4c316862f094e13341f5429b84ea18641394295864e0de403984b108d62e2a147c6291d9e3cfc74c80291e9e105c1208c08829f18bc31683ed051d02de76f8e8f1ef63aa47c68f6f048216d2008c66b0ce6158c3b8855f077a01140288345016e0aa4008812100a219ac33985630cea19dc8c482750e4a053c22784d7293502de14286d50da218bc339867705360c048c4827504f602dc0b680dc81f318a431796030ce619ac07c85630ee20c2cb668294851f0de414782c2852b18b431486750cd621544448060849714bc0bace931dea3bb47758ec70186090418940f9808a14bc339866b00925a1c1a98309069e157419e82a90302010c3aa80f902ea3a4c77a8eed1dd63b1c061824116e905d613d82730e160f3c26e801481f3012402286d5067a0a14368862f013a00b428980dc81db3a4c77a8eed0b1a03b2022c76706a2013c339866b01f2158cb5187710f7a0d6c314862d10a65b34022814d06f24ddc1e540f986be14bc142968724720d1c021835b02ea0a7405782ff2ce218a433a866b0496222c07c8dff014b02941bc40f99ef63e343b080f882eb19cc33596870aba05d4001804f01fe02f41ad834700860a1491c835f0a5e564415487370eaa092c15994a106de0a547c692211edd0ace1af835b2b22013c154875501f20a5631486750cd6223441a424b8c523b3c79f8f4b01c200a412542638d8a1b543148f631db23e247ba8023082e14ca07ccf8d01f23b12125cf4f082e357a07cc7cd0daa1b1486a896311de1fac05a802305c22c3a01bc88b0399000e07c83bd0da21b1400185bf0c5218b407c9645006e0d2402182b30c2615f4076c6291d263bb477c8ec7018603b207cc0370da21b1400185bf06a60a1431683a706920acc30986150a5e19cc33b866b01f2092c0e68fe30f620ae42b1424b8c5218bc33a86770cd607442168221049603ce07981cc84bf0bdc05840378da21b1400185bf050a18b41d382b30c261854339866b006e097c2b187b1039900de15986150c2609ec0ff82770da21b1400185bf06a618b41a480250afa18a431780372c8a098c15d8b09181613441f682c3052a31042598c2685873b4c7b784051ea10aee03981671c1235249bb8dfa84c73b3c7a18f4f1e7e3a6420b8241136500de13b827b050a1b54368862f01f2249c016826301b9000e2be852f050a18bc33b83c5057602748c4834700860d6c1a8835f0daa1b4c314862f0ce619d433b866b0d66108414c84a70582000c7a28f5f006e39fa001c76100050b067a58e8b1ece00de17a80b080071f341608a051412475c8e08505000600dc1948e7b090a39da160c7cd0fd90aee1a3804306b60d7c15986130c2a15f429786290c5e09ecaf982b91dea3bb47758ec71cda1d840198505244e28344588026857309ec776857d050a18a43178049049607447798ec70eb60104282899f23ae0ae41af834706a248e477a80431dce435475642b99dda15f436886c50b7e3a4c01283491dd6010c1208b9285671b4436285b706be16e2145c30b11190a265f7845f17b10a1e7768ec70c7a3be211bc2e51e4902fe33b86730c5e02fa117c22f2a9201241b541e1844e07820e7c073046e073a0a1c751028501a63798068834722740d1413d827a0c5a015c5fb005509a605595ec83770fdc0dd426582be49c2038c28700e102a614480a884ab0a2c411820c8387) (q (ReplayFast.packedGroup 6 0x35f2024c6750cee113c02488b3013201c474d80631d2902667a98f1f00c712140ea40499ef601c475440458012004421686d3010a0d4c36a8421067a129c02183510532000c297806300920112031c6730cd615742b181810012004436a833d06a20a6402982850da218bc035802d01ba0e4c1e740498cea19ac445804900c201c47548e9b1d4602b4242887b1ba1018633a8677089e19ac4458f7b1ea63c7c7ba88b3087621ec6ce40498cea19ac4458f5f1ede3d8c74e8f1b0b1a21ec1728ce8808b002400884211eb23c9421d86750cee113c21686730cd6158c44582431f060c2411b8cc68023002433b804923120114042800300223d7c79f90df06a20d4c74e8f67006716345d7401180120a640088677009246240228423010a0fc436a86d300660d1c1a88043094e3b3c79e8e7520da12145c58b6500e6116404c81ba806719dc0249189008a000c019833d06923b3c7a18f4b1d3241b42c68241169900ce36286d50012021414c80110cee01248c4804508460fc429786d30da2010c253806106a6051474d8e91023e1214019820504f2040a030cecf1e7a3a64836848504822d22024c04500120044211808507e21b54369804906a63b3c7a18f3f1e7a010414c834906be010c2538e9900bf12141208102809301140048011084602141f880030a5e0a64030804900860cf41a38ecf1e863cf47a58e99048200e42c6864717c630d44d28471123a06e2024c52f00120214008804505320184024842310560fc400182850daa1b4c3128281063a129c05e835124723b3c7308f431e7a3d2c75a8195008213cc2428761018e34cc4ae8979238223844f783db0a0e1414031805f087e207c31c86350afe276c11e8102817b1b4c36a8085063a129c1f8852f06d2051474d8e5b1d223a7c75284850082040c039823d1b4605d42c2857f017a05f407540bd8c5201cc6d3807b0c4a18bc3288b8b28360274489802d046202f449841458daa0214369831d094e0fc406181451daa3ddc7a9824100721f342428329184e2f7c4ae84711075051636a80850da60c7425383f1007a01c40a78edb1eb204a62428103984e2f7c238845903720266005891880e300f43b0858d28aa191a030cf5f1e7e3d9c1a8833d1d3a010c32380c3133e475c0ba929d02fa0eb2022c0090022108c04283f10a5e0a1436a86d30c5e01140308043094e01c491c835f05320264081855902523b4c7af8ebb1ece3d84020876121aa16149c4895c825300240218423000604a42428f531eb23adc7aa8585029213ac58c41298012021436986d5084610f2081c35f050a48e40a281031db204a47684103850a48e408181611ea63d5c7ac8f190eb61f340e14161890a05840828ebe82c312149e4895d12f227bc082843b1e45040e1429239009218bc339806b045a00b40ff81611eea3d5c75f84f3008213ac24281031625058605e81291ea63d6475b875b06e64882094c485020b13ac17b8cca8207065405e8281279225744bc891b11c227bc0dc8103020a10e40398c7b1b4a530409441459da63d7c7b18f511d763d9c020875705ee0dcc86a87cd038625748eb8f1b123625a411683bf03fe01cc0dc40718da61b5400480110846021403084a700860114024800707661b44314862f0cea19dc74d823b1d22121427582991b4e309c66581b3052a0bdc5c58141089e3a8c04e80dd0752526a030c0450012001c008877b068e3a4403083491d49018674f8041001214bc31686730cd61d8414c80610aba3a8405485851d4e141447894a480c3156475182f7180d0116004800707661b5436986d10cee1b148c48045068e08ec748811f05ea13ac102829916cd01160048045010a39ec17a90df0cee462414c84f116cd011636986d5001200442118085094e010c33b9189000e1b443628299008a3a6c748811f090a0bd41028b64808b002400886d30daa108c04284a706be0a641d982c109da3ec2008c061008a3d3c00480851ede0a6476f867700223a3c8c482f5040a13ac5b3401180c201147bd8011068e010c7a78009010a3dbc1af8f8d0ec23b7c020852f050a48e4762837321aa25748eb91c112d214142c28f810ab23e2417b920280c30d44008404580220d1c02180090a5e01147a18ecf1516489c5068765010a3cfc1af8f4b116645a2022c011068e010c0278009010a0a140228f5f06be0a647bb875f116645a450291d721aa3af4317923900e239fc0df8f1e808b0044004808500c209f4022814502f23baa0a2c2850c5e19cc33580990abd01163148b33001218a414c804480c31d9400883470086013c004828506be0a64030828d0c7a22cc3e68161028a48e475590d512c623bc3f541458c5e39ac59d81451d5601c476581bf85be33e20b0c62f0ce619ac04c855f02f20a1a030c01100120a14314862f06be0a640308099008a2cca07bc7a129ad026604c80f680c318a4339866b0abe0114599817918ae01cc77a88b31c01011667883bb1bf9004600880298c520f2a008c0090a5e0114008852f00060024335867300c2157c0df8029008a021413e8353051a0cf40b4804304961f340c181611daa39fc1208af1027e035c75e4045837e00a41a98045051906fe1d9828e80c30024297806106a60a6c0df8029051f0a3c0038ea8837f0d4c11d8629187206fc61584af18b1) (ReplayFast.packedGroup 6 0x1940e8827b1dde3b1c7368ee702a2081417a8ad880cb01ac001862900b250dc0048037068e010c9a382850c5e0f1407d800b242202140a680570efa1b5436986770cd65b34110957d084209dc25382c101c2023404e879529ae0eac1dc816700c9027631786730cee01e405a812306e20b7c1a0406b800618a48b8934680b3000c00480370c524d1c142862f078a03ec2d3800b0afa18dc91c806b013a01648b8827a80b31b5436986d10d8a3bbc7718ead1dce3bd416e8ab4806f000c0048629268e1b4433a86c50cd6366c14f85bd0aa2184c02c957d006d016633b91890171002e00180570c524d1c3be82850daa1b4431786c506a60d4402c833d1b360a7c2a883cf00160e541c994d70ae652f2005c6d500160e6c2b980be801719cc33a80f68013000c31493470efa18b433986750cd6002c18583090aca184c14c80088017002c00180570c524d1c3be82850c5a19d414c88552462027c13f80a2813f1b4431786c50aa2027c1e285bc8017002c0018629268e1df4142862d0cd60a643f983a706ba033418c80af01470294051400b8c52000c9a386730cd60c0417f85650c26015c33a800b2d9a5a5421680f2801718a400193470ce619ac18082ff0aca184c00580b984f602e2004c855001102e6314800300ae18bc0e88e6d1d8e0814086408babd2383203acf3d1d9e3a647a687d12309016631493470da21b141a983510b79011638b81cc8023222c8b881cc801719cc33586152b29002691881cc80071b54369800300120fc40428011085a108414c804500b201d47a18f3f1e7a038403f858d1d320d1c02184a7090a36bc66880d108b2002c4c7407f9bda01cc627407580120214008842d00b21fa415282850daa18b4362807500fe0bdc17a82dd004602d43ca820d011a150c045833129ad023611f8e8e81171e541d5854280ff002414c8cd900ea000c0048085002210b414c805900fe03e4673407f89d63bac1a3808b04ca010c3348eba80eb000c00483f1010a004421684210532016403f8347008601d466e807317d501d617b82f5011637b404680751ea63d5c73b85850ab23d52046cf5f011a39ec2c285591ec1022e2758e7b1d0a3baa03fc52f00fe01cc2758f5f1d3a163420c80ee80ff1fa46f68cdd05ee0bd40458e9f1eea39fc2ac807e811716142c68ea11d46156473240758daa1b4c18e8485094e36bc66880d1076a44ec4c74059808a022c02183491e96002400880851ece13ac2168f8d0cea19dc2108059089e0a6431480751f1602e4a6f82f707923e0a05cc0450116010c1a48f4b001200440428f6709d6108402c86750cee113c1ce8299085a19ac44587b12d8a150c7608e8b06f60bd4655408b80120044210805908720114216808507e2022c7a78f3f1e7a1214005898f115e0342045c6d30daa00240088421010a0c7425386750cee01642278299085a014c1f8852f050a19cc335808b1ece0d7c05e85630aba02e443e822c817b0c7433a8677089e1b54368862f01821e5453880dd0282031a046cf6f0c5219d4335888b017a3d8a045c6750872014c14286290cd613ac0458f5d1eb20d7c046888b1eae02f617b94de811b0c7433a8677089e1b54368862f01821e547ad8a710fa203740a080c8811713ac314862f090a04146d78da7001626040e881ff08fa20c44638f891f1a36c4060863280b3011400482a505320044210842d010a0a1436a86d30c52022c02184a700b20d7c7b38f8d1e963d642758485020a209c6d78d6d1f061ec421d94d71b2602d2045c04500120a9414c80110842014c04283491ece3d2c7ac84eb0116162c792408b8c5a18bc339866b28ee532ca4f856280b30a140018009002210b42108299008a02f4042831d2da20a9429786730cd6022c02c85632ad252ca02cc6d30daa0c7425382850c5a03043ca89f1299652eca5a820d06de01643e480c709d60324242808c819339dc75b82f51499031e7af8e9d1cf63dac75d803d01860bd448494c703250236192895d11fa0a8474e8e7b0b620bd4046408b850a000c0048011085a108414c8045017a0c74b68808507e214bc7a78f431e7e3cf474c881d007a121406380c113e252eca5a8f4d1d6a016473a813f02aa25744bc88fd07ae023422f808a818f002404280451e7e00442108f3d090a10b47a782990da61b5418e84a70c5219d4335888b0192209a05ec6d30daa021418e84a70cea19ac05e888b0192031c0a48f3e818f06ac31480b129be3dba05ec31d2da203040388559010a017436986d5063a129c0a480bd018e3a520a4c6d30daa021418e84a7028b3cf40e284850506304a063c6d30daa021418e84a709d602f478c8f1f1e4212142c38da2817b0b74058405d9e7e3a7478d8f6b1ec20b7402e4071810a01c479f8e9d1e3639ec7b580c305be1292038c0bd00e23a6a05ec6d30daa021418e84a7090a02f403984eb038a304a05ecccb1ada071421d82f51ce101c679e8e771e323d6c0a584eb0a29011600482a505320044210842d00a60214001852f050a1b5436986750cee0d4419e83530086129c0228071089e01247b38f591d4a3c94242843b1ae232f403f82e30ab23a2a038c6290c5e19cc335879529ae0e545d683cf2996157c0c1936d03a1012633a8677089e01247af8f511d3a3c6c3b080c30b1a10ec527806380e6)))) (q (q (ReplayFast.packedGroup 6 0x9608686a5172a00d4a8b882b00a2009496a87150d921b7c9a78c3d0ff201245ea8385152e1fe459481df07962ee462980450d1e58f428e89370f5e18fc27d8721057e05c405483688093314c623851f0089009601a86a5172a218402885f10c325a9c02491990d9230f45ea81df00a60094626955f039d014e85684ef2169012630c86a5172a2ca401a951710560d6443080510e2205e41b683690ef6036c0248843111a1e8c05483b70f661efc2388c068093545cb25801905f64d3a01ac6a5172a2ca4a8b835910c21a94028870700924b1c96a871502fa05ac0bb826f0d8a1b1c36486cb269e155c02992ef152e0e1442a888d01ca00d405480dd06d657e415183c317e9014e43080490d4a1c54364934f0b5e22341e691bc80932184352805102f6060c30c861123321b249a78557152e0e14446897b01521e141b5404580e62f545fd8c4d18a6077cb1e810f0ad60632021c073188d01063f087d506c900f627785b0807301449a791bd235a2f1439c8365074a50ca01bc26104e500ce38384dd04c250cc9e78771076d00c6591838315d612d410a4029963e30f46d58e0d096a0492013c3671651002e0058c40804b01cc4e488a717e6043c0e7402381d612d4591401d896612f46134011855630d2005cc37186a30e403e8c32801300a41a986290c5e00240058011001218a400191db0da21b1400e8025084609f41a885bf067a010c0138023116600c474f91d31da900c60c78b3509fa0aaa011cea904c6008c7bd4027853218a400191db084609f41f8848307ba009c75482631ef6163401940278f9a18a400191db11661d7c068818f131e26648eb88ef1a661fbc06184fd1d3d0096314800323b6007401295f90011009605b827c803b0024042872480230024314800323b60044afc828c802318a4317800b80a610840eb4009869e00241a880251ece3d64314800323b63ddc36886c50b7e1b54369831d090a129c276833880131b4436286290006476c1a885bf0daa1b4c00882fd067a010c1a784a7001255f400580c3003a1f347af8f5301da12141f9832923be034200ec2fd2afa1b4c36a833d094e010c01e858d004e01fc4568f6e801718a400191db0081002619e804305fa0d3c36986d5094e1b4436286290006476c2df80090062002c00e8e9e80630cf417e8003045e56d40be9528801718a400191db2d9a002c0188f5f21be576a018c0231daa3d4c01c812880471f343b0803d0b1a2b4461a8c29121a12bcba4400b8c52000c8ed80730016090476a8ed1090a0ce2005d6cd1ebe437c4fa4009869e002c00440118c5218bc0088053004602140eb4023806e004436886c50c52000c8ed83510b7e1b54369833d0086129c018802300833a7c74e8e9b015a1214596403180a618a4317842d03ad008e36986d5067a129c02186750cee113c36886c50c52000c8ed85bf004600c404c8f5e806319d433b844f007a16340138bc31b19008e36986d5067a129c314800323b6010c36886c50b7e012406180f9016a023407688f500621b4c36286d5067a129c02180030a76009c0118f6b06162f1201bc0110da21b14314800323b60d442df834f061200dcabe86290006476c36a86d3067a010c25380490a0613f402080271d3602b42428dbc808319d433b844f0081009e06182ab15a2240c48691d711de34cc013848511663d7201bd57d00f606a433a8677089e18a400191db1d3e3d7c7a98f7b1e3e0184459843b0f4601fc6c485891d05004636886c50c52000c8ed83510b7e1b543698011069e0c2400486a1067a0fc402184a7006e3a7c7af8ed51ea600e402f40378cea19dc227801d0b1a00dc020cf511e3600cc21d8062806f19d433b844f006601cc1208d7d1d9610ec768401d8c523a747488e9b0082121419c80730205004636886c50c52000c8ed83510b7e1b5436996cd067a0d3c02184a700223a7c74e8e911d36047c2428205135900461a886d10d8a18a400191db0b7e0d3c00486d50da60cf425380432d9a19d433b844f0022007476a82051cfd00762c6801d053206bc062401d803a00ce5f18c3508b2306200ec0731afa117c66940118d8a5b3436886290006476c2df800b06f20a640198f5f1ea639fc78f848505c62d92005c77b07e259c2004c6c50daa18a400191db0da61b442df833d0086129c004800b01f205a47b782631eba1214614400b8c523d9c0a78f59051a121461540098c52000c8ed800b00e637b47008daf0aee0022005c6290006476c62c8b351862002613e84851ea5001e1118dfc8007000c02b8629268e19d43358009006e169400e8555000e55f444586290c5e074436282110089001e001801d0aaa18a49a38285001218b401b83a700ae0d24475800b24221df433a866b00b21e6c008823b0086021436a86d3094e01d4003825f1d45016600180092422002c314803711d608ec04286d5003a0d2402186d30cea19dc02c84a7089e051414a80b080b319d43148003268e002400e8555242219ac008c423002100760048003006e0d240218629268e0a1431683a70b4a23ac0059211010a19cc33b866b0aca03043ca87b100ba01648c481e702de00741ee812b1e2e3a647a682e32911016633a86770842113c03840378012002c00180570c524d1c36a86d30da218bc36280370b4e03ec02c943700d6) (q (ReplayFast.packedGroup 6 0x22345cd803f06d2129c02793ff01fe0a6400e888f09b65b04010807300521c44008802e80430da49ff8b09004206c40cd803d004e12bc16d82150511009e5ef8081169100860138b892075007626f818704e65b040178011161204f48164011856a06f413c80811f3500361b68365019e56148ad821680170e0c43087072bf222345cd803f06d2129c9ff80eb042a00c4257807315e1001e00186c9269e1bcc3628025002e545c43086a500a21c1c122800d003a001cac8800b0e45001e3528861001a007400186f3004a1b249a782450d8a005c0288707000e0da4005c3a52326002c0088b40803b5a1c446401180421c4425d400b874a179406a8778800f1a94430888d00061bd400b800d009e03fc06595170de657e436480510d960d1c2539347269e1fe441587a32d0e0c043de8007101e136430e8e170022002c605845113b100460398011024a051c8a0401180e6004450c801d0125001e00186f30dea005c006804f01fe25fca8b95f90d9201443658347094e037c36f80072dda136c020899306f1010658480fd021900c601880ea800f137c0c3827300822c240038073012e043418d8c888083428c4c98116801b009400186c9269e1bcc35282450dea005ca8b805106da0d9402080cf2ab64fac12983a52866464c26795ab05a200343b68311237900365018315180d000e01286a500a21c54001800d06da0d9406780450092026c1334049808a0094028800d06ca0db400186a50e2a16741334045804a0144006836506da033c00191990d4a005ca8b835910c259b49a7889d067613740164033a69e1b5c00b835910c21a942d7888d073e0edc3c98412805b2274430966d0e0e00641a68045031500363528861001a2232013d0471162410a006d5170ef6000c8cc86a50e2a009400b835910c20144383800d004e1ecc18087bd076e0b9c019836901be013c8b080490c3a167436e822504ba06840378273005a08e49b284d3093e06a4029807306f22c2402b84b90339015e0c7818502762b74578405391ca014c8239043208222c41f98d4e80a7022c5848c890de2083c1234049a83203fa019cb9b0bae099a013c00d2a2e1dec1ac86a50e2a0094430805108ae257c3a183b703322e6c1269178801b545c3bd835900061a9438a9199004a005c02887071092210c216800d041a25d43c78793279e0b5436b91db004e1d642f7861d068e16fa013d51706b21dec42180510d4a005c01291990e2a000c216800d041a25d444f878f00661c1c9e7879506d2013c0138272807b3f444588fca804f07bc0f597070bea00b2006c741113a068c1db825d158202a41b4804f04e60e3c10f4003aa2e0d64028863303221db4006967100820a640018bc4804b00d401286a5004d00d635282d8804b014401a8363004a1a9401c87152332218400b83590e0e223401e861d0b36099c251934f00ce4f3c1308045803209cc48b81eb0416093a01ec3590d4a2184446870722e20e2406d80d9269d00d601286a50072466443092e7002e545c1ac8707111a1e8c01a889b113a0b9c1cf8361279e115cabe82d703b6098415184a104e64a9c603800f07962d0422c8c891bba034c6fa403586b200e43528861111a00948cc871525ce005ca8b8707269e25d43fc87d51582205412a834d09a60e4426e83af165245c40f2822513160de45a08051012a1a944c98035007a09cc00e821f191a37e40ed96f080731b242bc934e806b00d46f084b31b4100d625c84ab1b690096352951706b218cc4bd8432802f005c3528b95165200d4a8b80510e0e1bcc963884925965abc02286110032080c1b4934f05f21f840e540178d4a2e5459480352a2e2184028801709aa5ac413784dd0d824664364934f152e0e1442a88cf111a0a6401c40178d4a2e54594803500a2009400b836d06ca011436483a5269d0116352919902f21c5200bc02509b2134c45586a5172a545c415835910c21c1c3bd8017063a0e949a78633076e1b2444892cb2d5e22340c587a303b6012403981fd26fe0434113804480931efc4ec845b05b5005ea8b877b004a13643528b95165200d41ac886100a21c1c1b4801710862714446934f0c660edc3d982af0d920ec48cc816d0e29005e02780251156545c43086a50e0e592cac8874301e20124138816526a206b400b4049804a136402986190091014e01295172b221a945ca934709b24b540b885610093065c01284d900e607f402481e903be2e0a012c6a5172a2ca401a951706b22184028802527a6184438a86c70d921b2cacf934f101620141a681d300a6137ca1995f900ae0da402780f1005a0dd40d34057a866183c1a39099031217a4340813480a7133c1ac80250d4a184438a86c9269e202ca8b8805069a1b1496a8b95165200d443080510b5e594410c805306da033c0b1815f143a45e40cc4053aa2e0d6401286a50c221c54364934f101620141a68861111a4f4c3628b95006a1c1c9a383472d0e56ac0c485e50d0a076c0cb802527a60d6435286110e2a1b249a7880b2a2e20141a6807319120126039937f126e1ebc0248abb022101260398bb517322de41768ba6804b1a945ca8b29006a545c1ac886100a2009407196af09be1b2cb368a97070a22344bd80a906ca57e41494045926e2aec4c48da7056e1242012c02500e6322408685210795) (ReplayFast.packedGroup 6 0x16e267802880af01dc34c8861158e008c02b8843108e3834458802909ea134cb368277059a0d5c472903280b301dc02b8849017601642f8802900ee30f434c84f5099e003c5ff895b164d016600c80fb1056015c03b884901761a642dd802909f613d4267800f00ee30f45ff8b270112523a02bc077187a008c1bc84bd1c19014e34c92890399010634c802300ee09d461e84d502ce015200cc0770031009e34c81cd10c259b434f86a90d5a220c8de80a929d60a6402083e12be6087200dc1cd0d322184b36880b100a050c563820d069a1a7c356876b0ee2087410d819f093a57cc02040198d32073443088750032006c46080271b56133c26a812f001e32240f48052804f120c014401b80462ffc34c81cd10c2006a00ccbff0d32073443080230032006eb368026803321d434c88c10032078c00d802880331a644058805101e23040118e0d116222bc5ff81cd10ea2b1c02b86ad16520064014801b0be217fc6ee8a3b0a46209405587b729622dc42af8357071a443490882a7104641bc1bc4019899e081c1a6801880af1a64405880510ea2ffc37181cd158e008c0868057099e136c6d5801919120d3451292890bfe1aa46ee4057821a1a644608bff10ea07340078029003617fc6ee8a3b2c61006e5ff84d51912006c086811310ad006e43a81cd269e133c00784d5191207a400d8bff10c21ab459480572dd23774048885680af203c0118e0d116252c45b8909e803709dc267880b100a203c0118e0d116222bc5ff81cd158e006c1bc834d2a2a0d5c1d094b119b22dc4885910d030605fcb8f87771405006e00d8e0c80a737d40da81d8803712f442b400980360022028c01b14dd013e00d9066809b006c541404b80364032024c01b2291011e00d90fa808b006c826404180360daa01fc01b1cf100f600d8eba8073006c81e403780363f2a01ac01b1f3d00ce00d8eb88063184c080801300060a440ad8df51bba0424644825709b60434036800e8003006c38e8000805f01cc629402d8e2a05e438c40298036000402a802790ae009603982971b55007600d869900021b2436b88c1113e2b1c02a801d10ae01cc1588691004a009c2f8950b2c6e17fc08e85e710ea012c1ef40278036000455f811303d209e4103800e804b215c0b381fc8047000400dc0510d320924093813310ae016c00d800f00a212a405396e7164d00865ff81671879006e07a82130036133c0908051001e114c535401b808e1ab40288889042613d400d401d87120bba00ccdab1c1a12cc1bc4017836e2d7a008c003002500360e48bfe800f17dc0034009842e0022005d5c31c15001e37780e70e5209ac0d489b50e95001646a8daa80071a944308003002e00141e7828b06b2001c00e934f100a545c405834d006a506402887070b5e22341ab82552ce21e8cb2a87bd0456003496a800b0d0a113c28e8379046a06a40e9826d002201cc0218b410032114460c401980e618049528c56802308d44bf915b168230f40a684bd0022320c1758e268023039c3a68320801b21843528359002e000c00283cf003a4d3c00385af06ae08aca0c888d0f7a5a9ca8b880510160d34b3882550516003402881f30bbe002c1bc8051046a25fc8ad8011025a2d02008c3f3080e3edc80390db206e04fc2768146801700dc1058009846a0de2002c003002e545c1ac86a50aae1b2436986d7113600648cc87151092211c4e284dd072e0e2c016835106a6001401940078d4a0d6400b8003079e00749a78a97070a545c43080510e0e004406b80070042095c004826100161b1437a86f300721a144bd88550a36464c14c825306d500861e7800d09be09cc953929903e20082003c00710c2005c00183cf0d4a0d6400e934f070a2a5c00887f90766014426a84cf04e65ba444682f3061602a4100836b01be008c2f891fb1c2d008e5a0813d17aa055c48891b72666096460d400790c2005c00183cf0d4a0d6400e934f070a2a5c00880d700a21c1c039800709aa239413996e9111a0bcc0d6830b015208041b5802303de0f1430e8e17029a4154458904c804701443528359002e000c1e7801d269e135413982f304022184446830b152e0e14054836b01be595447284cf01ae1fe400683b32a2e269c94b804d0526086409c82250e2a01e42f8851d1682055cad0891125ea3212003c8612a2e005c00183cf0d4a0044006800704da5c1c26f888d134e0086b2a92f680231a9438e938d1f9d001e00380730d4a0d6400b8003079e0074a8b882b04e6002c00486f50de6004459980eb29f22b7a00ec861113622741c040098d4a000c26d951706b221840288707269e098412e8385152e544c00481a52c3259c405480c1042e45b41b540118d4a21840018017079e0034028861d1c2e3f640fa81fb0216035c826400b802e000c1e788610d4a4e32003c6a510c2000c00b83cf001a0ecca8b8279002206f4003800b04e6136c141401180e6008a006c30f1119002e13c807310561a9400587150be200348b8811902b2244c3d7866708aa0adc4248a18801b4e3430e400b8dea1bcc38882ab056e071c07282b0800f000c1d9951710561a948f691990e3a0adc37a85f10cce0aac0e089cc8007005ca8b835910c21a940288707004a000c36286c90d961bd4379934f000e210c42389c506ae0034afc842d0016))) (q (q (ReplayFast.packedGroup 5 0x4a5444f80248047006400d80731886008c07395c902ae37f41d986f300520142016c013001a000c01640318de601cc04788331a9500b600780350219005638580148023056c008829080531a6c38186f3089100864188b5e80372d0400cc01300320104000814d2d622ffc46b8020803300b400c814d002600a4086801b0062310c1ac800d21de4f4c0b283d90be200bc01383cb0a3e14fc01d87a4805b0534009802d11aa00a2016c379003204340a68013187a089c25e82d3079600a41ec88d317fd006600c814d003700b41044019829a30f400c8d8f06f1006600d83cb03fe094400c800c805b00b4009401b987a0534018801b1885006637992cb003100c6009800d247a000c37a810d052200c40208037007e053441888d5187a00949944041822a322201fc153079500de0098b7f001a48f40868013000600d62318290805f00bc6fa40318f8e0002011cb410c02310a00fd2ad004d005e8b88000800b1ca400380168003008c61e80231c1a00040068003003e2d7c00284b50452008c5d1926500530034001829080030034001801f16be001425a80230e0e009c35381ed04da136c553925904ae137436286f50466046c6f484fd008e0a44000883115ee012400782ad10a20e64603401f801a1bcc92c800d0046009c8f6826f168205cc006802923da001425a8041003e00dc06b8035001a47b41378b41007e1a6ca0c8031258d007e00691ed04de1bcc34d8629000601a48f188670166007c02184b725060572021c86b0e0e0ba4173857104ba1b72020c00d004647b413784db00062e8c26e943b0e1100a6011800d23da09bc5a092c70be21bcc00284b50de222541148003004e13745d18697010637a494a81dd16de24a449689330cc61984332870903ee26bc4928a35010e5ccc2a0402382b6008a002c14d09aa00a46e28003000a372a014c16709aa235c613402385221354001802911ae0154011402d80060032014c07300523194039800318b900a6385800c804f010c6ee401d8fd22af200dc1b30e021bc49f18fcd03c224dc454890080331a6c37991ed04e6054c51b869b0de64b1c8f6802d03060142006c1cd0032003402040198032003434c8053003a1aa4443934f0036013c1bc401b843a0a645e24019801a1a644308ac70032014c356869f110e00a400e81d309a659b4a8a8975074e009c00d838480831a64430928f0081003600c80570fe61fd4415869910c22b1c00c802300ee30f402c800f005213d444f966d17fe383459384bd1a720de449b91b7108621241a687af13ce0d5c05d89750f32199c9d2810d001a09a4098405980b61a6202bc05900ad) (ReplayFast.packedGroup 4 0x1bc425a8895002a5d4494a88b701be00746214015852200c4010400180020af42678012800b001401740078002136c0094005801a005400084db029a0014020935f003500160098c43002e006c621801900060a440208005021a09cc53d801e800b0104113836f188600642e181370036042c0a686f10e061bf400080730d4e00142678dab004a2254b098033007a24dc4c489d5092217141bf80450072184c524400580360104113810b188645c4013937904b50006006800f0036004c011800305220014013800100560102002c00f0026000c148802d0046006c08580292736118449b893b180e26dc4e1800522e2310a002c0af0036004c00186a70dde039c00280070e5207e41bc81a9014100a60098003005a1a9c011801b02161c1c00c86fd0b860dbc0398c8903da09b426a96eb24b245c412b91ed1b5600942f8814d0d8a310c9ff8b5f04522254119856b01ce189c4cb804b01d226fc1bf93e8804700b40398023004e37d4006860d2dd60034009802d0046009c35580731bea18340018291001e00641b78461180e02bc7cc95ab0f7645e4a0c92c709c9008e009802d001a14bc039800300020a4400d800f1bea0104083825908c224dc49d8c0712561ebc48a95c1029a14bc0008041044e006c00182910d4e0a64a0c8c430046)) (q (ReplayFast.packedGroup 2 0x57040058c3d0012134c6d54009a66a24dc14c83c71256262402640078026000c0088e0b09b22bdc002cc3d00030034009800500060a44000800700e6322400d810d2c2611dc2378937180e0de44958989029a4aacb6c829903520f440044005829a00040398007000a322400d9613126e28b449580030452) (ReplayFast.packedGroup 1 0x1a004c001829102b6004c0028c3d0002137468b4005801a004400380051a2d001e70680130006382c003800f0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43446 : (runProg 6 (evenMask 217) (s43446,get4 s43446 0) p43446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2809 u56 56),(R Z6920 u16 16),(R u1 Z3 1)⟩,⟨(R u28 Z568 28),Z3797,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1315,(R Z5115 u78 78),Z1315,Z1315⟩,⟨Z2062,(R (R Z5777 u96 96) u126 126),Z2062,Z2062⟩⟩,⟨⟨Z158,Z3080,Z7244,Z158⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u28 Z1439 28),(R Z5268 u96 96),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u107 Z2239 107),Z6005,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z300,Z3359,Z7535,Z300⟩,⟨Z1019,Z4813,Z1019,Z1019⟩,⟨Z1745,(R Z5511 u96 96),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6306,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z398,Z3581,Z398,Z398⟩,⟨Z1164,(R Z4989 u126 126),Z1164,Z1164⟩,⟨Z1950,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1950,Z1950⟩,⟨(R u49 Z2576 49),Z6666,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u113 Z2921 113),Z7003,(R u65 Z27 65)⟩,⟨(R Z616 u92 92),Z3847,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1341,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1341,Z1341⟩,⟨(R Z2100 u120 120),(R (R Z5813 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z178,(R u109 Z3150 109),(R Z7317 u16 16),Z178⟩,⟨Z924,(R Z4570 u96 96),Z924,Z924⟩,⟨(R u95 Z1505 95),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u107 Z2272 107),Z6078,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z334,Z3432,Z7619,Z334⟩,⟨Z1062,(R Z4865 u96 96),Z1062,Z1062⟩,⟨(R u43 Z1792 43),Z5569,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3633,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1187,(R Z5016 u96 96),Z1187,Z1187⟩,⟨Z1976,(R Z5708 u96 96),Z1976,Z1976⟩,⟨Z2626,Z6742,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2975,Z7107,(R u1 Z44 1)⟩,⟨Z688,(R Z4010 u96 96),Z688,Z688⟩,⟨(R u28 Z1369 28),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2177,(R (R Z5853 u56 56) u120 120),Z2177,Z2177⟩⟩,⟨⟨(R u1 Z199 1),(R u95 Z3252 95),(R Z7377 u16 16),(R u1 Z199 1)⟩,⟨Z971,(R (R Z4678 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1541 u22 22),Z5355,(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2311 45),Z6154,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z356,Z3488,Z7776,Z356⟩,⟨(R u86 Z1124 86),(R Z4903 u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1859,(R (R Z5604 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2511 113),Z6460,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z488,Z3683,Z488,Z488⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5053 u56 56) u120 120),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1995,(R (R Z5739 u56 56) u120 120),Z1995,Z1995⟩,⟨(R Z2676 u120 120),Z6797,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u107 Z3031 107),(R Z7179 u16 16),(R u1 Z100 1)⟩,⟨(R u95 Z756 95),(R (R Z4184 u78 78) u126 126),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u28 Z1422 28),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2218 43),Z5907,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z249,Z3321,Z7441,Z249⟩,⟨Z996,(R Z4749 u126 126),Z996,Z996⟩,⟨(R (R u95 Z1620 95) u96 96),Z5387,(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6234 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z382,Z3524,Z382,Z382⟩,⟨(R u86 Z1141 86),Z4939,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1886,(R (R Z5643 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3739,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1286,(R (R Z5078 u78 78) u96 96),Z1286,Z1286⟩,⟨Z2034,(R (R Z5759 u96 96) u126 126),Z2034,Z2034⟩,⟨(R u113 Z2720 113),Z6854,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2829,Z6937,(R u1 Z9 1)⟩,⟨(R Z587 u16 16),Z3813,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1319 28),(R Z5121 u78 78),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2077,(R (R Z5781 u96 96) u126 126),Z2077,Z2077⟩⟩,⟨⟨Z162,(R (R Z3101 u92 92) u128 128),Z7263,Z162⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4497 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1475,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1475,Z1475⟩,⟨(R u43 Z2243 43),Z6010,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z309,Z3376,Z7553,Z309⟩,⟨Z1027,Z4826,Z1027,Z1027⟩,⟨Z1756,(R Z5522 u96 96),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6326,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z402,Z3591,Z402,Z402⟩,⟨Z1175,(R Z5000 u126 126),Z1175,Z1175⟩,⟨Z1959,(R Z5678 u126 126),Z1959,Z1959⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2942,(R Z7037 u16 16),(R u65 Z31 65)⟩,⟨(R u45 Z628 45),Z3868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1351,(R Z5140 u78 78),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5826 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z184,Z3165,(R Z7332 u16 16),Z184⟩,⟨Z933,(R (R (R Z4575 u56 56) u96 96) u120 120),Z933,Z933⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨(R u107 Z2276 107),Z6094,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z341,Z3451,Z7654,Z341⟩,⟨(R Z1067 u22 22),(R Z4874 u126 126),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1827 107),Z5578,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2495 49),Z6394,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨(R u95 Z1191 95),(R Z5020 u96 96),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z1983,(R Z5712 u96 96),Z1983,Z1983⟩,⟨(R Z2651 u56 56),Z6758,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2988,Z7119,(R u65 Z64 65)⟩,⟨(R Z694 u16 16),Z4059,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1400,(R (R Z5163 u78 78) u126 126),Z1400,Z1400⟩,⟨Z2198,(R (R Z5859 u56 56) u120 120),Z2198,Z2198⟩⟩,⟨⟨(R u1 Z213 1),(R u64 Z3267 64),Z7406,(R u1 Z213 1)⟩,⟨Z983,(R (R Z4696 u56 56) u120 120),Z983,Z983⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5361 u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2316 109),Z6174,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z363,Z3495,Z7780,Z363⟩,⟨(R u86 Z1128 86),(R Z4910 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1867,(R Z5612 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z6476,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3708,Z500,Z500⟩,⟨(R u86 Z1230 86),(R (R Z5063 u78 78) u96 96),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2006,(R Z5745 u126 126),Z2006,Z2006⟩,⟨Z2681,Z6812,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u107 Z3041 107),Z7191,(R u65 Z116 65)⟩,⟨Z772,(R (R Z4240 u56 56) u120 120),Z772,Z772⟩,⟨(R u28 Z1426 28),(R (R Z5204 u56 56) u120 120),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u43 Z2225 43),Z5958,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z268 u22 22),Z3325,Z7456,(R Z268 u22 22)⟩,⟨(R u28 Z1000 28),(R Z4757 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u95 Z1624 95),Z5394,(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u45 Z2335 45),(R Z6250 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z386,Z3545,Z386,Z386⟩,⟨(R u86 Z1145 86),Z4944,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1890,(R (R Z5649 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u49 Z2532 49),Z6588,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3759,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1302,(R Z5085 u78 78),Z1302,Z1302⟩,⟨Z2044,(R (R (R Z5764 u56 56) u96 96) u120 120),Z2044,Z2044⟩,⟨Z2734,Z6870,Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2834 u120 120),Z6962,(R u65 Z19 65)⟩,⟨Z602,Z3818,Z602,Z602⟩,⟨(R u28 Z1323 28),(R Z5126 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2084,(R (R Z5786 u96 96) u126 126),Z2084,Z2084⟩⟩,⟨⟨Z166,Z3105,(R Z7298 u16 16),Z166⟩,⟨(R Z905 u22 22),(R Z4506 u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1490 u31 31),(R (R Z5281 u56 56) u120 120),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2247 43),Z6034,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z323,Z3392,Z7579,Z323⟩,⟨(R Z1036 u92 92),(R Z4847 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1775,(R Z5543 u96 96),Z1775,Z1775⟩,⟨Z2476,Z6338,Z2476,Z2476⟩⟩,⟨⟨(R u1 Z408 1),Z3599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u95 Z1179 95),Z5006,(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1965,(R (R Z5694 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2603 113),Z6713,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2958,(R Z7059 u16 16),(R u1 Z36 1)⟩,⟨(R u109 Z659 109),Z3876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1355 u92 92),(R (R Z5146 u78 78) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,(R (R Z5834 u56 56) u120 120),Z2155,Z2155⟩⟩,⟨⟨Z188,(R u64 Z3173 64),(R Z7344 u16 16),Z188⟩,⟨Z957,(R (R Z4582 u96 96) u126 126),Z957,Z957⟩,⟨Z1525,(R Z5342 u96 96),Z1525,Z1525⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z347,Z3456,Z7658,Z347⟩,⟨(R u86 Z1072 86),(R Z4887 u126 126),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1840,(R (R Z5583 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2500 49),Z6422,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z471,Z3656,Z471,Z471⟩,⟨Z1197,(R Z5034 u126 126),Z1197,Z1197⟩,⟨Z1987,(R Z5716 u96 96),Z1987,Z1987⟩,⟨Z2662,(R Z6773 u16 16),Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2995 u126 126),Z7141,(R u65 Z68 65)⟩,⟨Z724,(R Z4138 u78 78),Z724,Z724⟩,⟨(R u28 Z1414 28),(R Z5172 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2202,(R Z5868 u126 126),Z2202,Z2202⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3274 64),Z7423,(R u65 Z227 65)⟩,⟨Z988,(R (R (R Z4716 u56 56) u120 120) u126 126),Z988,Z988⟩,⟨(R u95 Z1612 95),(R Z5371 u126 126),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z372,Z3501,Z7785,Z372⟩,⟨(R u86 Z1133 86),(R Z4916 u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1876,(R (R Z5621 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2519 113),Z6498,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3716,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨Z2020,(R Z5750 u126 126),Z2020,Z2020⟩,⟨(R u49 Z2694 49),Z6825,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3052,Z7200,(R u65 Z126 65)⟩,⟨Z821,(R Z4308 u126 126),Z821,Z821⟩,⟨(R u28 Z1430 28),(R Z5237 u96 96),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2230 107),Z5974,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u86 Z276 86),Z3339,Z7486,(R u86 Z276 86)⟩,⟨(R u28 Z1004 28),(R (R Z4766 u78 78) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (R Z5404 u56 56) u120 120),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u45 Z2339 45),(R Z6272 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z390,Z3550,Z390,Z390⟩,⟨Z1149,(R Z4950 u126 126),Z1149,Z1149⟩,⟨(R u109 Z1924 109),Z5655,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),Z6595,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3764,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1307,(R (R Z5105 u78 78) u96 96),Z1307,Z1307⟩,⟨Z2049,(R Z5768 u96 96),Z2049,Z2049⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z6885 u16 16),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2838 u120 120),Z6979,(R u65 Z23 65)⟩,⟨(R Z612 u92 92),Z3830,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1327,(R Z5130 u78 78),Z1327,Z1327⟩,⟨Z2093,(R (R Z5803 u56 56) u120 120),Z2093,Z2093⟩⟩,⟨⟨Z174,(R u45 Z3124 45),(R Z7309 u16 16),Z174⟩,⟨(R u86 Z920 86),(R Z4554 u96 96),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u95 Z1496 95),Z5300,(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u43 Z2252 43),Z6054,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z330,Z3412,Z7600,Z330⟩,⟨(R Z1040 u92 92),(R Z4860 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1781,(R Z5548 u96 96),Z1781,Z1781⟩,⟨(R Z2484 u128 128),Z6358,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z423 1),Z3604,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u95 Z1183 95),(R Z5012 u96 96),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1970,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1970,Z1970⟩,⟨(R u113 Z2613 113),Z6725,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2968,Z7073,(R u1 Z40 1)⟩,⟨(R Z665 u78 78),Z3881,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1360,(R (R Z5151 u78 78) u96 96),Z1360,Z1360⟩,⟨Z2173,(R (R Z5847 u56 56) u120 120),Z2173,Z2173⟩⟩,⟨⟨Z192,Z3211,(R Z7365 u16 16),Z192⟩,⟨Z967,(R (R Z4636 u56 56) u120 120),Z967,Z967⟩,⟨Z1532,Z5349,Z1532,Z1532⟩,⟨(R u45 Z2307 45),Z6133,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z351,Z3463,Z7702,Z351⟩,⟨Z1083,(R (R Z4898 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1852,Z5595,Z1852,Z1852⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z480,Z3674,Z480,Z480⟩,⟨Z1209,(R (R Z5047 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1991,(R (R Z5728 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2669,Z6784,Z2669,Z2669⟩⟩⟩,⟨⟨⟨Z88,Z2999,(R Z7174 u16 16),Z88⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4158 u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u28 Z1418 28),(R (R Z5181 u78 78) u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2206,Z5875,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z237 65),(R u64 Z3283 64),Z7435,(R u65 Z237 65)⟩,⟨Z992,Z4735,Z992,Z992⟩,⟨(R u95 Z1616 95),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 Z2326 109),Z6214,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3517,Z7794,(R Z378 u16 16)⟩,⟨(R u86 Z1137 86),(R Z4927 u96 96),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1882,(R (R Z5634 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3724,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1278,(R Z5074 u78 78),Z1278,Z1278⟩,⟨Z2026,(R Z5755 u96 96),Z2026,Z2026⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨Z139,(R u64 (R u28 Z3065 28) 64),Z7229,Z139⟩,⟨(R Z828 u96 96),(R (R Z4408 u56 56) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u28 Z1434 28),Z5255,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2235 107),Z5993,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z286,Z3351,Z7513,Z286⟩,⟨Z1008,Z4790,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6286 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z394,Z3557,Z394,Z394⟩,⟨Z1155,(R Z4981 u96 96),Z1155,Z1155⟩,⟨(R u109 Z1936 109),Z5660,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2556 113),Z6642,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1311 28),(R Z5109 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2054,(R (R Z5772 u96 96) u126 126),Z2054,Z2054⟩,⟨Z2787,(R Z6901 u16 16),Z2787,Z2787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2810 u56 56),(R Z6923 u16 16),(R u1 Z4 1)⟩,⟨(R u28 Z573 28),Z3800,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1316,(R Z5116 u78 78),Z1316,Z1316⟩,⟨Z2064,(R Z5778 u96 96),Z2064,Z2064⟩⟩,⟨⟨Z159,Z3092,Z7246,Z159⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4456 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,(R Z5269 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z6006,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z305,Z3372,Z7536,Z305⟩,⟨Z1021,(R Z4816 u96 96),Z1021,Z1021⟩,⟨Z1746,Z5513,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6314,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z399,Z3582,Z399,Z399⟩,⟨Z1167,(R Z4992 u96 96),Z1167,Z1167⟩,⟨Z1953,(R Z5669 u96 96),Z1953,Z1953⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2928 113),Z7004,(R u65 Z28 65)⟩,⟨(R Z617 u92 92),Z3854,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1342,(R Z5135 u78 78),Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R Z5816 u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z179,(R u109 Z3151 109),(R Z7320 u16 16),Z179⟩,⟨(R u86 Z926 86),(R Z4572 u96 96),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u95 Z1506 95),(R (R Z5309 u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2273 107),Z6082,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z335,Z3433,Z7634,Z335⟩,⟨(R Z1063 u22 22),(R (R Z4866 u96 96) u126 126),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1815 107),(R Z5570 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2492 49),Z6382,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u95 Z1188 95),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1979,(R Z5709 u96 96),Z1979,Z1979⟩,⟨Z2628,Z6749,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2976,Z7109,(R u1 Z45 1)⟩,⟨Z689,(R (R Z4034 u56 56) u120 120),Z689,Z689⟩,⟨(R u95 Z1397 95),(R (R Z5156 u78 78) u96 96),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2178,Z5854,Z2178,Z2178⟩⟩,⟨⟨(R u1 Z200 1),(R u95 Z3255 95),(R Z7384 u16 16),(R u1 Z200 1)⟩,⟨Z980,(R (R Z4680 u56 56) u120 120),Z980,Z980⟩,⟨(R Z1544 u22 22),Z5357,(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u45 Z2312 45),Z6158,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z357,Z3489,Z7777,Z357⟩,⟨(R u86 Z1125 86),(R Z4905 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1862,(R Z5606 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z489,Z3684,Z489,Z489⟩,⟨(R (R Z1225 u22 22) u56 56),(R Z5056 u126 126),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1996,(R Z5741 u126 126),Z1996,Z1996⟩,⟨(R Z2677 u120 120),Z6800,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u107 Z3033 107),(R Z7181 u16 16),(R u1 Z101 1)⟩,⟨(R u95 Z758 95),(R Z4186 u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u28 Z1423 28),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2221 43),Z5943,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z256,Z3322,Z7442,Z256⟩,⟨(R u28 Z997 28),(R Z4751 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R u95 Z1621 95) u96 96),(R Z5388 u126 126),(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨(R u45 Z2331 45),(R Z6238 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z383,Z3525,Z383,Z383⟩,⟨(R u86 Z1142 86),Z4940,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1887,(R Z5645 u126 126),Z1887,Z1887⟩,⟨(R u49 Z2529 49),Z6582,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3741,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1287,(R Z5080 u78 78),Z1287,Z1287⟩,⟨Z2038,(R Z5761 u96 96),Z2038,Z2038⟩,⟨(R u113 Z2725 113),Z6863,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2830,Z6947,(R u1 Z12 1)⟩,⟨Z592,Z3814,Z592,Z592⟩,⟨(R u28 Z1320 28),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2079,(R (R (R Z5783 u56 56) u96 96) u120 120),Z2079,Z2079⟩⟩,⟨⟨Z163,(R Z3102 u92 92),(R Z7293 u16 16),Z163⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1483,(R Z5274 u96 96),Z1483,Z1483⟩,⟨(R u43 Z2244 43),Z6014,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z310,Z3378,Z7555,Z310⟩,⟨Z1028,(R Z4828 u96 96),Z1028,Z1028⟩,⟨Z1768,(R (R Z5528 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2435,Z6330,Z2435,Z2435⟩⟩,⟨⟨Z403,Z3595,Z403,Z403⟩,⟨(R u95 Z1176 95),(R Z5002 u96 96),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1961,(R (R Z5683 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u49 Z2590 49),Z6690,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2946,Z7044,(R u65 Z32 65)⟩,⟨(R u45 Z634 45),Z3873,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1352,(R Z5142 u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5828 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z185,Z3167,(R Z7334 u16 16),Z185⟩,⟨Z936,(R (R (R Z4576 u56 56) u96 96) u120 120),Z936,Z936⟩,⟨Z1520,(R Z5330 u96 96),Z1520,Z1520⟩,⟨(R u107 Z2277 107),Z6102,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z343,Z3452,Z7655,Z343⟩,⟨Z1068,(R (R Z4879 u56 56) u120 120),Z1068,Z1068⟩,⟨(R u107 Z1828 107),(R Z5579 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨(R u95 Z1192 95),(R (R Z5025 u56 56) u120 120),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z1984,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1984,Z1984⟩,⟨Z2652,(R Z6764 u16 16),Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2992,Z7138,(R u65 Z65 65)⟩,⟨(R Z695 u16 16),(R Z4082 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u95 Z1403 95),(R Z5165 u78 78),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨Z2199,(R (R Z5863 u56 56) u120 120),Z2199,Z2199⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3268 64),Z7412,(R u65 Z221 65)⟩,⟨Z984,(R Z4704 u126 126),Z984,Z984⟩,⟨(R u95 Z1609 95),(R Z5363 u96 96),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2317 109),Z6178,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z365,Z3496,Z7782,Z365⟩,⟨(R u86 Z1130 86),(R (R Z4911 u78 78) u96 96),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1869,(R (R (R Z5613 u56 56) u96 96) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2516 113),Z6478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z501,Z3710,Z501,Z501⟩,⟨Z1233,(R Z5064 u78 78),Z1233,Z1233⟩,⟨Z2012,(R (R Z5747 u56 56) u120 120),Z2012,Z2012⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u107 Z3042 107),Z7193,(R u65 Z117 65)⟩,⟨Z808,(R Z4248 u126 126),Z808,Z808⟩,⟨(R u28 Z1427 28),Z5205,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u107 Z2226 107),Z5962,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z270 u22 22),Z3326,Z7457,(R Z270 u22 22)⟩,⟨Z1001,(R (R Z4758 u78 78) u96 96),Z1001,Z1001⟩,⟨(R u28 Z1636 28),(R Z5395 u126 126),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u45 Z2336 45),(R Z6258 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z387,Z3546,Z387,Z387⟩,⟨(R u86 Z1146 86),Z4946,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u45 Z1892 45),(R Z5652 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z6590,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3760,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1304,(R (R Z5086 u78 78) u126 126),Z1304,Z1304⟩,⟨Z2046,(R Z5765 u96 96),Z2046,Z2046⟩,⟨(R (R Z2756 u22 22) u56 56),Z6871,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2835 u120 120),Z6965,(R u65 Z20 65)⟩,⟨Z604,Z3820,Z604,Z604⟩,⟨Z1324,(R Z5127 u78 78),Z1324,Z1324⟩,⟨Z2086,(R (R Z5788 u96 96) u126 126),Z2086,Z2086⟩⟩,⟨⟨Z167,(R u45 Z3108 45),(R Z7301 u16 16),Z167⟩,⟨(R Z906 u22 22),(R Z4508 u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u95 Z1493 95),(R (R Z5288 u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u43 Z2249 43),(R Z6038 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z326,Z3393,Z7586,Z326⟩,⟨(R Z1037 u92 92),(R Z4849 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1778,(R Z5544 u96 96),Z1778,Z1778⟩,⟨Z2479,Z6342,Z2479,Z2479⟩⟩,⟨⟨(R u1 Z411 1),Z3601,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,(R (R Z5008 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1966,(R (R Z5698 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2604 113),(R Z6715 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2959,(R Z7064 u16 16),(R u1 Z37 1)⟩,⟨(R u109 Z660 109),Z3878,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1356 u92 92),(R (R Z5148 u78 78) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2169,(R Z5837 u126 126),Z2169,Z2169⟩⟩,⟨⟨Z189,Z3176,(R Z7347 u16 16),Z189⟩,⟨Z958,(R Z4586 u96 96),Z958,Z958⟩,⟨Z1526,Z5343,Z1526,Z1526⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z348,Z3458,Z7667,Z348⟩,⟨(R u86 Z1076 86),(R (R Z4890 u56 56) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1841,(R Z5584 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2502 49),Z6426,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z472,Z3660,Z472,Z472⟩,⟨Z1201,(R (R Z5038 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1988,(R (R Z5721 u56 56) u120 120),Z1988,Z1988⟩,⟨Z2663,Z6779,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2996,Z7142,(R u65 Z69 65)⟩,⟨(R Z746 u16 16),(R Z4142 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1415 28),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2203,(R (R (R Z5869 u56 56) u120 120) u126 126),Z2203,Z2203⟩⟩,⟨⟨(R u65 Z231 65),(R u64 Z3276 64),Z7425,(R u65 Z231 65)⟩,⟨Z989,(R (R Z4718 u56 56) u120 120),Z989,Z989⟩,⟨(R u95 Z1613 95),(R Z5374 u96 96),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 Z2323 109),Z6198,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3503,Z7787,(R Z374 u16 16)⟩,⟨(R u86 Z1134 86),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1877,(R Z5623 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2521 113),Z6506,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3719,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1255,(R Z5068 u78 78),Z1255,Z1255⟩,⟨Z2021,(R Z5752 u126 126),Z2021,Z2021⟩,⟨(R u49 Z2700 49),Z6830,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u28 Z3056 28),Z7206,(R u65 Z127 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4382 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u28 Z1431 28),(R (R Z5243 u56 56) u120 120),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z277,Z3341,Z7492,Z277⟩,⟨Z1005,(R Z4774 u96 96),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5405,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6274 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z391,Z3551,Z391,Z391⟩,⟨Z1151,(R Z4969 u96 96),Z1151,Z1151⟩,⟨(R u109 Z1925 109),Z5657,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3765,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1308 28),(R Z5106 u78 78),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2050,(R Z5769 u96 96),Z2050,Z2050⟩,⟨(R u86 Z2770 86),Z6889,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2893,Z6983,(R u65 Z24 65)⟩,⟨Z613,Z3842,Z613,Z613⟩,⟨Z1338,(R Z5131 u78 78),Z1338,Z1338⟩,⟨(R Z2096 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z175,(R u109 Z3143 109),(R Z7311 u16 16),Z175⟩,⟨(R u86 Z921 86),(R Z4558 u96 96),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1497,(R (R Z5303 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u107 Z2269 107),Z6058,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z331,Z3415,Z7601,Z331⟩,⟨(R Z1041 u92 92),(R Z4861 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1782,(R (R Z5549 u96 96) u126 126),Z1782,Z1782⟩,⟨(R Z2485 u128 128),Z6366,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,(R Z5013 u96 96),Z1184,Z1184⟩,⟨Z1972,(R (R Z5704 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2614 113),(R Z6732 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2970,Z7083,(R u1 Z41 1)⟩,⟨Z676,Z3884,Z676,Z676⟩,⟨(R u28 Z1362 28),(R (R Z5152 u78 78) u96 96),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2174,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2174,Z2174⟩⟩,⟨⟨Z193,(R u64 Z3216 64),(R Z7366 u16 16),Z193⟩,⟨Z968,(R Z4644 u126 126),Z968,Z968⟩,⟨Z1535,(R Z5350 u126 126),Z1535,Z1535⟩,⟨(R u45 Z2308 45),Z6134,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z352,Z3464,Z7703,Z352⟩,⟨Z1094,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1094,Z1094⟩,⟨Z1853,(R Z5596 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z483,Z3675,Z483,Z483⟩,⟨Z1218,Z5048,Z1218,Z1218⟩,⟨Z1992,Z5729,Z1992,Z1992⟩,⟨Z2670,Z6787,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u43 Z3009 43),(R Z7175 u16 16),(R u1 Z89 1)⟩,⟨Z752,(R (R (R Z4174 u56 56) u78 78) u120 120),Z752,Z752⟩,⟨(R u28 Z1419 28),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2214 43),Z5879,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3317,Z7437,(R u65 Z239 65)⟩,⟨Z993,(R Z4741 u96 96),Z993,Z993⟩,⟨(R u95 Z1617 95),(R Z5379 u96 96),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2327 109),Z6218,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3519,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u86 Z1138 86),(R (R Z4933 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1883,(R (R Z5639 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2525 49),Z6522,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1279,(R Z5075 u78 78),Z1279,Z1279⟩,⟨Z2028,(R Z5756 u96 96),Z2028,Z2028⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z141,(R u28 Z3067 28),Z7232,Z141⟩,⟨(R (R Z829 u78 78) u96 96),Z4422,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u28 Z1435 28),(R Z5258 u96 96),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u107 Z2236 107),Z5994,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u86 Z289 86),Z3352,Z7532,(R u86 Z289 86)⟩,⟨(R u28 Z1009 28),Z4791,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1731,(R (R Z5414 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6294,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z395,Z3559,Z395,Z395⟩,⟨Z1158,Z4982,Z1158,Z1158⟩,⟨Z1939,(R Z5661 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2557 113),Z6646,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3793,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1312,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1312,Z1312⟩,⟨Z2056,(R Z5774 u96 96),Z2056,Z2056⟩,⟨Z2801,Z6902,Z2801,Z2801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2827,(R Z6926 u16 16),(R u1 Z7 1)⟩,⟨(R u28 Z579 28),Z3810,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1317,(R (R Z5117 u78 78) u96 96),Z1317,Z1317⟩,⟨Z2067,(R (R (R Z5779 u56 56) u96 96) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z160,(R Z3099 u128 128),Z7258,Z160⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4464 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,(R Z5270 u96 96),Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z6007,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z307,Z3373,Z7537,Z307⟩,⟨Z1022,(R (R Z4822 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1754,(R (R Z5517 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6316,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z400,Z3585,Z400,Z400⟩,⟨(R Z1169 u31 31),(R (R Z4998 u56 56) u120 120),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1955,(R (R Z5670 u96 96) u126 126),Z1955,Z1955⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2934 113),Z7005,(R u65 Z29 65)⟩,⟨Z618,Z3861,Z618,Z618⟩,⟨Z1343,(R (R Z5136 u78 78) u126 126),Z1343,Z1343⟩,⟨Z2102,(R (R Z5819 u56 56) u120 120),Z2102,Z2102⟩⟩,⟨⟨Z181,(R Z3153 u126 126),(R Z7321 u16 16),Z181⟩,⟨(R u86 Z927 86),(R (R (R Z4573 u56 56) u96 96) u120 120),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u95 Z1507 95),(R Z5310 u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2274 107),Z6086,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z336,Z3434,Z7641,Z336⟩,⟨(R Z1064 u22 22),(R Z4867 u96 96),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u107 Z1818 107),(R (R Z5573 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2493 49),Z6386,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3637,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u95 Z1189 95),(R Z5018 u96 96),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1981,(R Z5710 u96 96),Z1981,Z1981⟩,⟨Z2648,Z6753,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2986,Z7112,(R u65 Z62 65)⟩,⟨(R Z692 u16 16),(R (R Z4036 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u95 Z1398 95),(R Z5158 u78 78),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨Z2195,(R (R Z5857 u56 56) u120 120),Z2195,Z2195⟩⟩,⟨⟨(R u1 Z201 1),(R Z3258 u128 128),Z7399,(R u1 Z201 1)⟩,⟨Z981,(R Z4688 u126 126),Z981,Z981⟩,⟨(R Z1545 u22 22),(R (R Z5359 u56 56) u120 120),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u109 Z2314 109),Z6162,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z359,Z3491,Z7778,Z359⟩,⟨(R u86 Z1126 86),(R Z4908 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1863,(R Z5609 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z6468,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z495,Z3688,Z495,Z495⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5059 u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z1999,(R (R Z5743 u56 56) u120 120),Z1999,Z1999⟩,⟨(R Z2679 u120 120),Z6801,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩,⟨⟨⟨Z113,(R u107 Z3035 107),(R Z7184 u16 16),Z113⟩,⟨(R u95 Z764 95),(R Z4214 u96 96),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u28 Z1424 28),(R (R Z5190 u78 78) u126 126),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u43 Z2223 43),Z5954,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z258,Z3323,Z7454,Z258⟩,⟨(R u28 Z998 28),(R Z4752 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R (R u95 Z1622 95) u96 96),Z5391,(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨(R u45 Z2333 45),(R Z6242 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z384,Z3540,Z384,Z384⟩,⟨(R u86 Z1143 86),Z4941,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1888,(R (R Z5647 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2530 49),Z6584,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3756,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1293,(R Z5082 u78 78),Z1293,Z1293⟩,⟨Z2041,(R Z5762 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z6866,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2831,Z6950,(R u1 Z16 1)⟩,⟨Z593,Z3816,Z593,Z593⟩,⟨(R u28 Z1321 28),(R Z5124 u78 78),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2080,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z2080,Z2080⟩⟩,⟨⟨Z164,(R (R Z3103 u92 92) u128 128),(R Z7295 u16 16),Z164⟩,⟨Z883,(R (R Z4499 u56 56) u120 120),Z883,Z883⟩,⟨Z1484,(R (R Z5275 u96 96) u126 126),Z1484,Z1484⟩,⟨(R u43 Z2245 43),Z6018,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z318,Z3380,Z7562,Z318⟩,⟨Z1031,(R (R Z4834 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1769,(R Z5532 u96 96),Z1769,Z1769⟩,⟨(R u64 Z2452 64),Z6332,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z405,Z3596,Z405,Z405⟩,⟨Z1177,Z5003,Z1177,Z1177⟩,⟨Z1962,(R Z5685 u126 126),Z1962,Z1962⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2947,(R Z7056 u16 16),(R u65 Z34 65)⟩,⟨(R u45 Z637 45),Z3874,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1353,(R Z5143 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5832 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z186,(R u64 Z3169 64),(R Z7336 u16 16),Z186⟩,⟨Z941,(R Z4578 u96 96),Z941,Z941⟩,⟨Z1522,(R (R Z5336 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u107 Z2278 107),(R Z6106 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z344,Z3454,Z7656,Z344⟩,⟨(R u86 Z1070 86),(R Z4881 u126 126),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1833,(R (R Z5581 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2497 49),Z6406,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨Z1193,Z5030,Z1193,Z1193⟩,⟨Z1985,(R Z5714 u96 96),Z1985,Z1985⟩,⟨(R Z2653 u56 56),(R Z6767 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2993 u126 126),Z7139,(R u65 Z66 65)⟩,⟨Z696,(R (R Z4106 u56 56) u120 120),Z696,Z696⟩,⟨(R u95 Z1404 95),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨Z2200,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2200,Z2200⟩⟩,⟨⟨(R u65 Z225 65),(R u64 Z3270 64),Z7414,(R u65 Z225 65)⟩,⟨Z985,(R (R Z4712 u56 56) u120 120),Z985,Z985⟩,⟨(R u95 Z1610 95),(R (R Z5369 u56 56) u120 120),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z366,Z3498,Z7783,Z366⟩,⟨(R u86 Z1131 86),(R Z4913 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1873,(R Z5614 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2517 113),Z6482,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z505,Z3712,Z505,Z505⟩,⟨(R u86 Z1239 86),(R Z5065 u78 78),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2017,(R (R (R Z5748 u56 56) u120 120) u126 126),Z2017,Z2017⟩,⟨(R u49 Z2688 49),Z6823,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u107 Z3044 107),Z7196,(R u65 Z118 65)⟩,⟨Z810,(R (R Z4298 u56 56) u120 120),Z810,Z810⟩,⟨(R u28 Z1428 28),(R Z5225 u96 96),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2228 107),(R Z5966 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z272 u22 22),Z3327,Z7458,(R Z272 u22 22)⟩,⟨Z1002,(R Z4761 u78 78),Z1002,Z1002⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R Z5399 u56 56) u120 120),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R u45 Z2337 45),(R Z6266 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z388,Z3547,Z388,Z388⟩,⟨(R u86 Z1147 86),(R (R Z4948 u56 56) u120 120),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u45 Z1905 45),(R Z5653 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2550 113),Z6593,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3761,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1305,(R Z5102 u78 78),Z1305,Z1305⟩,⟨Z2047,(R (R Z5766 u96 96) u126 126),Z2047,Z2047⟩,⟨(R (R Z2757 u22 22) u56 56),Z6872,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2836 u120 120),Z6973,(R u65 Z21 65)⟩,⟨Z606,Z3823,Z606,Z606⟩,⟨Z1325,(R (R Z5128 u78 78) u96 96),Z1325,Z1325⟩,⟨Z2088,(R (R Z5792 u56 56) u120 120),Z2088,Z2088⟩⟩,⟨⟨Z172,(R u45 Z3115 45),(R Z7302 u16 16),Z172⟩,⟨Z907,(R Z4514 u96 96),Z907,Z907⟩,⟨(R u95 Z1494 95),(R (R Z5294 u56 56) u120 120),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u43 Z2250 43),Z6046,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z328,Z3395,Z7598,Z328⟩,⟨Z1038,(R (R Z4855 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1779,(R Z5546 u96 96),Z1779,Z1779⟩,⟨(R Z2482 u128 128),Z6350,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z3602,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1181,Z5009,Z1181,Z1181⟩,⟨Z1967,Z5699,Z1967,Z1967⟩,⟨(R u113 Z2605 113),Z6719,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2962,Z7070,(R u1 Z38 1)⟩,⟨(R u109 Z663 109),Z3879,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1357 u92 92),(R (R Z5149 u78 78) u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2170,(R (R Z5839 u56 56) u120 120),Z2170,Z2170⟩⟩,⟨⟨Z190,Z3177,(R Z7363 u16 16),Z190⟩,⟨Z959,(R (R Z4606 u56 56) u120 120),Z959,Z959⟩,⟨Z1529,Z5346,Z1529,Z1529⟩,⟨(R u45 Z2305 45),Z6122,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z349,Z3460,Z7670,Z349⟩,⟨(R u86 Z1077 86),(R Z4892 u126 126),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1849,(R Z5588 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z3671,Z475,Z475⟩,⟨Z1206,(R (R Z5043 u56 56) u120 120),Z1206,Z1206⟩,⟨Z1989,(R Z5723 u126 126),Z1989,Z1989⟩,⟨Z2664,Z6781,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2997 u126 126),Z7159,(R u65 Z70 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4143 u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u28 Z1416 28),(R (R Z5176 u78 78) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2204,(R (R Z5870 u56 56) u120 120),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3277 64),Z7429,(R u65 Z232 65)⟩,⟨Z990,(R (R Z4720 u56 56) u120 120),Z990,Z990⟩,⟨(R u95 Z1614 95),(R Z5375 u96 96),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2324 109),Z6206,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3505,Z7788,(R Z375 u16 16)⟩,⟨(R u86 Z1135 86),(R Z4918 u78 78),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1879,(R (R Z5628 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2522,Z6510,Z2522,Z2522⟩⟩,⟨⟨Z509,Z3721,Z509,Z509⟩,⟨Z1275,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1275,Z1275⟩,⟨Z2022,(R Z5753 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u28 Z3061 28),Z7209,(R u65 Z128 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4383 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u28 Z1432 28),(R Z5248 u96 96),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2233 107),Z5982,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u86 Z283 86),Z3343,Z7503,(R u86 Z283 86)⟩,⟨(R u28 Z1006 28),(R (R Z4780 u56 56) u120 120),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5408 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6278 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z392,Z3553,Z392,Z392⟩,⟨Z1152,(R (R Z4975 u56 56) u120 120),Z1152,Z1152⟩,⟨(R u109 Z1930 109),Z5658,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2554 113),Z6634,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3767,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1309 28),(R Z5107 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2051,(R (R (R Z5770 u56 56) u96 96) u120 120),Z2051,Z2051⟩,⟨(R u86 Z2779 86),Z6892,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u49 Z2902 49),Z6990,(R u65 Z25 65)⟩,⟨(R Z614 u92 92),Z3843,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1339,(R Z5132 u78 78),Z1339,Z1339⟩,⟨(R Z2098 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z176,(R u109 Z3145 109),(R Z7315 u16 16),Z176⟩,⟨(R u86 Z922 86),(R Z4566 u96 96),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u95 Z1503 95),Z5304,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2270 107),Z6066,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z332,Z3417,Z7602,Z332⟩,⟨Z1042,(R Z4863 u96 96),Z1042,Z1042⟩,⟨Z1784,(R (R Z5562 u56 56) u120 120),Z1784,Z1784⟩,⟨(R Z2486 u128 128),Z6368,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z3620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u95 Z1185 95),(R Z5014 u96 96),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1973,(R Z5705 u126 126),Z1973,Z1973⟩,⟨(R u113 Z2616 113),Z6736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2971,Z7086,(R u1 Z42 1)⟩,⟨Z677,Z3885,Z677,Z677⟩,⟨(R u28 Z1363 28),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2175,(R (R Z5849 u56 56) u120 120),Z2175,Z2175⟩⟩,⟨⟨Z194,(R Z3237 u31 31),(R Z7367 u16 16),Z194⟩,⟨Z969,(R (R Z4658 u56 56) u120 120),Z969,Z969⟩,⟨Z1538,Z5352,Z1538,Z1538⟩,⟨(R u45 Z2309 45),Z6142,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z353,Z3465,Z7716,Z353⟩,⟨(R u86 Z1122 86),(R (R Z4900 u56 56) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1856,(R Z5598 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2509 113),Z6450,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z484,Z3680,Z484,Z484⟩,⟨(R Z1222 u22 22),(R (R Z5051 u56 56) u120 120),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1993,(R Z5730 u126 126),Z1993,Z1993⟩,⟨Z2674,Z6788,Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u43 Z3018 43),(R Z7176 u16 16),(R u1 Z91 1)⟩,⟨(R u95 Z753 95),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u28 Z1420 28),(R (R Z5185 u78 78) u126 126),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2216 43),Z5895,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z244,Z3318,Z7438,Z244⟩,⟨(R u28 Z994 28),Z4743,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u95 Z1618 95),(R (R Z5380 u96 96) u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 Z2328 109),Z6222,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z380,Z3521,Z380,Z380⟩,⟨(R u86 Z1139 86),Z4934,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1884,Z5640,Z1884,Z1884⟩,⟨(R u49 Z2526 49),Z6526,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3735,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1281,(R Z5076 u78 78),Z1281,Z1281⟩,⟨Z2029,(R (R (R Z5757 u56 56) u96 96) u120 120),Z2029,Z2029⟩,⟨(R u113 Z2718 113),Z6852,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨Z148,(R u28 Z3068 28),Z7239,Z148⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4430 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u28 Z1436 28),(R (R Z5264 u56 56) u120 120),(R u28 Z1436 28),(R u28 Z1436 28)⟩,⟨(R u107 Z2237 107),Z5996,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u86 Z292 86),Z3353,Z7533,(R u86 Z292 86)⟩,⟨Z1016,(R (R Z4795 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1742,(R Z5415 u126 126),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z396,Z3560,Z396,Z396⟩,⟨Z1160,(R (R Z4987 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1943,(R Z5664 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z559,Z3794,Z559,Z559⟩,⟨Z1313,(R Z5112 u78 78),Z1313,Z1313⟩,⟨Z2058,(R (R (R Z5775 u56 56) u96 96) u120 120),Z2058,Z2058⟩,⟨Z2807,Z6906,Z2807,Z2807⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2828,Z6935,(R u1 Z8 1)⟩,⟨(R u28 Z581 28),Z3811,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u28 Z1318 28),(R Z5119 u78 78),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2076,(R Z5780 u96 96),Z2076,Z2076⟩⟩,⟨⟨Z161,(R (R Z3100 u92 92) u128 128),Z7261,Z161⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4474 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1474,(R Z5272 u96 96),Z1474,Z1474⟩,⟨Z2242,Z6008,Z2242,Z2242⟩⟩,⟨⟨Z308,Z3375,Z7546,Z308⟩,⟨Z1025,(R Z4824 u126 126),Z1025,Z1025⟩,⟨Z1755,(R Z5519 u126 126),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6322,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z401,Z3589,Z401,Z401⟩,⟨(R Z1173 u31 31),Z4999,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1956,(R (R Z5676 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u49 Z2587 49),Z6678,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2937 113),Z7006,(R u65 Z30 65)⟩,⟨(R u45 Z622 45),Z3866,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1350,(R (R Z5138 u78 78) u96 96),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5824 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z182,(R u64 Z3160 64),(R Z7323 u16 16),Z182⟩,⟨(R u86 Z928 86),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1517,(R Z5312 u126 126),Z1517,Z1517⟩,⟨(R u107 Z2275 107),Z6090,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z340,Z3439,Z7653,Z340⟩,⟨(R Z1065 u22 22),(R (R Z4872 u56 56) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z5577 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2494 49),Z6390,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨Z1190,(R (R Z5019 u96 96) u126 126),Z1190,Z1190⟩,⟨Z1982,(R Z5711 u96 96),Z1982,Z1982⟩,⟨(R Z2650 u56 56),Z6755,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2987,Z7114,(R u65 Z63 65)⟩,⟨(R Z693 u16 16),(R Z4050 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u95 Z1399 95),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨Z2197,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2197,Z2197⟩⟩,⟨⟨(R u1 Z206 1),(R u64 Z3265 64),Z7402,(R u1 Z206 1)⟩,⟨Z982,(R (R Z4694 u56 56) u120 120),Z982,Z982⟩,⟨(R u86 Z1550 86),Z5360,(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u109 Z2315 109),(R Z6170 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z360,Z3493,Z7779,Z360⟩,⟨(R u86 Z1127 86),(R Z4909 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1866,(R Z5611 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2514 113),Z6470,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z499,Z3707,Z499,Z499⟩,⟨(R u86 Z1228 86),(R Z5061 u78 78),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2000,Z5744,Z2000,Z2000⟩,⟨(R Z2680 u120 120),Z6809,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z3037 107),(R Z7186 u16 16),(R u65 Z115 65)⟩,⟨(R u95 Z767 95),(R (R Z4238 u56 56) u120 120),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u28 Z1425 28),(R (R Z5192 u78 78) u126 126),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u43 Z2224 43),Z5956,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z262,Z3324,Z7455,Z262⟩,⟨Z999,(R Z4754 u78 78),Z999,Z999⟩,⟨(R (R u95 Z1623 95) u96 96),(R (R Z5393 u56 56) u120 120),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨(R u45 Z2334 45),(R Z6246 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z385,Z3543,Z385,Z385⟩,⟨(R u86 Z1144 86),(R Z4942 u96 96),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1889,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2531 49),Z6586,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3758,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1301,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1301,Z1301⟩,⟨Z2043,(R Z5763 u96 96),Z2043,Z2043⟩,⟨Z2731,Z6869,Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2833,Z6953,(R u1 Z18 1)⟩,⟨Z596,Z3817,Z596,Z596⟩,⟨(R u28 Z1322 28),(R (R Z5125 u78 78) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2082,(R (R (R Z5785 u56 56) u96 96) u120 120),Z2082,Z2082⟩⟩,⟨⟨Z165,(R (R Z3104 u92 92) u128 128),(R Z7296 u16 16),Z165⟩,⟨(R Z904 u22 22),(R (R Z4500 u56 56) u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1489 u31 31),(R Z5276 u96 96),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u43 Z2246 43),Z6022,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z320,Z3382,Z7569,Z320⟩,⟨Z1034,(R (R Z4845 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1774,(R Z5542 u96 96),Z1774,Z1774⟩,⟨(R Z2457 u16 16),Z6334,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z406,Z3598,Z406,Z406⟩,⟨Z1178,Z5004,Z1178,Z1178⟩,⟨Z1964,(R (R Z5689 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2602 113),Z6702,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z35,Z2953,(R Z7057 u16 16),Z35⟩,⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1354 u92 92),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z187,(R u64 Z3171 64),(R Z7338 u16 16),Z187⟩,⟨Z956,(R Z4580 u96 96),Z956,Z956⟩,⟨Z1523,Z5341,Z1523,Z1523⟩,⟨(R u45 Z2299 45),Z6110,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z346,Z3455,Z7657,Z346⟩,⟨(R u86 Z1071 86),(R (R Z4885 u56 56) u120 120),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1837,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2499 49),Z6414,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z470,Z3654,Z470,Z470⟩,⟨(R u95 Z1194 95),(R (R Z5032 u56 56) u120 120),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1986,(R (R Z5715 u96 96) u126 126),Z1986,Z1986⟩,⟨(R Z2654 u56 56),(R Z6770 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2994 u126 126),Z7140,(R u65 Z67 65)⟩,⟨(R Z697 u16 16),(R (R Z4108 u56 56) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5170 u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,(R (R Z5865 u56 56) u120 120),Z2201,Z2201⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3271 64),Z7421,(R u65 Z226 65)⟩,⟨Z986,(R (R (R Z4714 u56 56) u120 120) u126 126),Z986,Z986⟩,⟨(R u95 Z1611 95),Z5370,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2321 109),Z6186,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z369,Z3500,Z7784,Z369⟩,⟨(R u86 Z1132 86),(R Z4915 u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1875,(R (R Z5615 u96 96) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2518 113),Z6486,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3715,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5066 u78 78),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2018,(R (R Z5749 u56 56) u120 120),Z2018,Z2018⟩,⟨(R u49 Z2693 49),Z6824,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u107 Z3045 107),Z7198,(R u65 Z125 65)⟩,⟨Z812,(R Z4306 u126 126),Z812,Z812⟩,⟨(R u28 Z1429 28),(R (R Z5231 u56 56) u120 120),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2229 107),Z5970,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z273 u22 22),Z3328,Z7459,(R Z273 u22 22)⟩,⟨(R u28 Z1003 28),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u64 Z1640 64),(R Z5401 u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 Z2338 45),(R Z6270 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z389,Z3548,Z389,Z389⟩,⟨Z1148,Z4949,Z1148,Z1148⟩,⟨(R u109 Z1918 109),Z5654,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),Z6594,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3763,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1306,(R Z5103 u78 78),Z1306,Z1306⟩,⟨Z2048,(R Z5767 u96 96),Z2048,Z2048⟩,⟨(R Z2759 u22 22),Z6881,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2837 u120 120),Z6976,(R u65 Z22 65)⟩,⟨Z609,Z3825,Z609,Z609⟩,⟨Z1326,(R Z5129 u78 78),Z1326,Z1326⟩,⟨Z2090,(R (R Z5798 u56 56) u120 120),Z2090,Z2090⟩⟩,⟨⟨Z173,(R u45 Z3121 45),(R Z7308 u16 16),Z173⟩,⟨(R Z908 u22 22),(R (R Z4540 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u95 Z1495 95),(R (R Z5299 u56 56) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u43 Z2251 43),Z6050,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z329,Z3399,Z7599,Z329⟩,⟨(R Z1039 u92 92),(R Z4859 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1780,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1780,Z1780⟩,⟨Z2483,Z6354,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z420 1),Z3603,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u95 Z1182 95),(R Z5010 u126 126),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1969,(R (R Z5702 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2965,Z7071,(R u1 Z39 1)⟩,⟨(R u109 Z664 109),Z3880,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1359 u92 92),(R (R Z5150 u78 78) u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2172,(R (R Z5843 u56 56) u120 120),Z2172,Z2172⟩⟩,⟨⟨Z191,Z3183,(R Z7364 u16 16),Z191⟩,⟨Z960,(R (R Z4634 u56 56) u120 120),Z960,Z960⟩,⟨Z1531,(R (R Z5348 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u45 Z2306 45),Z6126,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z350,Z3462,Z7674,Z350⟩,⟨(R u86 Z1078 86),(R (R Z4894 u56 56) u120 120),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1850,(R (R Z5594 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z478,Z3672,Z478,Z478⟩,⟨Z1207,Z5044,Z1207,Z1207⟩,⟨Z1990,Z5726,Z1990,Z1990⟩,⟨Z2668,Z6782,Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2998 u126 126),(R Z7173 u16 16),(R u65 Z71 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4150 u78 78) u96 96),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u28 Z1417 28),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2205,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2205,Z2205⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3280 64),Z7432,(R u65 Z233 65)⟩,⟨(R u28 Z991 28),(R Z4730 u126 126),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u95 Z1615 95),(R Z5376 u96 96),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 Z2325 109),Z6210,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3506,Z7791,(R Z377 u16 16)⟩,⟨(R u86 Z1136 86),(R (R Z4919 u78 78) u126 126),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1880,(R Z5630 u126 126),Z1880,Z1880⟩,⟨(R u49 Z2523 49),Z6514,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3722,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1276,(R (R Z5071 u78 78) u126 126),Z1276,Z1276⟩,⟨Z2025,(R Z5754 u96 96),Z2025,Z2025⟩,⟨(R u113 Z2712 113),Z6849,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3063 64),Z7227,(R u65 Z130 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4406 u56 56) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u28 Z1433 28),(R (R Z5254 u56 56) u120 120),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2234 107),Z5986,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u86 Z285 86),Z3345,Z7507,(R u86 Z285 86)⟩,⟨(R u28 Z1007 28),(R Z4789 u96 96),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5412 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6282 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z393,Z3555,Z393,Z393⟩,⟨Z1154,Z4979,Z1154,Z1154⟩,⟨(R u109 Z1931 109),(R (R Z5659 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2555 113),Z6638,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3769,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1310 28),(R Z5108 u78 78),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2053,(R Z5771 u96 96),Z2053,Z2053⟩,⟨(R (R Z2781 u120 120) u126 126),Z6895,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u49 Z2911 49),Z7002,(R u65 Z26 65)⟩,⟨(R Z615 u92 92),Z3845,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1340,(R Z5133 u78 78),Z1340,Z1340⟩,⟨(R Z2099 u120 120),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z177,(R u109 Z3147 109),(R Z7316 u16 16),Z177⟩,⟨Z923,(R Z4568 u96 96),Z923,Z923⟩,⟨(R u95 Z1504 95),(R (R Z5307 u56 56) u120 120),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u107 Z2271 107),Z6074,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z333,Z3420,Z7612,Z333⟩,⟨Z1057,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1057,Z1057⟩,⟨(R u43 Z1789 43),(R (R Z5568 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1186,(R Z5015 u96 96),Z1186,Z1186⟩,⟨Z1975,(R Z5707 u126 126),Z1975,Z1975⟩,⟨(R u113 Z2617 113),Z6739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2972,Z7098,(R u1 Z43 1)⟩,⟨Z679,(R Z3980 u78 78),Z679,Z679⟩,⟨(R u28 Z1364 28),(R (R Z5154 u78 78) u96 96),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2176,(R Z5850 u126 126),Z2176,Z2176⟩⟩,⟨⟨(R u1 Z195 1),(R u95 Z3250 95),(R Z7368 u16 16),(R u1 Z195 1)⟩,⟨Z970,(R (R Z4660 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1540 u22 22),(R Z5353 u96 96),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u45 Z2310 45),Z6150,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z354,Z3467,Z7730,Z354⟩,⟨(R u86 Z1123 86),(R Z4901 u126 126),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1858,Z5600,Z1858,Z1858⟩,⟨(R u113 Z2510 113),Z6458,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z485,Z3682,Z485,Z485⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R Z5052 u56 56) u120 120) u126 126),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1994,(R (R Z5734 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2675 u120 120),Z6794,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u107 Z3028 107),(R Z7177 u16 16),(R u1 Z99 1)⟩,⟨Z755,(R (R Z4182 u78 78) u126 126),Z755,Z755⟩,⟨(R u28 Z1421 28),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2217 43),Z5903,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z247,Z3320,Z7440,Z247⟩,⟨Z995,(R (R Z4747 u56 56) u120 120),Z995,Z995⟩,⟨(R (R u95 Z1619 95) u96 96),(R (R Z5386 u56 56) u120 120),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨Z2329,Z6226,Z2329,Z2329⟩⟩,⟨⟨Z381,Z3522,Z381,Z381⟩,⟨(R u86 Z1140 86),Z4938,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1885,(R Z5641 u126 126),Z1885,Z1885⟩,⟨(R u49 Z2527 49),Z6574,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3737,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1283,(R Z5077 u78 78),Z1283,Z1283⟩,⟨Z2032,(R Z5758 u96 96),Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z154,(R u64 (R u28 Z3070 28) 64),Z7242,Z154⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4432 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u28 Z1437 28),Z5265,(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u107 Z2238 107),Z6002,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3357,Z7534,(R Z295 u78 78)⟩,⟨Z1018,(R Z4797 u126 126),Z1018,Z1018⟩,⟨Z1744,Z5416,Z1744,Z1744⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z397,Z3561,Z397,Z397⟩,⟨Z1161,Z4988,Z1161,Z1161⟩,⟨Z1949,(R Z5667 u96 96),Z1949,Z1949⟩,⟨Z2575,Z6662,Z2575,Z2575⟩⟩,⟨⟨Z565,Z3795,Z565,Z565⟩,⟨Z1314,(R (R Z5113 u78 78) u126 126),Z1314,Z1314⟩,⟨Z2060,(R Z5776 u96 96),Z2060,Z2060⟩,⟨(R Z2808 u56 56),Z6908,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43446 ok43446)
