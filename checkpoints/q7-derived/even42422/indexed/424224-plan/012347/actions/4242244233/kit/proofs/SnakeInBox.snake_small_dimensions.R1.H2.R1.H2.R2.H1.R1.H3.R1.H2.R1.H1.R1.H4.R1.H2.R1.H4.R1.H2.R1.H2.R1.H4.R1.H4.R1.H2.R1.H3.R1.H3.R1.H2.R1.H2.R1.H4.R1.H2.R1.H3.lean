import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s25827 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 14594741413912) (lf 3589) (lf 3589)) (node (lf 15966585310344) (lf 6556271619103774) (lf 15966585310344) (lf 15966585310344)) (node (lf 60661447) (lf 31730751544) (lf 60661447) (lf 60661447)) (node (lf 33873513) (lf 16791217694756) (lf 33873513) (lf 33873513))) (node (node (lf 13766479907972) (lf 13770118172736) (lf 13766479907972) (lf 13766479907972)) (node (lf 15450533427) (lf 7049678807921704) (lf 15450533427) (lf 15450533427)) (node (lf 41551) (lf 16241454536712) (lf 41551) (lf 41551)) (node (lf 6777925770114281528) (lf 16790399774762) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 28635902613) (lf 8948808133663768) (lf 28635902613) (lf 28635902613)) (node (lf 16255315497) (lf 7050092735397940) (lf 16255315497) (lf 16255315497)) (node (lf 128667) (lf 12117481640972) (lf 128667) (lf 128667)) (node (lf 67501761) (lf 8599305972654142) (lf 67501761) (lf 67501761))) (node (node (lf 20003) (lf 13217510218780) (lf 20003) (lf 20003)) (node (lf 8471211551) (lf 8953901428043860) (lf 8471211551) (lf 8471211551)) (node (lf 62770887) (lf 16791211927566) (lf 62770887) (lf 62770887)) (lf 210255))) (node (node (node (lf 83603) (lf 26894700572) (lf 83603) (lf 83603)) (node (lf 28595725) (lf 8738252460682270) (lf 28595725) (lf 28595725)) (node (lf 31325523593) (lf 12113454045192) (lf 31325523593) (lf 31325523593)) (node (lf 8813030826419378) (lf 8600951750447140) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 37033092) (lf 17070130262094) (lf 37033092) (lf 37033092)) (node (lf 7664330277) (lf 8883526777761832) (lf 7664330277) (lf 7664330277)) (node (lf 16796599297220) (lf 8599298724896776) (lf 16796599297220) (lf 16796599297220)) (node (lf 66975467) (lf 9023439901874218) (lf 66975467) (lf 66975467))) (node (node (lf 48049811) (lf 8879264022688792) (lf 48049811) (lf 48049811)) (node (lf 16545331) (lf 8738530559816758) (lf 16545331) (lf 16545331)) (node (lf 58947) (lf 16241455585292) (lf 58947) (lf 58947)) (node (lf 206089) (lf 8601373194116200) (lf 206089) (lf 206089))) (node (node (lf 15690632610948) (lf 12806265531420) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954184863) (lf 14525347691532) (lf 25954184863) (lf 25954184863)) (node (lf 31332864681) (lf 9023985899595790) (lf 31332864681) (lf 31332864681)) (lf 197987))) (node (node (node (lf 39131781) (lf 14182426123294) (lf 39131781) (lf 39131781)) (node (lf 10633247847109646) (lf 8739489411272734) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 62235339) (lf 8383657005292552) (lf 62235339) (lf 62235339)) (node (lf 33484548789) (lf 8315766188303398) (lf 33484548789) (lf 33484548789))) (node (node (lf 14179607584394) (lf 14588952197144) (lf 14179607584394) (lf 14179607584394)) (node (lf 32930883221) (lf 6768204634420270) (lf 32930883221) (lf 32930883221)) (node (lf 126675) (lf 6694807669316620) (lf 126675) (lf 126675)) (node (lf 34426189036) (lf 16383198944336) (lf 34426189036) (lf 34426189036))) (node (node (lf 29031214216) (lf 8740313239693336) (lf 29031214216) (lf 29031214216)) (node (lf 17069621) (lf 8879680902955066) (lf 17069621) (lf 17069621)) (node (lf 100003) (lf 8386956077071372) (lf 100003) (lf 100003)) (lf 202023)) (node (node (lf 31052357287) (lf 14594320924700) (lf 31052357287) (lf 31052357287)) (node (lf 8950050334534814) (lf 28366161956) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62772939) (lf 8597238751192084) (lf 62772939) (lf 62772939)) (lf 207221))) (node (node (node (lf 43855495) (lf 17341510121524) (lf 43855495) (lf 43855495)) (node (lf 32128196267) (lf 6767379195386920) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485732934) (lf 8314937528044552) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65400551) (lf 23666913322) (lf 65400551) (lf 65400551))) (node (node (lf 40709779) (lf 6555858496933912) (lf 40709779) (lf 40709779)) (node (lf 25683650199) (lf 8950597792862254) (lf 25683650199) (lf 25683650199)) (node (lf 56994457) (lf 6696319497816076) (lf 56994457) (lf 56994457)) (node (lf 17626477223102) (lf 16243326221368) (lf 17626477223102) (lf 17626477223102))) (node (node (lf 25677344399) (lf 17338547059740) (lf 25677344399) (lf 25677344399)) (node (lf 64053) (lf 8880643780942912) (lf 64053) (lf 64053)) (node (lf 64346853) (lf 9023985631160332) (lf 64346853) (lf 64346853)) (lf 201017)) (node (node (lf 14103628297) (lf 17350626701340) (lf 14103628297) (lf 14103628297)) (node (lf 104131) (lf 14527771484202) (lf 104131) (lf 104131)) (node (lf 17074789935) (lf 8314941286140964) (lf 17074789935) (lf 17074789935)) (lf 211867)))) (node (node (node (node (lf 69253) (lf 21918923804) (lf 69253) (lf 69253)) (node (lf 5372024291182003210) (lf 7471065300229150) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102985) (lf 16383605267518) (lf 102985) (lf 102985)) (node (lf 33870417) (lf 14315683868708) (lf 33870417) (lf 33870417))) (node (node (lf 11279883) (lf 14594751899712) (lf 11279883) (lf 11279883)) (node (lf 25146780339) (lf 7261197358891048) (lf 25146780339) (lf 25146780339)) (node (lf 54894281) (lf 14311925772296) (lf 54894281) (lf 54894281)) (node (lf 17144231350488) (lf 8175853869497386) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14592728181394) (lf 8738114216421400) (lf 14592728181394) (lf 14592728181394)) (node (lf 16255314473) (lf 8879680097648692) (lf 16255314473) (lf 16255314473)) (node (lf 32815645) (lf 6907838048785420) (lf 32815645) (lf 32815645)) (node (lf 67498689) (lf 9023992342046782) (lf 67498689) (lf 67498689))) (node (node (lf 85667) (lf 17065815596060) (lf 85667) (lf 85667)) (node (lf 17062196767) (lf 28355620872) (lf 17062196767) (lf 17062196767)) (node (lf 8671741968485542) (lf 7331837491841038) (lf 8671741968485542) (lf 8671741968485542)) (lf 218447))) (node (node (node (lf 5509637) (lf 28505319452) (lf 5509637) (lf 5509637)) (node (lf 20630349563916) (lf 7260783699850270) (lf 20630349563916) (lf 20630349563916)) (node (lf 29180138121) (lf 7327988395808776) (lf 29180138121) (lf 29180138121)) (node (lf 16271059509) (lf 9023439096567844) (lf 16271059509) (lf 16271059509))) (node (node (lf 20733455) (lf 17483252431956) (lf 20733455) (lf 20733455)) (node (lf 13919765) (lf 6767792317556782) (lf 13919765) (lf 13919765)) (node (lf 16796195850388) (lf 8600947992350728) (lf 16796195850388) (lf 16796195850388)) (node (lf 8954181570909370) (lf 25547537464) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 6414433838244998) (lf 7472301445513240) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684698795) (lf 7472305472045110) (lf 25684698795) (lf 25684698795)) (node (lf 124645) (lf 13075507343372) (lf 124645) (lf 124645)) (node (lf 198933) (lf 9023998516062316) (lf 198933) (lf 198933))) (node (node (lf 7394316839) (lf 17066889341980) (lf 7394316839) (lf 7394316839)) (node (lf 34276212383) (lf 16795909023756) (lf 34276212383) (lf 34276212383)) (node (lf 16042568028328) (lf 7329776712829972) (lf 16042568028328) (lf 16042568028328)) (lf 207209))) (node (node (node (lf 51718789) (lf 17480961031198) (lf 51718789) (lf 51718789)) (node (lf 23802500751) (lf 8739901728136222) (lf 23802500751) (lf 23802500751)) (node (lf 62232205) (lf 5851894024521736) (lf 62232205) (lf 62232205)) (node (lf 8883537143515348) (lf 8386959566732326) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 7693) (lf 5921852599843864) (lf 7693) (lf 7693)) (node (lf 32796664980) (lf 8879266975478830) (lf 32796664980) (lf 32796664980)) (node (lf 126615) (lf 8383657542163468) (lf 126615) (lf 126615)) (node (lf 17347436095) (lf 16386420169832) (lf 17347436095) (lf 17347436095))) (node (node (lf 49102491) (lf 8953893374980120) (lf 49102491) (lf 49102491)) (node (lf 30261) (lf 7473268081597498) (lf 30261) (lf 30261)) (node (lf 27576901) (lf 8387368393934860) (lf 27576901) (lf 27576901)) (lf 199979)) (node (node (lf 8104385361822854) (lf 14183076237340) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 33343) (lf 16383598451748) (lf 33343) (lf 33343)) (node (lf 8812479994762410) (lf 7331838297147412) (lf 8812479994762410) (lf 8812479994762410)) (lf 214393))) (node (node (node (lf 10760713) (lf 14182432414774) (lf 10760713) (lf 10760713)) (node (lf 8386960926004390) (lf 6556685278144552) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105870991) (lf 6696731277808648) (lf 28105870991) (lf 28105870991)) (node (lf 66973415) (lf 15966585540650) (lf 66973415) (lf 66973415))) (node (node (lf 7121154581) (lf 7470652178059288) (lf 7121154581) (lf 7121154581)) (node (lf 16930540709030) (lf 8881053681887278) (lf 16930540709030) (lf 16930540709030)) (node (lf 65385161) (lf 8385169370662924) (lf 65385161) (lf 65385161)) (node (lf 17347443321) (lf 17618526308408) (lf 17347443321) (lf 17347443321))) (node (node (lf 25543126158) (lf 12529507520540) (lf 25543126158) (lf 25543126158)) (node (lf 97855) (lf 8951424842508352) (lf 97855) (lf 97855)) (node (lf 64342693) (lf 8314800894396430) (lf 64342693) (lf 64342693)) (lf 199997)) (node (node (lf 31317118629) (lf 6344753068134430) (lf 31317118629) (lf 31317118629)) (node (lf 11406619796866052) (lf 16795916888106) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 34288291535) (lf 11704337454116) (lf 34288291535) (lf 34288291535)) (lf 219519)))) (node (node (node (node (lf 99973) (lf 24201947164) (lf 99973) (lf 99973)) (node (lf 16105367754402) (lf 6767790170073118) (lf 16105367754402) (lf 16105367754402)) (node (lf 14114132549) (lf 16799283079276) (lf 14114132549) (lf 14114132549)) (node (lf 25305975672912) (lf 17614231334948) (lf 25305975672912) (lf 25305975672912))) (node (node (lf 53287563) (lf 17343530989632) (lf 53287563) (lf 53287563)) (node (lf 32664021683) (lf 7261747114709032) (lf 32664021683) (lf 32664021683)) (node (lf 108227) (lf 8175849306094600) (lf 108227) (lf 108227)) (node (lf 33356411) (lf 9020691122784298) (lf 33356411) (lf 33356411))) (node (node (lf 77335) (lf 7049401782529048) (lf 77335) (lf 77335)) (node (lf 16255308313) (lf 8880229853466676) (lf 16255308313) (lf 16255308313)) (node (lf 67219664) (lf 8385581687526412) (lf 67219664) (lf 67219664)) (node (lf 199939) (lf 8601230923323460) (lf 199939) (lf 199939))) (node (node (lf 13914661) (lf 12805997094940) (lf 13914661) (lf 13914661)) (node (lf 17062190623) (lf 15971274248200) (lf 17062190623) (lf 17062190623)) (node (lf 31773225) (lf 8599299530203150) (lf 31773225) (lf 31773225)) (lf 218453))) (node (node (node (lf 9705989) (lf 33874049052) (lf 9705989) (lf 9705989)) (node (lf 14910510631) (lf 8949633572697118) (lf 14910510631) (lf 14910510631)) (node (lf 8177095005538440) (lf 8594625800443912) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6705727163172169780) (lf 7330054006658086) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 27829018251) (lf 11565283686424) (lf 27829018251) (lf 27829018251)) (node (lf 14969365) (lf 8949223403317294) (lf 14969365) (lf 14969365)) (node (lf 60999) (lf 9023435338471432) (lf 60999) (lf 60999)) (node (lf 32828013) (lf 34405941304) (lf 32828013) (lf 32828013))) (node (node (lf 7656974857) (lf 7261744967225368) (lf 7656974857) (lf 7656974857)) (node (lf 25145726619) (lf 8740317266225206) (lf 25145726619) (lf 25145726619)) (node (lf 124647) (lf 16236615331852) (lf 124647) (lf 124647)) (lf 211225)) (node (node (lf 5299825683971458054) (lf 13768878748700) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25684696735) (lf 14525348215822) (lf 25684696735) (lf 25684696735)) (node (lf 29153899) (lf 11702189970452) (lf 29153899) (lf 29153899)) (lf 213361))) (node (node (node (lf 10231303) (lf 13426113413166) (lf 10231303) (lf 10231303)) (node (lf 32124526247) (lf 8881051534403614) (lf 32124526247) (lf 32124526247)) (node (lf 62229133) (lf 7329637663262728) (lf 62229133) (lf 62229133)) (node (lf 8883330578753716) (lf 8317827772620838) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 6665) (lf 7047752515075096) (lf 6665) (lf 6665)) (node (lf 93751) (lf 7472304398303278) (lf 93751) (lf 93751)) (node (lf 31765077) (lf 8172963624921100) (lf 31765077) (lf 31765077)) (node (lf 6886012573489609790) (lf 17623907631212) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 7612941) (lf 12390725860380) (lf 7612941) (lf 7612941)) (node (lf 64059) (lf 8883529193680954) (lf 64059) (lf 64059)) (node (lf 28625445) (lf 8317824282959884) (lf 28625445) (lf 28625445)) (lf 216367)) (node (node (lf 7661178405) (lf 17481623703580) (lf 7661178405) (lf 7661178405)) (node (lf 50691248) (lf 28363485222) (lf 50691248) (lf 50691248)) (node (lf 66444005) (lf 9023436949084180) (lf 66444005) (lf 66444005)) (lf 221561))) (node (node (node (lf 22722974343) (lf 13219146793018) (lf 22722974343) (lf 22722974343)) (node (lf 25950510761) (lf 7471478959269928) (lf 25950510761) (lf 25950510761)) (node (lf 16383207118022) (lf 8315212405953544) (lf 16383207118022) (lf 16383207118022)) (node (lf 127609) (lf 12254898578474) (lf 127609) (lf 127609))) (node (node (lf 4973805503337735172) (lf 6415533324393496) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8668436843023510) (lf 6767930561817652) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42571) (lf 6696456936770572) (lf 42571) (lf 42571)) (node (lf 33881665) (lf 17623358165048) (lf 33881665) (lf 33881665))) (node (node (lf 15897) (lf 14178781253660) (lf 15897) (lf 15897)) (node (lf 17062723131) (lf 8880644854684744) (lf 17062723131) (lf 17062723131)) (node (lf 29151847) (lf 12117482165262) (lf 29151847) (lf 29151847)) (lf 222127)) (node (node (lf 23800924809) (lf 7048440515153950) (lf 23800924809) (lf 23800924809)) (node (lf 60140229) (lf 28371411012) (lf 60140229) (lf 60140229)) (node (lf 17486886587598) (lf 8315216164049956) (lf 17486886587598) (lf 17486886587598)) (lf 13423691717656)))) (node (node (node (node (lf 99975) (lf 26221245468) (lf 99975) (lf 99975)) (node (lf 22053) (lf 8878852511131678) (lf 22053) (lf 22053)) (node (lf 5912387943877872648) (lf 5216926054750216) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65923827) (lf 8177090014781476) (lf 65923827) (lf 65923827))) (node (node (lf 53302923) (lf 14595423774792) (lf 53302923) (lf 53302923)) (node (lf 8527424074368146) (lf 8739903070313512) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15725791765) (lf 8387367857063944) (lf 15725791765) (lf 15725791765)) (node (lf 66451187) (lf 8600952555753514) (lf 66451187) (lf 66451187))) (node (node (lf 41759383) (lf 6768201681630232) (lf 41759383) (lf 41759383)) (node (lf 5624718383880622104) (lf 8883528388374580) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 52837) (lf 13080359631884) (lf 52837) (lf 52837)) (node (lf 207763) (lf 9023170124238928) (lf 207763) (lf 207763))) (node (node (lf 30780246661) (lf 14592710305820) (lf 30780246661) (lf 30780246661)) (node (lf 25954186927) (lf 14521858017292) (lf 25954186927) (lf 25954186927)) (node (lf 33481412297) (lf 9023161265868814) (lf 33481412297) (lf 33481412297)) (lf 217431))) (node (node (node (lf 37032581) (lf 13425303909406) (lf 37032581) (lf 37032581)) (node (lf 8468057615) (lf 8738939655454750) (lf 8468057615) (lf 8468057615)) (node (lf 104011) (lf 6694807132445704) (lf 104011) (lf 104011)) (node (lf 34021435061) (lf 9018903879504934) (lf 34021435061) (lf 34021435061))) (node (node (lf 27829026447) (lf 12802238986264) (lf 27829026447) (lf 27829026447)) (node (lf 30698021) (lf 7260510969424942) (lf 30698021) (lf 30698021)) (node (lf 111303) (lf 5850382732893196) (lf 111303) (lf 111303)) (node (lf 34023009005) (lf 16244149377092) (lf 34023009005) (lf 34023009005))) (node (node (lf 20574709896) (lf 8950594840072216) (lf 20574709896) (lf 20574709896)) (node (lf 17205419664538) (lf 7050093540704314) (lf 17205419664538) (lf 17205419664538)) (node (lf 120515) (lf 6909212438330380) (lf 120515) (lf 120515)) (lf 204069)) (node (node (lf 31050257063) (lf 17342305170460) (lf 31050257063) (lf 31050257063)) (node (lf 34275684015) (lf 28358766612) (lf 34275684015) (lf 34275684015)) (node (lf 65919723) (lf 15966579773460) (lf 65919723) (lf 65919723)) (lf 219505))) (node (node (node (lf 52236935) (lf 12806024623156) (lf 52236935) (lf 52236935)) (node (lf 25681548967) (lf 8954169058195486) (lf 25681548967) (lf 25681548967)) (node (lf 31728437388) (lf 12116943719432) (lf 31728437388) (lf 31728437388)) (node (lf 31780407) (lf 8390120662685734) (lf 31780407) (lf 31780407))) (node (node (lf 13380115) (lf 8947708622027800) (lf 13380115) (lf 13380115)) (node (lf 8470160935) (lf 7261747920015406) (lf 8470160935) (lf 8470160935)) (node (lf 31765017) (lf 5992632050796556) (lf 31765017) (lf 31765017)) (node (lf 34560925375) (lf 16791473516594) (lf 34560925375) (lf 34560925375))) (node (node (lf 81439) (lf 13765120637980) (lf 81439) (lf 81439)) (node (lf 32801333) (lf 8880231464079424) (lf 32801333) (lf 32801333)) (node (lf 62247653) (lf 9023160997433356) (lf 62247653) (lf 62247653)) (lf 202035)) (node (node (lf 14107824679) (lf 17482429013020) (lf 14107824679) (lf 14107824679)) (node (lf 67207856) (lf 14523744937002) (lf 67207856) (lf 67207856)) (node (lf 29152815) (lf 12116951059492) (lf 29152815) (lf 29152815)) (lf 212349))) (node (node (node (lf 27022135941) (lf 17068651507770) (lf 27022135941) (lf 27022135941)) (node (lf 25816292520) (lf 6767928951204904) (lf 25816292520) (lf 25816292520)) (node (lf 16383071587470) (lf 23658000392) (lf 16383071587470) (lf 16383071587470)) (node (lf 17345860153) (lf 14316489175082) (lf 17345860153) (lf 17345860153))) (node (node (lf 24333593235) (lf 7259958260816920) (lf 24333593235) (lf 24333593235)) (node (lf 16255315509) (lf 8949361647578164) (lf 16255315509) (lf 16255315509)) (node (lf 128723) (lf 8314938064915468) (lf 128723) (lf 128723)) (node (lf 33878593) (lf 8317006360119358) (lf 33878593) (lf 33878593))) (node (node (lf 17054233) (lf 17477328719900) (lf 17054233) (lf 17054233)) (node (lf 8740691487) (lf 8954174695340104) (lf 8740691487) (lf 8740691487)) (node (lf 64869095) (lf 8385581955961870) (lf 64869095) (lf 64869095)) (lf 209221)) (node (node (lf 12117354301576) (lf 8878027877404702) (lf 12117354301576) (lf 12117354301576)) (node (lf 20746823) (lf 32804528244) (lf 20746823) (lf 20746823)) (node (lf 17486885526702) (lf 13492682786852) (lf 17486885526702) (lf 17486885526702)) (lf 13216056901656))))) (node (node (node (node (node (lf 5639) (lf 17068642594840) (lf 5639) (lf 5639)) (node (lf 15966585309320) (lf 6767377853209630) (lf 15966585309320) (lf 15966585309320)) (node (lf 54365831) (lf 31999188024) (lf 54365831) (lf 54365831)) (node (lf 29151825) (lf 17615851421732) (lf 29151825) (lf 29151825))) (node (node (lf 13766483841670) (lf 14182002492992) (lf 13766483841670) (lf 13766483841670)) (node (lf 5514450355327091730) (lf 8738528680768552) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 41545) (lf 16378893491208) (lf 41545) (lf 41545)) (node (lf 34559355625) (lf 17615036641322) (lf 34559355625) (lf 34559355625))) (node (node (lf 28635900549) (lf 6556683130660888) (lf 28635900549) (lf 28635900549)) (node (lf 16255315481) (lf 7261198969503796) (lf 16255315481) (lf 16255315481)) (node (lf 33609585818) (lf 6274519346467852) (lf 33609585818) (lf 33609585818)) (node (lf 67500793) (lf 8319480261300286) (lf 67500793) (lf 67500793))) (node (node (lf 22051) (lf 13767268129820) (lf 22051) (lf 22051)) (node (lf 17062196791) (lf 14519709476872) (lf 17062196791) (lf 17062196791)) (node (lf 62770855) (lf 17615845654542) (lf 62770855) (lf 62770855)) (lf 213327))) (node (node (node (lf 99987) (lf 27691621404) (lf 99987) (lf 99987)) (node (lf 18957) (lf 8878989950086174) (lf 18957) (lf 18957)) (node (lf 28104297097) (lf 9638995040264) (lf 28104297097) (lf 28104297097)) (node (lf 125557) (lf 9023164218658852) (lf 125557) (lf 125557))) (node (node (lf 73231) (lf 17345008171086) (lf 73231) (lf 73231)) (node (lf 7664330261) (lf 8953895522463784) (lf 7664330261) (lf 7664330261)) (node (lf 14872050501780) (lf 9021511193108488) (lf 14872050501780) (lf 14872050501780)) (node (lf 66975419) (lf 9023989657692202) (lf 66975419) (lf 66975419))) (node (node (lf 41758343) (lf 8949632767390744) (lf 41758343) (lf 41758343)) (node (lf 16545323) (lf 8949636793922614) (lf 16545323) (lf 16545323)) (node (lf 6381115388755739682) (lf 16378894539788) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208137) (lf 9023585662327912) (lf 208137) (lf 208137))) (node (node (lf 8034428933981316) (lf 13218583964700) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34276212407) (lf 14526153000972) (lf 34276212407) (lf 34276212407)) (node (lf 33481396905) (lf 6274108103346196) (lf 33481396905) (lf 33481396905)) (lf 199017))) (node (node (node (lf 43326085) (lf 14594742986782) (lf 43326085) (lf 43326085)) (node (lf 10633247847107598) (lf 8880226900676638) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 54892173) (lf 5991532002289672) (lf 54892173) (lf 54892173)) (node (lf 34021427893) (lf 14315952304166) (lf 34021427893) (lf 34021427893))) (node (node (lf 14179607584390) (lf 17062862796824) (lf 14179607584390) (lf 14179607584390)) (node (lf 32930876053) (lf 7049679613228078) (lf 32930876053) (lf 32930876053)) (node (lf 108183) (lf 6905913903422476) (lf 108183) (lf 108183)) (node (lf 34022746348) (lf 16795515807824) (lf 34022746348) (lf 34022746348))) (node (node (lf 29031213192) (lf 8881050729097240) (lf 29031213192) (lf 29031213192)) (node (lf 33339) (lf 8950049647657018) (lf 33339) (lf 33339)) (node (lf 8530729332999330) (lf 8598062311177228) (lf 8530729332999330) (lf 8530729332999330)) (lf 204071)) (node (node (lf 31052353159) (lf 17068231524380) (lf 31052353159) (lf 31052353159)) (node (lf 8950050333482142) (lf 14525353983012) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62772907) (lf 16237689073684) (lf 62772907) (lf 62772907)) (lf 203659))) (node (node (node (lf 52252295) (lf 13425310200886) (lf 52252295) (lf 52252295)) (node (lf 32123999887) (lf 7048854174194728) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732878) (lf 12117480592392) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65400503) (lf 13080367496234) (lf 65400503) (lf 65400503))) (node (node (lf 47003283) (lf 6766964731039768) (lf 47003283) (lf 47003283)) (node (lf 24608853655) (lf 8739903875619886) (lf 24608853655) (lf 24608853655)) (node (lf 111305) (lf 7329638200133644) (lf 111305) (lf 111305)) (node (lf 17626476174526) (lf 16380765699128) (lf 17626476174526) (lf 17626476174526))) (node (node (lf 21381065870) (lf 17475986537500) (lf 21381065870) (lf 21381065870)) (node (lf 32795165) (lf 8951012525644864) (lf 32795165) (lf 32795165)) (node (lf 62245573) (lf 12114529363982) (lf 62245573) (lf 62245573)) (lf 205113)) (node (node (lf 14107824649) (lf 17488066179100) (lf 14107824649) (lf 14107824649)) (node (lf 100933) (lf 15971283161130) (lf 100933) (lf 100933)) (node (lf 34288293583) (lf 8385310030842916) (lf 34288293583) (lf 34288293583)) (lf 213375)))) (node (node (node (node (lf 71301) (lf 26213891100) (lf 71301) (lf 71301)) (node (lf 25144678027) (lf 8737702704864286) (lf 25144678027) (lf 25144678027)) (node (lf 14112034373) (lf 16246167885892) (lf 14112034373) (lf 14112034373)) (node (lf 25303559753808) (lf 15964957601828) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 37558923) (lf 17068242825280) (lf 37558923) (lf 37558923)) (node (lf 24609384083) (lf 8738940997632040) (lf 24609384083) (lf 24609384083)) (node (lf 107209) (lf 15961199505416) (lf 107209) (lf 107209)) (node (lf 17625670865112) (lf 8316591358901290) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 7471476828873860) (lf 8878851705825304) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16255314457) (lf 8950048842350644) (lf 16255314457) (lf 16255314457)) (node (lf 48719) (lf 7330050516997132) (lf 48719) (lf 48719)) (node (lf 17695063011520) (lf 8317831799152708) (lf 17695063011520) (lf 17695063011520))) (node (node (lf 87715) (lf 17340694551580) (lf 87715) (lf 87715)) (node (lf 8470158879) (lf 14525346642952) (lf 8470158879) (lf 8470158879)) (node (lf 119401) (lf 8177087061991438) (lf 119401) (lf 119401)) (lf 221519))) (node (node (node (lf 9703941) (lf 33328787484) (lf 9703941) (lf 9703941)) (node (lf 89647) (lf 7471889933956126) (lf 89647) (lf 89647)) (node (lf 31327621769) (lf 8172413332232200) (lf 31327621769) (lf 31327621769)) (node (lf 16807930421) (lf 9023988852385828) (lf 16807930421) (lf 16807930421))) (node (node (lf 10615537167) (lf 17350645315704) (lf 10615537167) (lf 10615537167)) (node (lf 30698035) (lf 7049267296364590) (lf 30698035) (lf 30698035)) (node (lf 48729) (lf 9023160460562440) (lf 48729) (lf 48729)) (node (lf 129661) (lf 31184703544) (lf 129661) (lf 129661))) (node (node (lf 78361) (lf 8738938850148376) (lf 78361) (lf 78361)) (node (lf 25684698779) (lf 8738942876680246) (lf 25684698779) (lf 25684698779)) (node (lf 117443) (lf 13487825776652) (lf 117443) (lf 117443)) (node (lf 199957) (lf 9023998784497774) (lf 199957) (lf 199957))) (node (node (lf 5298136284355380230) (lf 17341768297500) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684700847) (lf 17620542750732) (lf 25684700847) (lf 25684700847)) (node (lf 17073763356840) (lf 8174201649253396) (lf 17073763356840) (lf 17073763356840)) (lf 209257))) (node (node (node (lf 51726981) (lf 13216730873896) (lf 51726981) (lf 51726981)) (node (lf 32124526251) (lf 8880639217540126) (lf 32124526251) (lf 32124526251)) (node (lf 62235333) (lf 5992631513925640) (lf 62235333) (lf 62235333)) (node (lf 8883537143515316) (lf 7331840713066534) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 7689) (lf 6132958833949720) (lf 7689) (lf 7689)) (node (lf 16791892478100) (lf 8949635720180782) (lf 16791892478100) (lf 16791892478100)) (node (lf 16934037458070) (lf 9016976244481036) (lf 16934037458070) (lf 16934037458070)) (node (lf 6886012574028586078) (lf 17623370760296) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 49100435) (lf 8954168252889112) (lf 49100435) (lf 49100435)) (node (lf 15493661) (lf 8740317803096122) (lf 15493661) (lf 15493661)) (node (lf 27576869) (lf 8598474628040716) (lf 27576869) (lf 27576869)) (lf 203051)) (node (node (lf 8104935117636742) (lf 14595394670620) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17071673) (lf 17620549042212) (lf 17071673) (lf 17071673)) (node (lf 121453) (lf 8177087867297812) (lf 121453) (lf 121453)) (lf 215971))) (node (node (node (lf 19149321) (lf 14594749278262) (lf 19149321) (lf 19149321)) (node (lf 8385998717799566) (lf 6767791512250408) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132931215) (lf 6907837511914504) (lf 32132931215) (lf 32132931215)) (node (lf 66973367) (lf 16241463449642) (lf 66973367) (lf 66973367))) (node (node (lf 11416121877) (lf 8737289582694424) (lf 11416121877) (lf 11416121877)) (node (lf 16930540709014) (lf 8883527583068206) (lf 16930540709014) (lf 16930540709014)) (node (lf 56988313) (lf 9018488072980492) (lf 56988313) (lf 56988313)) (node (lf 33881725) (lf 15970863194168) (lf 33881725) (lf 33881725))) (node (node (lf 13078081645710) (lf 12804386476060) (lf 13078081645710) (lf 13078081645710)) (node (lf 8740697655) (lf 8883529998987328) (lf 8740697655) (lf 8740697655)) (node (lf 60132005) (lf 8385169639098382) (lf 60132005) (lf 60132005)) (lf 203071)) (node (node (lf 23800925833) (lf 6415121812836382) (lf 23800925833) (lf 23800925833)) (node (lf 55939781) (lf 17620550615082) (lf 55939781) (lf 55939781)) (node (lf 34288291503) (lf 6696735035905060) (lf 34288291503) (lf 34288291503)) (lf 221567)))) (node (node (node (node (lf 71303) (lf 24470383644) (lf 71303) (lf 71303)) (node (lf 16103756350602) (lf 7049265148880926) (lf 16103756350602) (lf 16103756350602)) (node (lf 10890807817) (lf 17623916806252) (lf 10890807817) (lf 10890807817)) (node (lf 124531) (lf 7331428127767588) (lf 124531) (lf 124531))) (node (node (lf 40705675) (lf 17480559688768) (lf 40705675) (lf 40705675)) (node (lf 6556824359486610) (lf 8739490753450024) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 124627) (lf 8316586795498504) (lf 124627) (lf 124627)) (node (lf 32831035) (lf 8177090820087850) (lf 32831035) (lf 32831035))) (node (node (lf 14430743) (lf 7260508016634904) (lf 14430743) (lf 14430743)) (node (lf 5622748059043647512) (lf 8950598598168628) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 110800) (lf 9018900389843980) (lf 110800) (lf 110800)) (node (lf 201607) (lf 9023443391535172) (lf 201607) (lf 201607))) (node (node (lf 5263726380768838660) (lf 13218315528220) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5730834862954798110) (lf 16246152157192) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 27562537) (lf 8319473818849294) (lf 27562537) (lf 27562537)) (lf 221525))) (node (node (node (lf 9710085) (lf 34134096924) (lf 9710085) (lf 9710085)) (node (lf 8468059663) (lf 7050089782607902) (lf 8468059663) (lf 8468059663)) (node (lf 8177644761352328) (lf 9016838268655624) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6705727369733253172) (lf 8174478943081510) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 23529856647) (lf 11977602119704) (lf 23529856647) (lf 23529856647)) (node (lf 30700085) (lf 6556823522405422) (lf 30700085) (lf 30700085)) (node (lf 36375) (lf 9023572777425928) (lf 36375) (lf 36375)) (node (lf 6849983639570143324) (lf 14319198707774) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14955017) (lf 7472851201331224) (lf 14955017) (lf 14955017)) (node (lf 33737762475) (lf 8951423500331062) (lf 33737762475) (lf 33737762475)) (node (lf 118467) (lf 16374054809612) (lf 118467) (lf 118467)) (lf 220441)) (node (node (lf 5299825684776764422) (lf 14181197181980) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34275686063) (lf 16383592684558) (lf 34275686063) (lf 34275686063)) (node (lf 28628523) (lf 6907839122527252) (lf 28628523) (lf 28628523)) (lf 215409))) (node (node (node (lf 37556871) (lf 13767291998254) (lf 37556871) (lf 37556871)) (node (lf 25682075279) (lf 8951420279105566) (lf 25682075279) (lf 25682075279)) (node (lf 31730013380) (lf 8174062599686152) (lf 31730013380) (lf 31730013380)) (node (lf 8883537139837108) (lf 8599302751428646) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 41485) (lf 7258858749180952) (lf 41485) (lf 41485)) (node (lf 8470687283) (lf 8738941802938414) (lf 8470687283) (lf 8470687283)) (node (lf 23374361) (lf 8595176093132812) (lf 23374361) (lf 23374361)) (node (lf 34560931567) (lf 16799542339694) (lf 34560931567) (lf 34560931567))) (node (node (lf 14869) (lf 12528165338140) (lf 14869) (lf 14869)) (node (lf 32798237) (lf 7261750335934528) (lf 32798237) (lf 32798237)) (node (lf 30722629) (lf 8319473550413836) (lf 30722629) (lf 30722629)) (lf 220463)) (node (node (lf 5513169417) (lf 14596199980060) (lf 5513169417) (lf 5513169417)) (node (lf 34410429616) (lf 15971282112550) (lf 34410429616) (lf 34410429616)) (node (lf 33885115620) (lf 9023574388038676) (lf 33885115620) (lf 33885115620)) (lf 199555))) (node (node (node (lf 27017941639) (lf 13426116558906) (lf 27017941639) (lf 27017941639)) (node (lf 25816292520) (lf 8738116363905064) (lf 25816292520) (lf 25816292520)) (node (lf 14321487285390) (lf 8385581150655496) (lf 14321487285390) (lf 14321487285390)) (node (lf 17345866345) (lf 8597241703982122) (lf 17345866345) (lf 17345866345))) (node (node (lf 4974933052512019460) (lf 6556270813797400) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8739122741) (lf 7049405540625460) (lf 8739122741) (lf 8739122741)) (node (lf 63059) (lf 6907563170876428) (lf 63059) (lf 63059)) (node (lf 33880697) (lf 17623895038008) (lf 33880697) (lf 33880697))) (node (node (lf 17055257) (lf 14591099686940) (lf 17055257) (lf 17055257)) (node (lf 8740695599) (lf 8740319682144328) (lf 8740695599) (lf 8740695599)) (node (lf 27577895) (lf 11701384664078) (lf 27577895) (lf 27577895)) (lf 198981)) (node (node (lf 31319216805) (lf 7259546749259806) (lf 31319216805) (lf 31319216805)) (node (lf 55937669) (lf 28374556752) (lf 55937669) (lf 55937669)) (node (lf 17486886587566) (lf 8385584908751908) (lf 17486886587566) (lf 17486886587566)) (lf 12391423174680)))) (node (node (node (node (lf 75403) (lf 25812566044) (lf 75403) (lf 75403)) (node (lf 11291149) (lf 6556821374921758) (lf 11291149) (lf 11291149)) (node (lf 5912387943877871624) (lf 5779876012365832) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64349875) (lf 8317827504185380) (lf 64349875) (lf 64349875))) (node (node (lf 7118946179815563) (lf 17344202864712) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8527424342803602) (lf 8880640559717416) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523140) (lf 8177086256685064) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66451179) (lf 9023165023965226) (lf 66451179) (lf 66451179))) (node (node (lf 40185479) (lf 7049676660438040) (lf 40185479) (lf 40185479)) (node (lf 5624718865320136728) (lf 8953897133076532) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 54887) (lf 13492676495372) (lf 54887) (lf 54887)) (node (lf 220075) (lf 8390126299830352) (lf 220075) (lf 220075))) (node (node (lf 30783392389) (lf 17066620905500) (lf 30783392389) (lf 30783392389)) (node (lf 25954186911) (lf 14522663326732) (lf 25954186911) (lf 25954186911)) (node (lf 33481412265) (lf 8390117441460238) (lf 33481412265) (lf 33481412265)) (lf 218455))) (node (node (node (lf 39129733) (lf 13216058474526) (lf 39129733) (lf 39129733)) (node (lf 14914706983) (lf 8879677144858654) (lf 14914706983) (lf 14914706983)) (node (lf 106187) (lf 7328125834763272) (lf 106187) (lf 106187)) (node (lf 32947153589) (lf 23665864742) (lf 32947153589) (lf 32947153589))) (node (node (lf 11978432910470) (lf 13214557419544) (lf 11978432910470) (lf 11978432910470)) (node (lf 30698005) (lf 8738254608165934) (lf 30698005) (lf 30698005)) (node (lf 126681) (lf 5991120222297100) (lf 126681) (lf 126681)) (node (lf 34560404205) (lf 17618538922052) (lf 34560404205) (lf 34560404205))) (node (node (lf 14863981684872) (lf 7473263518194712) (lf 14863981684872) (lf 14863981684872)) (node (lf 17205419660442) (lf 7261199774810170) (lf 17205419660442) (lf 17205419660442)) (node (lf 120483) (lf 7331424906542092) (lf 120483) (lf 120483)) (lf 207141)) (node (node (lf 24606232199) (lf 17479744648220) (lf 24606232199) (lf 24606232199)) (node (lf 34275683999) (lf 14527765717012) (lf 34275683999) (lf 34275683999)) (node (lf 62248651) (lf 16241457682452) (lf 62248651) (lf 62248651)) (lf 199029))) (node (node (node (lf 39657095) (lf 13425309676596) (lf 39657095) (lf 39657095)) (node (lf 23533014671) (lf 6345166727175208) (lf 23533014671) (lf 23533014671)) (node (lf 31730010252) (lf 11425701448712) (lf 31730010252) (lf 31730010252)) (node (lf 33353271) (lf 9023439365003302) (lf 33353271) (lf 33353271))) (node (node (lf 39660179) (lf 6133646028722200) (lf 39660179) (lf 39660179)) (node (lf 5588619561984091158) (lf 7472854154121262) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111317) (lf 12116676331532) (lf 111317) (lf 111317)) (node (lf 34291441343) (lf 8386961177345074) (lf 34291441343) (lf 34291441343))) (node (node (lf 16530959) (lf 14177439071260) (lf 16530959) (lf 16530959)) (node (lf 64065) (lf 8950600208781376) (lf 64065) (lf 64065)) (node (lf 64344805) (lf 8390117173024780) (lf 64344805) (lf 64344805)) (lf 214327)) (node (node (lf 14103629321) (lf 17070915889180) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 28364533802) (lf 35395) (lf 35395)) (node (lf 33349199) (lf 11429459545124) (lf 33349199) (lf 33349199)) (lf 213919))) (node (node (node (lf 27022144137) (lf 17343529416762) (lf 27022144137) (lf 27022144137)) (node (lf 50422440) (lf 7471616398224424) (lf 50422440) (lf 50422440)) (node (lf 107089) (lf 13080358583304) (lf 107089) (lf 107089)) (node (lf 6777925770117435480) (lf 15965762908202) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 28628560531) (lf 7471064494922776) (lf 28628560531) (lf 28628560531)) (node (lf 8739122729) (lf 6768205439726644) (lf 8739122729) (lf 8739122729)) (node (lf 108187) (lf 8385306809617420) (lf 108187) (lf 108187)) (node (lf 67501821) (lf 8177093504442430) (lf 67501821) (lf 67501821))) (node (node (lf 33309) (lf 12392873352220) (lf 33309) (lf 33309)) (node (lf 17062723119) (lf 8740320487450702) (lf 17062723119) (lf 17062723119)) (node (lf 61198023) (lf 13492677019662) (lf 61198023) (lf 61198023)) (lf 211273)) (node (node (lf 15966585310372) (lf 8948396622106654) (lf 15966585310372) (lf 15966585310372)) (node (lf 54366919) (lf 16246163167282) (lf 54366919) (lf 54366919)) (node (lf 29153897) (lf 14317316513828) (lf 29153897) (lf 29153897)) (lf 13426107645976))))) (node (node (node (node (node (lf 9735) (lf 17343520503832) (lf 9735) (lf 9735)) (node (lf 87595) (lf 7048852832017438) (lf 87595) (lf 87595)) (node (lf 60657287) (lf 32804497464) (lf 60657287) (lf 60657287)) (node (lf 33872489) (lf 12254093272100) (lf 33872489) (lf 33872489))) (node (node (lf 13766483841668) (lf 14182435036224) (lf 13766483841668) (lf 13766483841668)) (node (lf 5516420955310679586) (lf 8949634914874408) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 54894281) (lf 17615844081672) (lf 54894281) (lf 54894281)) (node (lf 17625670871272) (lf 6909216464862250) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 12389946041476) (lf 6767789364766744) (lf 12389946041476) (lf 12389946041476)) (node (lf 8739121689) (lf 7472305203609652) (lf 8739121689) (lf 8739121689)) (node (lf 32815701) (lf 11701116228620) (lf 32815701) (lf 32815701)) (node (lf 34560406209) (lf 8600955240108094) (lf 34560406209) (lf 34560406209))) (node (node (lf 26147) (lf 14179586563100) (lf 26147) (lf 26147)) (node (lf 8471207455) (lf 14522125405192) (lf 8471207455) (lf 8471207455)) (node (lf 64868007) (lf 16236883767310) (lf 64868007) (lf 64868007)) (lf 215375))) (node (node (node (lf 6836920372497540) (lf 27700010012) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 55845) (lf 8949358694788126) (lf 55845) (lf 55845)) (node (lf 31325522569) (lf 6694669693491208) (lf 31325522569) (lf 31325522569)) (node (lf 16808995413) (lf 8390120394250276) (lf 16808995413) (lf 16808995413))) (node (node (lf 12336655) (lf 17482447125582) (lf 12336655) (lf 12336655)) (node (lf 15718443571) (lf 8954170400372776) (lf 15718443571) (lf 15718443571)) (node (lf 16796599297172) (lf 8319473013542920) (lf 16796599297172) (lf 16796599297172)) (node (lf 65922747) (lf 14317588095026) (lf 65922747) (lf 65922747))) (node (node (lf 48053911) (lf 7050088977301528) (lf 48053911) (lf 48053911)) (node (lf 15492651) (lf 7050093003833398) (lf 15492651) (lf 15492651)) (node (lf 118501) (lf 16791211403276) (lf 118501) (lf 118501)) (node (lf 211217) (lf 9023997979191400) (lf 211217) (lf 211217))) (node (node (lf 15692243223684) (lf 13768341875740) (lf 15692243223684) (lf 15692243223684)) (node (lf 25954180767) (lf 15971275296780) (lf 25954180767) (lf 25954180767)) (node (lf 17073763371208) (lf 11289873106964) (lf 17073763371208) (lf 17073763371208)) (lf 201065))) (node (node (node (lf 51714693) (lf 17068644167710) (lf 51714693) (lf 51714693)) (node (lf 23802500775) (lf 8950595645378590) (lf 23802500775) (lf 23802500775)) (node (lf 62232261) (lf 7328538151626760) (lf 62232261) (lf 62232261)) (node (lf 34021419701) (lf 15965226037286) (lf 34021419701) (lf 34021419701))) (node (node (lf 7259959083209862) (lf 17337741752344) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 24340154516) (lf 7471892081439790) (lf 24340154516) (lf 24340154516)) (node (lf 126663) (lf 8172551308057612) (lf 126663) (lf 126663)) (node (lf 34426185964) (lf 17620149534800) (lf 34426185964) (lf 34426185964))) (node (node (lf 41760403) (lf 8951419473799192) (lf 41760403) (lf 41760403)) (node (lf 17069597) (lf 7472855764734010) (lf 17069597) (lf 17069597)) (node (lf 117349) (lf 7331837223405580) (lf 117349) (lf 117349)) (lf 208167)) (node (node (lf 6415535501558918) (lf 17343110479900) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 98881) (lf 15971281588260) (lf 98881) (lf 98881)) (node (lf 65918635) (lf 16787446984724) (lf 65918635) (lf 65918635)) (lf 211321))) (node (node (node (lf 6977933276680327) (lf 13218609922102) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123997839) (lf 8948810281147432) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485730830) (lf 6274518809596936) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66973427) (lf 13492684359722) (lf 66973427) (lf 66973427))) (node (node (lf 7400970914441363) (lf 7048439709847576) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33199842983) (lf 8880641365023790) (lf 33199842983) (lf 33199842983)) (node (lf 127705) (lf 8174063136557068) (lf 127705) (lf 127705)) (node (lf 17557085609150) (lf 14319978842168) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 25543128214) (lf 11979749609500) (lf 25543128214) (lf 25543128214)) (node (lf 64029) (lf 8740318608402496) (lf 64029) (lf 64029)) (node (lf 62245541) (lf 5992632319232014) (lf 62245541) (lf 62245541)) (lf 207161)) (node (node (lf 23800925861) (lf 17488603052060) (lf 23800925861) (lf 23800925861)) (node (lf 11406618186253316) (lf 16246161070122) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 34288293551) (lf 12117487932452) (lf 34288293551) (lf 34288293551)) (lf 215423)))) (node (node (node (node (lf 75397) (lf 22591328284) (lf 75397) (lf 75397)) (node (lf 31590276779) (lf 8878440194268190) (lf 31590276779) (lf 31590276779)) (node (lf 9816541705) (lf 16248990390376) (lf 9816541705) (lf 9816541705)) (node (lf 25305976199248) (lf 16239836557348) (lf 25305976199248) (lf 25305976199248))) (node (node (lf 40704651) (lf 17068653080640) (lf 40704651) (lf 40704651)) (node (lf 32662973107) (lf 8879678487035944) (lf 32662973107) (lf 32662973107)) (node (lf 43603) (lf 16236078460936) (lf 43603) (lf 43603)) (node (lf 17625670340824) (lf 7331841249937450) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 14592727393412) (lf 8949220450527256) (lf 14592727393412) (lf 14592727393412)) (node (lf 16257413673) (lf 7261748725321780) (lf 16257413673) (lf 16257413673)) (node (lf 65119) (lf 8174475453420556) (lf 65119) (lf 65119)) (node (lf 197891) (lf 8600956045414468) (lf 197891) (lf 197891))) (node (node (lf 91811) (lf 17478134029340) (lf 91811) (lf 91811)) (node (lf 17062194735) (lf 14526151952392) (lf 17062194735) (lf 17062194735)) (node (lf 27577929) (lf 8317824551395342) (lf 27577929) (lf 27577929)) (lf 211285))) (node (node (node (lf 18092549) (lf 33337176092) (lf 18092549) (lf 18092549)) (node (lf 8468059687) (lf 8738527338591262) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663940) (lf 8313150821636104) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6705727369736931380) (lf 6274522836128806) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 23529856651) (lf 17488621141116) (lf 23529856651) (lf 23529856651)) (node (lf 15717393941) (lf 8738117169211438) (lf 15717393941) (lf 15717393941)) (node (lf 61017) (lf 8390116636153864) (lf 61017) (lf 61017)) (node (lf 33880693) (lf 31721576504) (lf 33880693) (lf 33880693))) (node (node (lf 6564361) (lf 8879676339552280) (lf 6564361) (lf 6564361)) (node (lf 25684694683) (lf 8879680366084150) (lf 25684694683) (lf 25684694683)) (node (lf 117411) (lf 14312462643212) (lf 117411) (lf 117411)) (lf 205077)) (node (node (lf 5299825684777029154) (lf 17479207775260) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684700831) (lf 14522663851022) (lf 25684700831) (lf 25684700831)) (node (lf 17073762832552) (lf 12117483738132) (lf 17073762832552) (lf 17073762832552)) (lf 205711))) (node (node (node (lf 69127) (lf 12392902453294) (lf 69127) (lf 69127)) (node (lf 25682075303) (lf 8951007962242078) (lf 25682075303) (lf 25682075303)) (node (lf 54889101) (lf 12116675282952) (lf 54889101) (lf 54889101)) (node (lf 8883537143507124) (lf 8176265649489958) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 21241353) (lf 6344065068055576) (lf 21241353) (lf 21241353)) (node (lf 16791892478100) (lf 7050091930091566) (lf 16791892478100) (lf 16791892478100)) (node (lf 111193) (lf 12114528839692) (lf 111193) (lf 111193)) (node (lf 6886012574028577854) (lf 16386957040748) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 49100427) (lf 11566088993820) (lf 49100427) (lf 49100427)) (node (lf 32798261) (lf 8881055292500026) (lf 32798261) (lf 32798261)) (node (lf 30726757) (lf 9020687096252428) (lf 30726757) (lf 30726757)) (lf 204075)) (node (node (lf 8104935922943110) (lf 17069305270300) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33337) (lf 14522670142502) (lf 33337) (lf 33337)) (node (lf 64109) (lf 9023162071175188) (lf 64109) (lf 64109)) (lf 217465))) (node (node (node (lf 19157513) (lf 17343528368182) (lf 19157513) (lf 19157513)) (node (lf 8386960926002318) (lf 7049266491058216) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 27836386959) (lf 7330049980126216) (lf 27836386959) (lf 27836386959)) (node (lf 64868023) (lf 16791219267626) (lf 64868023) (lf 64868023))) (node (node (lf 11422413333) (lf 8878027072098328) (lf 11422413333) (lf 11422413333)) (node (lf 16929599868054) (lf 8953896327770158) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385113) (lf 5992769489751052) (lf 65385113) (lf 65385113)) (node (lf 33881721) (lf 16245742149688) (lf 33881721) (lf 33881721))) (node (node (lf 8141337) (lf 13216704909340) (lf 8141337) (lf 8141337)) (node (lf 8740697647) (lf 8953898743689280) (lf 8740697647) (lf 8740697647)) (node (lf 8601235784829092) (lf 5992769758186510) (lf 8601235784829092) (lf 8601235784829092)) (lf 205119)) (node (node (lf 31319216807) (lf 6555859302240286) (lf 31319216807) (lf 31319216807)) (node (lf 60134085) (lf 28366692402) (lf 60134085) (lf 60134085)) (node (lf 32138698415) (lf 7330053738222628) (lf 32138698415) (lf 32138698415)) (lf 26212317208)))) (node (node (node (node (lf 75399) (lf 26220194844) (lf 75399) (lf 75399)) (node (lf 16105366963338) (lf 7471477617092638) (lf 16105366963338) (lf 16105366963338)) (node (lf 14112033289) (lf 17624163474515) (lf 14112033289) (lf 14112033289)) (node (lf 30729779) (lf 8316590553594916) (lf 30729779) (lf 30729779))) (node (node (lf 44899979) (lf 17480969944128) (lf 44899979) (lf 44899979)) (node (lf 8527424343074466) (lf 8880228242853928) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108179) (lf 8386955540200456) (lf 108179) (lf 108179)) (node (lf 33355323) (lf 8317828309491754) (lf 33355323) (lf 33355323))) (node (node (lf 14433815) (lf 7471614250740760) (lf 14433815) (lf 14433815)) (node (lf 5624718865320142888) (lf 8880642170330164) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 131288) (lf 12255725904908) (lf 131288) (lf 131288)) (node (lf 203659) (lf 8319482677219408) (lf 203659) (lf 203659))) (node (node (lf 24337795717) (lf 13768073439260) (lf 24337795717) (lf 24337795717)) (node (lf 5733016363415923758) (lf 16795907975176) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 16267907625) (lf 8389842563551246) (lf 16267907625) (lf 16267907625)) (lf 210263))) (node (node (node (lf 18098693) (lf 34142485532) (lf 18098693) (lf 18098693)) (node (lf 14914706987) (lf 7261196016713758) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701663880) (lf 5991119685426184) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34022484723) (lf 8315216432485414) (lf 34022484723) (lf 34022484723))) (node (node (lf 27824823943) (lf 12389920552984) (lf 27824823943) (lf 27824823943)) (node (lf 15718443541) (lf 6767929756511278) (lf 15718443541) (lf 15718443541)) (node (lf 6165082517612825622) (lf 9023985094289416) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560407285) (lf 17617733615678) (lf 34560407285) (lf 34560407285))) (node (node (lf 5047131659050690568) (lf 8739488605966360) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 13081846043802) (lf 8883528656810038) (lf 13081846043802) (lf 13081846043802)) (node (lf 118435) (lf 16786373242892) (lf 118435) (lf 118435)) (lf 198949)) (node (node (lf 24607806119) (lf 14593515615260) (lf 24607806119) (lf 24607806119)) (node (lf 34275686047) (lf 14522665423892) (lf 34275686047) (lf 34275686047)) (node (lf 29152811) (lf 8596688995374100) (lf 29152811) (lf 29152811)) (lf 216433))) (node (node (node (lf 39654023) (lf 13770113454126) (lf 39654023) (lf 39654023)) (node (lf 32128197295) (lf 8883525435584542) (lf 32128197295) (lf 32128197295)) (node (lf 27970341004) (lf 8314800089090056) (lf 27970341004) (lf 27970341004)) (node (lf 126583) (lf 8319477040074790) (lf 126583) (lf 126583))) (node (node (lf 41481) (lf 7469964983286808) (lf 41481) (lf 41481)) (node (lf 7664854567) (lf 8879679292342318) (lf 7664854567) (lf 7664854567)) (node (lf 31765065) (lf 9017388561344524) (lf 31765065) (lf 31765065)) (node (lf 34560931519) (lf 17624981373044) (lf 34560931519) (lf 34560931519))) (node (node (lf 14861) (lf 12803044293660) (lf 14861) (lf 14861)) (node (lf 33333) (lf 7472856570040384) (lf 33333) (lf 33333)) (node (lf 30722597) (lf 8389842295115788) (lf 30722597) (lf 30722597)) (lf 197939)) (node (node (lf 14103629349) (lf 17070110579740) (lf 14103629349) (lf 14103629349)) (node (lf 67207870) (lf 16383598976038) (lf 67207870) (lf 67207870)) (node (lf 122479) (lf 9023986704902164) (lf 122479) (lf 122479)) (lf 201607))) (node (node (node (lf 27022135943) (lf 14182433463354) (lf 27022135943) (lf 27022135943)) (node (lf 46488744) (lf 8878853853308968) (lf 46488744) (lf 46488744)) (node (lf 16383207117966) (lf 8596687384761352) (lf 16383207117966) (lf 16383207117966)) (node (lf 17345866297) (lf 13079533875242) (lf 17345866297) (lf 17345866297))) (node (node (lf 4974933053048890372) (lf 6767377047903256) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7664855593) (lf 7260511774731316) (lf 7664855593) (lf 7664855593)) (node (lf 63051) (lf 7329775639088140) (lf 63051) (lf 63051)) (node (lf 17346916929) (lf 17624968783928) (lf 17346916929) (lf 17346916929))) (node (node (lf 33311) (lf 17065010286620) (lf 33311) (lf 33311)) (node (lf 8740695583) (lf 8883531072729160) (lf 8740695583) (lf 8740695583)) (node (lf 29150759) (lf 8174475721856014) (lf 29150759) (lf 29150759)) (lf 200005)) (node (node (lf 31317117577) (lf 7470652983365662) (lf 31317117577) (lf 31317117577)) (node (lf 8036632260609156) (lf 31193915496) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16455422287022) (lf 9018903611069476) (lf 16455422287022) (lf 16455422287022)) (lf 13424765463576)))) (node (node (node (node (lf 83595) (lf 26222821404) (lf 83595) (lf 83595)) (node (lf 22029) (lf 6767927609027614) (lf 22029) (lf 22029)) (node (lf 31327621831) (lf 5850244757067784) (lf 31327621831) (lf 31327621831)) (node (lf 64874163) (lf 8388196248887332) (lf 64874163) (lf 64874163))) (node (node (lf 72205) (lf 17481641819208) (lf 72205) (lf 72205)) (node (lf 92725) (lf 8951009304419368) (lf 92725) (lf 92725)) (node (lf 6128983214411523092) (lf 8317823746088968) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66451131) (lf 8390121199556650) (lf 66451131) (lf 66451131))) (node (node (lf 48050839) (lf 7471889128649752) (lf 48050839) (lf 48050839)) (node (lf 5624718865319612440) (lf 8954172010985524) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 58983) (lf 14317310222348) (lf 58983) (lf 58983)) (node (lf 222127) (lf 8601235755161704) (lf 222127) (lf 222127))) (node (node (lf 12392097727620) (lf 17341499861020) (lf 12392097727620) (lf 12392097727620)) (node (lf 34276212411) (lf 28366149644) (lf 34276212411) (lf 34276212411)) (node (lf 31333388969) (lf 8601361114520590) (lf 31333388969) (lf 31333388969)) (lf 207763))) (node (node (node (lf 43324037) (lf 13426109218846) (lf 43324037) (lf 43324037)) (node (lf 14910508559) (lf 8950045889560606) (lf 14910508559) (lf 14910508559)) (node (lf 120523) (lf 8172550771186696) (lf 120523) (lf 120523)) (node (lf 34022484661) (lf 15966584492070) (lf 34022484661) (lf 34022484661))) (node (node (lf 14177456166022) (lf 13764315330584) (lf 14177456166022) (lf 14177456166022)) (node (lf 24340417173) (lf 8878992097569838) (lf 24340417173) (lf 24340417173)) (node (lf 111255) (lf 12113723530252) (lf 111255) (lf 111255)) (node (lf 17626208790764) (lf 15970882080848) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 29031214228) (lf 8880638412233752) (lf 29031214228) (lf 29031214228)) (node (lf 17205014647962) (lf 7472306008916026) (lf 17205014647962) (lf 17205014647962)) (node (lf 124611) (lf 8175849842965516) (lf 124611) (lf 124611)) (lf 197927)) (node (node (lf 31052354215) (lf 13769684058140) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 16246155302932) (lf 34275679903) (lf 34275679903)) (node (lf 62248619) (lf 12251945788436) (lf 62248619) (lf 62248619)) (lf 200053))) (node (node (node (lf 43851399) (lf 13218341486644) (lf 43851399) (lf 43851399)) (node (lf 32123999911) (lf 6415535471877160) (lf 32123999911) (lf 32123999911)) (node (lf 106063) (lf 7329775102217224) (lf 106063) (lf 106063)) (node (lf 65400563) (lf 8601364335746086) (lf 65400563) (lf 65400563))) (node (node (lf 40708755) (lf 6344752262828056) (lf 40708755) (lf 40708755)) (node (lf 5588619561984085014) (lf 8739491558756398) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56994505) (lf 6274107029604364) (lf 56994505) (lf 56994505)) (node (lf 17626477227246) (lf 8601228507404338) (lf 17626477227246) (lf 17626477227246))) (node (node (lf 21381328527) (lf 14589757504540) (lf 21381328527) (lf 21381328527)) (node (lf 32801309) (lf 7473268886903872) (lf 32801309) (lf 32801309)) (node (lf 61196997) (lf 8601223407130636) (lf 61196997) (lf 61196997)) (lf 220471)) (node (node (lf 7661177353) (lf 17345794844700) (lf 7661177353) (lf 7661177353)) (node (lf 101059) (lf 14525355555882) (lf 101059) (lf 101059)) (node (lf 33349167) (lf 7329778860313636) (lf 33349167) (lf 33349167)) (lf 219517))) (node (node (node (lf 11565309168772) (lf 17480968371258) (lf 11565309168772) (lf 11565309168772)) (node (lf 91699) (lf 8878991292263464) (lf 91699) (lf 91699)) (node (lf 21274185) (lf 14317309173768) (lf 21274185) (lf 21274185)) (node (lf 6777925770117427256) (lf 16240641863722) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 24333593221) (lf 8737701899557912) (lf 24333593221) (lf 24333593221)) (node (lf 8739122713) (lf 8738530291381300) (lf 8739122713) (lf 8739122713)) (node (lf 128715) (lf 8596413043723276) (lf 128715) (lf 128715)) (node (lf 34560932545) (lf 8317830993846334) (lf 34560932545) (lf 34560932545))) (node (node (lf 33305) (lf 12530312829980) (lf 33305) (lf 33305)) (node (lf 17062723103) (lf 8954175500646478) (lf 17062723103) (lf 17062723103)) (node (lf 61197991) (lf 16241456109582) (lf 61197991) (lf 61197991)) (lf 214345)) (node (node (lf 8174891678910600) (lf 6345165384997918) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 60658375) (lf 28371355704) (lf 60658375) (lf 60658375)) (node (lf 33873517) (lf 15966583967780) (lf 33873517) (lf 33873517)) (lf 13770107686936))))) (node (node (node (node (node (lf 4650039322884967428) (lf 17480959458328) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15490603) (lf 7259959066123294) (lf 15490603) (lf 15490603)) (node (lf 8106588688450694) (lf 15971288404030) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28627537) (lf 8597240898675748) (lf 28627537) (lf 28627537))) (node (node (lf 71179) (lf 14594341644352) (lf 71179) (lf 71179)) (node (lf 5516420680164066322) (lf 7050091124785192) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 107215) (lf 7330599735944200) (lf 107215) (lf 107215)) (node (lf 17625670871256) (lf 7331428933073962) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14588969297028) (lf 7049264343574552) (lf 14588969297028) (lf 14588969297028)) (node (lf 16257413685) (lf 8738942608244788) (lf 16257413685) (lf 16257413685)) (node (lf 24422941) (lf 6696731814679564) (lf 24422941) (lf 24422941)) (node (lf 67500737) (lf 8601367556971582) (lf 67500737) (lf 67500737))) (node (node (lf 84643) (lf 14591904996380) (lf 84643) (lf 84643)) (node (lf 17062196783) (lf 14522662278152) (lf 17062196783) (lf 17062196783)) (node (lf 60657319) (lf 8386956345506830) (lf 60657319) (lf 60657319)) (lf 216399))) (node (node (node (lf 68101) (lf 28496930844) (lf 68101) (lf 68101)) (node (lf 55821) (lf 6768202486936606) (lf 55821) (lf 55821)) (node (lf 31329723081) (lf 6905775927597064) (lf 31329723081) (lf 31329723081)) (node (lf 16808995381) (lf 8601226628356132) (lf 16808995381) (lf 16808995381))) (node (node (lf 20725263) (lf 17345813477460) (lf 20725263) (lf 20725263)) (node (lf 13919781) (lf 6556686083450926) (lf 13919781) (lf 13919781)) (node (lf 8599858840176788) (lf 8389841758244872) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65918651) (lf 16241733457970) (lf 65918651) (lf 65918651))) (node (node (lf 48049799) (lf 7261195211407384) (lf 48049799) (lf 48049799)) (node (lf 8471209515) (lf 7261199237939254) (lf 8471209515) (lf 8471209515)) (node (lf 120549) (lf 17615845130252) (lf 120549) (lf 120549)) (node (lf 220433) (lf 8601373730987116) (lf 220433) (lf 220433))) (node (node (lf 85543) (lf 14592978742300) (lf 85543) (lf 85543)) (node (lf 34276212399) (lf 16246153205772) (lf 34276212399) (lf 34276212399)) (node (lf 17073763371176) (lf 8596276678510612) (lf 17073763371176) (lf 17073763371176)) (lf 204137))) (node (node (node (lf 43330181) (lf 17343522076702) (lf 43330181) (lf 43330181)) (node (lf 25682075307) (lf 7473264323501086) (lf 25682075307) (lf 25682075307)) (node (lf 53316237) (lf 8313700577454088) (lf 53316237) (lf 53316237)) (node (lf 32943483573) (lf 16240104992806) (lf 32943483573) (lf 32943483573))) (node (node (lf 3938825) (lf 17475181230104) (lf 3938825) (lf 3938825)) (node (lf 32796664996) (lf 8738529486074926) (lf 32796664996) (lf 32796664996)) (node (lf 102039) (lf 8313288797461516) (lf 102039) (lf 102039)) (node (lf 130687) (lf 16248981215336) (lf 130687) (lf 130687))) (node (node (lf 41760395) (lf 8883524630278168) (lf 41760395) (lf 41760395)) (node (lf 32801339) (lf 8739493169369146) (lf 32801339) (lf 32801339)) (node (lf 30724709) (lf 8316999649232908) (lf 30724709) (lf 30724709)) (lf 197931)) (node (node (lf 8104935923207842) (lf 17480549957660) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17071673) (lf 16246159497252) (lf 17071673) (lf 17071673)) (node (lf 61707947) (lf 17612083851284) (lf 61707947) (lf 61707947)) (lf 213369))) (node (node (node (lf 70153) (lf 13426115510326) (lf 70153) (lf 70153)) (node (lf 32128196239) (lf 6415947788740648) (lf 32128196239) (lf 32128196239)) (node (lf 28105873039) (lf 11700579357704) (lf 28105873039) (lf 28105873039)) (node (lf 64874167) (lf 14317318086698) (lf 64874167) (lf 64874167))) (node (node (lf 76309) (lf 7259545943953432) (lf 76309) (lf 76309)) (node (lf 13081309170838) (lf 8951010109725742) (lf 13081309170838) (lf 13081309170838)) (node (lf 111257) (lf 8314800625960972) (lf 111257) (lf 111257)) (node (lf 131713) (lf 16244131530808) (lf 131713) (lf 131713))) (node (node (lf 25543128206) (lf 12392068042780) (lf 25543128206) (lf 25543128206)) (node (lf 11126791400351772) (lf 8881056097806400) (lf 11126791400351772) (lf 11126791400351772)) (node (lf 64342725) (lf 7329638468569102) (lf 64342725) (lf 64342725)) (lf 198973)) (node (node (lf 22726658697) (lf 6133646834028574) (lf 22726658697) (lf 22726658697)) (node (lf 5840189336398889988) (lf 16383600024618) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32139746991) (lf 6274522567693348) (lf 32139746991) (lf 32139746991)) (lf 217471)))) (node (node (node (node (lf 83589) (lf 26216517660) (lf 83589) (lf 83589)) (node (lf 12805221467274) (lf 6556683935967262) (lf 12805221467274) (lf 12805221467274)) (node (lf 14112034313) (lf 17623358165075) (lf 14112034313) (lf 14112034313)) (node (lf 25305976197200) (lf 16789594468388) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 44898955) (lf 17343120734272) (lf 44898955) (lf 44898955)) (node (lf 25146254995) (lf 8950047231737896) (lf 25146254995) (lf 25146254995)) (node (lf 109267) (lf 7331424369671176) (lf 109267) (lf 109267)) (node (lf 128635) (lf 8598478654572586) (lf 128635) (lf 128635))) (node (node (lf 14592728181380) (lf 6767926803721240) (lf 14592728181380) (lf 14592728181380)) (node (lf 16257413657) (lf 8739492364062772) (lf 16257413657) (lf 16257413657)) (node (lf 67482321) (lf 8315212942824460) (lf 67482321) (lf 67482321)) (node (lf 199555) (lf 8390124689217604) (lf 199555) (lf 199555))) (node (node (lf 84517) (lf 12531118139420) (lf 84517) (lf 84517)) (node (lf 17062194719) (lf 14527762571272) (lf 17062194719) (lf 17062194719)) (node (lf 31773257) (lf 8388193296097294) (lf 31773257) (lf 31773257)) (lf 212309))) (node (node (node (lf 5511685) (lf 33865660444) (lf 5511685) (lf 5511685)) (node (lf 6319525391) (lf 8879264827995166) (lf 6319525391) (lf 6319525391)) (node (lf 7614145052117128) (lf 8383519566338056) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6705586425683814452) (lf 11704605889574) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 27824823947) (lf 10878086297624) (lf 27824823947) (lf 27824823947)) (node (lf 14969381) (lf 8878854658615342) (lf 14969381) (lf 14969381)) (node (lf 45591) (lf 8601222870259720) (lf 45591) (lf 45591)) (node (lf 33880685) (lf 31990012984) (lf 33880685) (lf 33880685))) (node (node (lf 14955029) (lf 8950045084254232) (lf 14955029) (lf 14955029)) (node (lf 33738815147) (lf 8950049110786102) (lf 33738815147) (lf 33738815147)) (node (lf 120551) (lf 15961736376332) (lf 120551) (lf 120551)) (lf 206101)) (node (node (lf 5299825134215644166) (lf 13219120837660) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275686071) (lf 28366150670) (lf 34275686071) (lf 34275686071)) (node (lf 120427) (lf 6274520420209684) (lf 120427) (lf 120427)) (lf 211313))) (node (node (node (lf 10228231) (lf 13217511014446) (lf 10228231) (lf 10228231)) (node (lf 23802498703) (lf 8740314044999710) (lf 23802498703) (lf 23802498703)) (node (lf 62235277) (lf 11288262494216) (lf 62235277) (lf 62235277)) (node (lf 8742593090398388) (lf 8177090283216934) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 41487) (lf 6766277536267288) (lf 41487) (lf 41487)) (node (lf 32796657812) (lf 7261198164197422) (lf 32796657812) (lf 32796657812)) (node (lf 23374409) (lf 10189287729164) (lf 23374409) (lf 23374409)) (node (lf 6886012574026480702) (lf 16799273904236) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 12803069781130) (lf 11978407427100) (lf 12803069781130) (lf 12803069781130)) (node (lf 30237) (lf 8951424037201978) (lf 30237) (lf 30237)) (node (lf 28625477) (lf 8177086793555980) (lf 28625477) (lf 28625477)) (lf 212269)) (node (node (lf 86569) (lf 17344184225820) (lf 86569) (lf 86569)) (node (lf 34544647857) (lf 28366162982) (lf 34544647857) (lf 34544647857)) (node (lf 66444011) (lf 8601224480872468) (lf 66444011) (lf 66444011)) (lf 219513))) (node (node (node (lf 4758337233296296964) (lf 17480967322678) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8386960790473870) (lf 7260372725164072) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32132402831) (lf 8174474916549640) (lf 32132402831) (lf 32132402831)) (node (lf 8953906156129462) (lf 17615852994602) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11422415381) (lf 8948395816800280) (lf 11422415381) (lf 11422415381)) (node (lf 16930540702870) (lf 8954171205679150) (lf 16930540702870) (lf 16930540702870)) (node (lf 48733) (lf 11426238319628) (lf 48733) (lf 48733)) (node (lf 17347441217) (lf 16248963387448) (lf 17347441217) (lf 17347441217))) (node (node (lf 15901) (lf 13766462820380) (lf 15901) (lf 15901)) (node (lf 8740697631) (lf 8954173621598272) (lf 8740697631) (lf 8740697631)) (node (lf 118375) (lf 8314938333350926) (lf 118375) (lf 118375)) (lf 209815)) (node (node (lf 31317118601) (lf 6766965536346142) (lf 31317118601) (lf 31317118601)) (node (lf 52791941) (lf 55402552) (lf 52791941) (lf 52791941)) (node (lf 34288279215) (lf 8174478674646052) (lf 34288279215) (lf 34288279215)) (lf 13421544225816)))) (node (node (node (node (lf 83591) (lf 25007256604) (lf 83591) (lf 83591)) (node (lf 8245948290253962) (lf 8738115021727774) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877872708) (lf 5005819820644360) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64875251) (lf 7331840444631076) (lf 64875251) (lf 64875251))) (node (node (lf 44906123) (lf 14183106911304) (lf 44906123) (lf 44906123)) (node (lf 8527149196461202) (lf 8950596987555880) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 109141) (lf 7331836686534664) (lf 109141) (lf 109141)) (node (lf 66976507) (lf 8319477576945706) (lf 66976507) (lf 66976507))) (node (node (lf 40185491) (lf 8949357889481752) (lf 40185491) (lf 40185491)) (node (lf 5624718865320142872) (lf 8951010915032116) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 131280) (lf 23659048972) (lf 131280) (lf 131280)) (node (lf 205711) (lf 8389851421921360) (lf 205711) (lf 205711))) (node (node (lf 30783394469) (lf 14180391872540) (lf 30783394469) (lf 30783394469)) (node (lf 25954186935) (lf 14519710525452) (lf 25954186935) (lf 25954186935)) (node (lf 6489412817325690920) (lf 8600948797657102) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 214359))) (node (node (node (lf 18106885) (lf 12391424747550) (lf 18106885) (lf 18106885)) (node (lf 14910510607) (lf 7472302250819614) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701662856) (lf 12113722481672) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33484564149) (lf 8385585177187366) (lf 33484564149) (lf 33484564149))) (node (node (lf 27829018247) (lf 12527360030744) (lf 27829018247) (lf 27829018247)) (node (lf 13912597) (lf 7049404735319086) (lf 13912597) (lf 13912597)) (node (lf 111315) (lf 5780013988191244) (lf 111315) (lf 111315)) (node (lf 34560407277) (lf 14320004014148) (lf 34560407277) (lf 34560407277))) (node (node (lf 20574972553) (lf 8880226095370264) (lf 20574972553) (lf 20574972553)) (node (lf 17205419664554) (lf 8954172279420982) (lf 17205419664554) (lf 17205419664554)) (node (lf 124651) (lf 17611010109452) (lf 124651) (lf 124651)) (lf 199973)) (node (node (lf 23532490375) (lf 17067426214940) (lf 23532490375) (lf 23532490375)) (node (lf 25683648159) (lf 28366153748) (lf 25683648159) (lf 25683648159)) (node (lf 62773995) (lf 14317312319508) (lf 62773995) (lf 62773995)) (lf 218023))) (node (node (node (lf 43848327) (lf 17343526271022) (lf 43848327) (lf 43848327)) (node (lf 32124526223) (lf 8953894180286494) (lf 32124526223) (lf 32124526223)) (node (lf 31730013324) (lf 5992768952880136) (lf 31730013324) (lf 31730013324)) (node (lf 33354359) (lf 8600952018882598) (lf 33354359) (lf 33354359))) (node (node (lf 18702438766600) (lf 8877339877325848) (lf 18702438766600) (lf 18702438766600)) (node (lf 8470687271) (lf 8950048037044270) (lf 8470687271) (lf 8470687271)) (node (lf 23368217) (lf 5851894561392652) (lf 23368217) (lf 23368217)) (node (lf 34560929519) (lf 16241715605554) (lf 34560929519) (lf 34560929519))) (node (node (lf 7612941) (lf 13215362726940) (lf 7612941) (lf 7612941)) (node (lf 17066525) (lf 8739493974675520) (lf 17066525) (lf 17066525)) (node (lf 26511909) (lf 8600948529221644) (lf 26511909) (lf 26511909)) (lf 199987)) (node (node (lf 7661178377) (lf 17344989535260) (lf 7661178377) (lf 7661178377)) (node (lf 34410429616) (lf 28366165034) (lf 34410429616) (lf 34410429616)) (node (lf 29152847) (lf 5992772710976548) (lf 29152847) (lf 29152847)) (lf 211325))) (node (node (node (lf 22722974341) (lf 14594750326842) (lf 22722974341) (lf 22722974341)) (node (lf 50422446) (lf 8949222598010920) (lf 50422446) (lf 50422446)) (node (lf 16383207115918) (lf 9018899852973064) (lf 16383207115918) (lf 16383207115918)) (node (lf 16271069753) (lf 13491852308522) (lf 16271069753) (lf 16271069753))) (node (node (lf 4974933053049678340) (lf 7048852026711064) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 7664855577) (lf 8738255413472308) (lf 7664855577) (lf 7664855577)) (node (lf 108235) (lf 8174200575511564) (lf 108235) (lf 108235)) (node (lf 33880641) (lf 7331843934292030) (lf 33880641) (lf 33880641))) (node (node (lf 14873) (lf 17339889242140) (lf 14873) (lf 14873)) (node (lf 17062723127) (lf 8953899817431112) (lf 17062723127) (lf 17062723127)) (node (lf 62771943) (lf 8315213211259918) (lf 62771943) (lf 62771943)) (lf 204101)) (node (node (lf 31319216777) (lf 8737290388000798) (lf 31319216777) (lf 31319216777)) (node (lf 101959) (lf 31730786412) (lf 101959) (lf 101959)) (node (lf 17486886575278) (lf 13080365923364) (lf 17486886575278) (lf 17486886575278)) (lf 13425302336536)))) (node (node (node (node (lf 99979) (lf 26886311964) (lf 99979) (lf 99979)) (node (lf 55851) (lf 7471615056047134) (lf 55851) (lf 55851)) (node (lf 28104298121) (lf 5990982246471688) (lf 28104298121) (lf 28104298121)) (node (lf 65922739) (lf 8319476771639332) (lf 65922739) (lf 65922739))) (node (node (lf 14861) (lf 14596229081166) (lf 14861) (lf 14861)) (node (lf 14969395) (lf 8740315387177000) (lf 14969395) (lf 14969395)) (node (lf 6128982939130169364) (lf 8388192490790920) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66975475) (lf 8601227433662506) (lf 66975475) (lf 66975475))) (node (node (lf 41758355) (lf 8738526533284888) (lf 41758355) (lf 41758355)) (node (lf 95803) (lf 6768205708162102) (lf 95803) (lf 95803)) (node (lf 58987) (lf 15966577676300) (lf 58987) (lf 58987)) (node (lf 198921) (lf 9023448223373416) (lf 198921) (lf 198921))) (node (node (lf 15692244011682) (lf 17478939338780) (lf 15692244011682) (lf 15692244011682)) (node (lf 25954184879) (lf 28356669452) (lf 25954184879) (lf 25954184879)) (node (lf 33481411241) (lf 9023573582732302) (lf 33481411241) (lf 33481411241)) (lf 220075))) (node (node (node (lf 51712645) (lf 13770109259806) (lf 51712645) (lf 51712645)) (node (lf 14914706959) (lf 7472852006637598) (lf 14914706959) (lf 14914706959)) (node (lf 104075) (lf 8313288260590600) (lf 104075) (lf 104075)) (node (lf 33484556981) (lf 16241462401062) (lf 33484556981) (lf 33484556981))) (node (node (lf 14179603649670) (lf 14176633763864) (lf 14179603649670) (lf 14179603649670)) (node (lf 32930883237) (lf 8949360842271790) (lf 32930883237) (lf 32930883237)) (node (lf 108231) (lf 9776970865676) (lf 108231) (lf 108231)) (node (lf 34426189044) (lf 16245759989840) (lf 34426189044) (lf 34426189044))) (node (node (lf 14863981684872) (lf 8951007156935704) (lf 14863981684872) (lf 14863981684872)) (node (lf 8809174868251802) (lf 8738943413551162) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124579) (lf 8316587332369420) (lf 124579) (lf 124579)) (lf 200999)) (node (node (lf 24607805063) (lf 14182002491420) (lf 24607805063) (lf 24607805063)) (node (lf 8950050334534830) (lf 14522669618212) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 65920747) (lf 8315763772384276) (lf 65920747) (lf 65920747)) (lf 205173))) (node (node (node (lf 52240007) (lf 14182431890484) (lf 52240007) (lf 52240007)) (node (lf 25681548943) (lf 6556272961281064) (lf 25681548943) (lf 25681548943)) (node (lf 14919441935) (lf 8174200038640648) (lf 14919441935) (lf 14919441935)) (node (lf 66974455) (lf 12255733769258) (lf 66974455) (lf 66974455))) (node (node (lf 47000211) (lf 6415121007530008) (lf 47000211) (lf 47000211)) (node (lf 25683650215) (lf 8880229048160302) (lf 25683650215) (lf 25683650215)) (node (lf 65385173) (lf 11288799365132) (lf 65385173) (lf 65385173)) (node (lf 17626477227198) (lf 14319173532728) (lf 17626477227198) (lf 17626477227198))) (node (node (lf 25677346447) (lf 17063668104220) (lf 25677346447) (lf 25677346447)) (node (lf 27165) (lf 8739906291539008) (lf 27165) (lf 27165)) (node (lf 61196965) (lf 9023435875342348) (lf 61196965) (lf 61196965)) (lf 198969)) (node (node (lf 14107824677) (lf 17483234322460) (lf 14107824677) (lf 14107824677)) (node (lf 102083) (lf 14526160865322) (lf 102083) (lf 102083)) (node (lf 29138479) (lf 8174203796737060) (lf 29138479) (lf 29138479)) (lf 210303))) (node (node (node (lf 13764332424324) (lf 13769707917376) (lf 13764332424324) (lf 13764332424324)) (node (lf 7933291059) (lf 6768203829113896) (lf 7933291059) (lf 7933291059)) (node (lf 21274185) (lf 15966576627720) (lf 21274185) (lf 21274185)) (node (lf 6777679273082794040) (lf 16378081341482) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 28628560517) (lf 8878439388961816) (lf 28628560517) (lf 28628560517)) (node (lf 16257413687) (lf 8879267780785204) (lf 16257413687) (lf 16257413687)) (node (lf 104091) (lf 9018625511934988) (lf 104091) (lf 104091)) (node (lf 67501817) (lf 8388199738548286) (lf 67501817) (lf 67501817))) (node (node (lf 18979) (lf 12805191785500) (lf 18979) (lf 18979)) (node (lf 8471211567) (lf 8883532683341908) (lf 8471211567) (lf 8471211567)) (node (lf 64872167) (lf 16378895064078) (lf 64872167) (lf 64872167)) (lf 216393)) (node (node (lf 15965644998792) (lf 6415534129699870) (lf 15965644998792) (lf 15965644998792)) (node (lf 52792967) (lf 31193878584) (lf 52792967) (lf 52792967)) (node (lf 29153873) (lf 16241461876772) (lf 29153873) (lf 29153873)) (lf 14182424550424))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62d88a64381b22b983025c784261078a722e38b8618f865a64f85063ab8e2639f835a21b847a026987601281ca26382c223881893b4c08602588b518cc1ea6508ad262e83022a6988a644830e5c78632636843a61480860d0834a0f9857e64d990e2b981b216a864a1418eae3898e7e0e7845e3b498761e28e2d3b4c1ea650830e2b4843a61480860d2857e643864a62e830264485aa2a6988a06c85063ab8e2639f83420f999362b98ed233c99461e78e2e7ab4ed307a99422b498ba0c08a9a62299120c3843a61480860d2857e64381b216a864a1418e9318a8eaa3e98ebd18ccb7a1238ba6108842635c865a61c41eb62e8a9a62299120c381ea16b991e18c99360f98abe7af834264b804e24c9ed21e784f518cd91216b991e0c08ae60ec86323558d62356993a6518aca1e78ba62d78b6e2de993e636846238b9876044845e39f8e263a486a21044e2f12984ed18cd91233b8a8e2a6988a0ec8ae618c8b2e2048c5a3198f7e38b8eee3118a9a6228ed264b87b601a87d13b4ca9a5c787ba0258ad67b84c5b24b893264b8c271ee80962b587e918cd91233b8a8e16b991e7b2990e2a6988a0c38f463d28e1e3898e7a3958ed23de8c663168932309992e18c993a113843e2fd9852636993e04786521238bf118cc5a222898520ab86321b3863e10e85366368036397cb7a10a46330ab805e64483b22b983021e285fa078800a0d7845613b41eb62e8a9a6229912397839e0f999362a38cee2b981ea24b893264b87ba0258ad61fa88122cb8f4e38b8ec618c41eb62e8e5e0f999362b9991233b8a8e0e78c462a6988a5c798d664b87ba0258ad607a8b2e2049ee31fa89b625241eb33b8a8e0c08f463d28f4e3878e2638b8e7a3958f7a3b1886e319862a000800a1ae81e9635ca9a622806a1f187b639783e664d8ae66448cee2a3839e0c09ee23878e7a0d686323b08e263ba8f7a1f398d6319463318c9911635cd566358d6264e58d72b28ba62db8b7a6355ee31ed8a8e7b94e5f2a6988a6449ebe64b87b62a9806a24c9ee264d8cee3978e7a3879ee73b987d1397d9120ec8ae60c0835a21b84560028e5d3b2de620794e5f6229912139878a18a9e623b281e638cce323975ed72a6988a61482ae64b8932311830e7b55ee37af830e2af834202188b67af992e2a6988a24c8abe7b2990e0c3833e0d0808661482ae0058c467b5d71e7b59edf10e98d97b6cfa63a35ed72de842a14489524d35ed32a987b664499463568cea3198f7e38b8eee1f45ecb0c08a9a622991206c8c2a16a850e3aa8e1e3b98f767b29ebe64b87b62a9806a24c8c5e1f38ce233b88122d599357b2d91216a830230a8a9a62281b21438eaa3878ebe0e783e664d8cee18cde6218c4a9b644830e0238a9a64e8aca0d0834a0e783ca0f9853a15e858662e993664399420c08ae616a8a8e30a9ed63558ba62db8b7a64f98da118864a0d6850a7b0ce7e3ea8ead2a6c08e644830e7b098527b2853a15e85866439942358830a30a8a9a7b583422928a4e2af993633b8c5a3dd8e1e39e8eaa7b498ba7b6850a18f864a636811e10a5edb16885a60e3849a6475ed30c283b216a9ed17b5cc2a0c29ed66445ecb7b09852023830e0d28ad62e5814204888a57b0deca644853a15e85866439942358830a30a8a9a7b09ebe7b5c39e0f283e662e993616a8cee3168f763878e7a3aa9ed321b800a1435ec304e9ec17b3c39200984257b2c13a2e5808e0c3834a2b588b57b1c97a1775ec32e588b52d8cc3614c4443023988a0219852013801a00587b60c38a4e2948a8a2af8aca2b4833664d993a65089321f48ee63878e7a3d08b6211098d92d8c4261158496124848a64f987662e8b622b880a20c08a460d98c2a168852e6435ebf0c380962b583417aec0860505eb72e3813210a5eb330d853200683497abc45e61d5e5761d993e04a8b861095e4b149852a0068a520d25e4326d8a25117c306028845e0d7592b2bb8b49061caba2d2418306080260614bfb790992a78e8bfa7925e4364a9e41793c09e2b9835d64ad92a3028bf6795592b7938c02794588310083f22af8b4961cc132281447f04a8b7a10b446761c847e6208466639447f11f846a61a5873634987211b99292d6cb5a4f88b2252059333e68eff3db8efd635d8d6118993e2089931635d8da20898d52d6cb262c793ed2d5cb5a2928b557aac91e26d89957a9c90e21d88e57a8c11e0505e9f12e9e9b2e18be95d0d7422655e972e284257a4c67a7a3cd4e3528a857a2c28e012486f2b98361218c86e25c88617a1c4560529e852e0cb822df8a057a1d19605491a57a0c9d60a04f133ed8f1d38dce363c45e7f1fd887624488e579ecd463705e7734e8d8579cd8b263c83b263f4bf32e1842d2fbcbf22978bed19bc9da0a042872e38a0509cc28625e827119ac66e280866979bcab62d25e6b2e78ba22a15e670a482c9277c9b21818cf9255c91a25589de24e5e63622825e6445e5f04681222815e5b06f852d) (ReplayFast.packedGroup 6 0x27682797c4c5ee16d5f0f1d09f0b09282c97c1c9da3aa4f4f3738f4d3aecee23ae5f032de84257b7cfc23ef5ed7331824a64fc51217558bb26f98b964bcfb63ec58bb3848a293e1ce123d34f7b2768eb13ddc75a0929e653a5c9ca3a54f4f2728a293b2c9da28a4eb308c82793abcaee36e4eab08e82793a5ce0628a4e8308c9e652c3c28e0b24b0b2c38b0a2654e7b2e18be5346ccd636f4b6b0c48b0e346411304498f928fceca1c9464f0209e5e05043672ac8b4d044c00e62883660448aae2a8992e64e88a211198510d9c36664f84967b743675c7990e7c0991e190845600398a20bf864e62e8a365c7990e7c0991e16c8b6a636849261d80a20d98e7e3ea8eae28f8f4d193c48a1288eaa63641137c0991e5c7990e39e8f767c0991e115971e643800e62882fe3ac993e12584a212b98da62e987619380a204484123a58f863a08f7a0d54eb328e9f0264784565c7990e00398a20bf8aea62e848a12798da61d864e04484123a58f863ac8f4f3d3850939ece7a64e800e11298a13dfc0820504e7b3df9f0264784565c7990e00398a20bf864215384326368492122987662e80a216c836639e8e823e98f8639a8ed60c99ed60e784f57c0df027b7dede6365f0312398f97bfc8922385efb2c18be57bdc12e2815ed31238b7a1084f830c68f81792c6667b0571f7929ed2614800e628971e7b798da19886661129ec264e4e9b3b68f5a3a65ed71e29ed57bcc9da09f5eef12b84ed792c31a0039e4a6285eeb264827d52fc9da32f8d112d8c31a2d854bb1278afa0f68c5952dd4ba52d851252f5ee705d80b62655ee30b791752d8c1be1608b612d1ccc62748b463445ecf04a9ecd7b7c00e10c98a17b5c2b61c95ed300384466285ecf12484257b2ca9a39a5ec32248a057acc7fa21a5eaf0ea98b9798c1be795c0820825e4b11184321129852636993a397c11e39759431ff8049635c31a2978a6e0e6802a14d4f8300980360e68a6214d4f7f00398a201b806264b88a26144f7b0e899113ddc5a66444f4f1509911346c0c60e5400f00398f9342cd0a25d8d193b4cb6e2e94ecf0a682960124ecb0b886253aacb6a64f4e8f29b8be5399c29619c4e530c085aa1424e3b2b28ba538ccb8a28147d31ed8aa624c87d138ac88a2814e273e98ea9388ce3a3994e1f38c8f81386c0be2654c670318995317caee2d44c5b02e83912d9c30e7924a9b3e98e79290c30e0258ad60d148df38a8e811b3c7be02f88de2c0880d18bcb722dd8a050e1cb6e2f942c31f08a0507aca8601283862a1804a336818b09385dd043c30e2b48c360d2801a14b400f6448a9a6228562062863263683ca043991e126830e0038342021843a614410f06286ce0f282c218b810d003ca9a6228ad2650818a0f29ebe2af8862316991264d8cee2a28a4a18c98da1b3992e01a87b60c3838e0e4809a02e987604481ea191991e16f990e06c8c2a0038c5e2908e1907ac5a22a6988a2b4994206283ca7af8abe2188c5a644993633b8a8a1b382c2043991e16f81e918cc3ca0c3848a18c83422928a4e7b346cf0f282c20c383060c298da643848a18c83422928a4e0e38512110463300480160e48a5e109462f0f2830e18f8646636848a110841e29380160d0444312284210b0debe64b830e0cf84420ce410f2a6988a06283ca7af992e18c994224c8aa6644830e0b08016009810e0d08a4a2af8aca0e4993664e84561228cee6368b661048e8e3878f763588c650b0ca9a06283ca7af992e18c9942644830e1b380860d08abe2b2993664e8cee0b0862d07ad90e30a81ea3178eaa290cfa63dd462f62289322a999121e38d623198f7a3898ec2798862d0b0caca64e8a4a06283ca0c385a20e3848a0b046cf06283ca7af830e61486ce16888b62b28342004838a1229edd1b3ca9a06283ca7af992e18c99421b39ed622d46cf622994224c806a64381b207a8eaa3878e523b2463306283ca0c38ad20d080160219852113843a64e98da2de848a10941eb06c8505062c18a64781ea6508ad20c3863218f8642643857e7ac46330c398ba062991e29098da3b499121e385ae07a99422b483022a6988a38898520ab86323d38496124993e61d8aea028836639e8e1e3b386ce1138d5664e886f2de8ba518cd8ba644818a64785ae07a99422b483022a6988a0c3801604a83420d298760e783e615f80a264d990e21b81b218c4f4f0c384262de844e64e4ed3115847611c9e55388d8ba644818a64785ae07a99422b483022a6988a0c3808604783420d2839e0f9857e64d990e2b981b21418eae3898e7e0d6845611d84262e1993d290d912062991e62e85ae07a99422b483022a6988a0c3845a191843a61480860d0834a0e783e615f99366438ae606c835a18cdec2141418b18c993a06282c310f98d9062c1ea65086322b498ba0c08a9a62299120c3848e3b483420d2839e0f9857e64d990e06c85aa062810e04a811e61d9852028805e21b8e7e3898e223ab800e290850d)) (q (ReplayFast.packedGroup 6 0x5186d20b4610f20b993233d60f720389957e2c9ce09e4f9f7e28cf5088cfc23cb8832088a0f53cdcf363e7610b2ad9e6e2988c95841c2360406103045814183fc5f233e60fb3518dc983dc0ce0a060f31fd88e183bc23a0a05faf3cc8fc27eb5e9b1319e997bac9767ba60eb0228ace1fa60e71fa8ac622b41670b5815b05681660124e572ca9fd9078c1e23958ec12cfcb3e2a160e321d88f1837c9920a060db08c8281835dede3c08d222ed8d9625888c9834c0ae0fd600f37da00d262c98a23c60cf1dd82c97eadfaa24e4f233c88d653f4ca1a0898cb63cd8fd236560cb2309f7e36560c72718a25830c9fa22c60bf0de8cda2c460bb01f80fd82dccd61dd8dc982ccde6348a09f32ba09d82bc76a82acd4636f60a77fb8a05828cbba367609f2ed8d95826c8a602287e9825dede3bd60931dba029823ccce1468c41822c9ea3656087105867525ac96a3bf8831820c9b62884d4f3539e9d81fcd2232b8d9581ec666281607701d80fd81cc036082606f01c88a981acab679ba0672988c91818c02603f5fd71819fd5817cac22e9605b21e8a05815c98e2394f930938f91814c9ca3818a21813c25a6464f732329f7e3674e3738d8f717e8c7f27e8604b08f8049811ccae810cd22366603f0b182921df603b21d88e1329c7f22324c9b3298a52326603708f81c92e0cb822fa603334b8dc180bcd2a366602b0da85dd062c3760625faf7eb8cf5809c0962b583497ebc96220b5f4f34b8db97b8c5121735ed32ee871a3685e4f0da85cd3edc8822814fab3318d113e9c07601f89453e5c0b22654f9309080493d6cdda7eb4f570929f4d3c7cdda3c74f430b89ee13cfc3167b44f3b0ed9e4d110c31211043570c08355143c30a143450b0c28509141c30a141435f0c0835d0d6c3020d644130c184111f2c7b61f247cf1ed87cd24fc91a24f493b246893924dc91a24d4d9b2868d99367ca1a3674d972868d95232ca1623248c328588c1231ca1623143270bf83253cdcf3e3cd4eeb3ea8ee9395cfaa3954e6f3ea8e6d3cbcf963cb4f333e58f913a7cfb63a74edf3b78f553bccede3bc4e433ce8e413b6cf5a3b64ec73d68ec5396cf5a3964a473e98f42291496b3cc89693cbcf2e25a4f373cd896926ecae60d8c3020d847d726e87d57b3c2320b24da32868da1277ccb2277410b0c681091f4c06a1f45e9f0c59ecd316c312316447f0c5847d043c57e0435e972c19e9d643c3167a54bf30c58bf10d2c30e0d243470c383451fac7ba1fa4c432498c41072c92a072433f0c3833d0d0c30e0d0433b0c383390e5c3120e5439b0c48399107c31610743930c483910e3c3120e3438b0c48389254c91e25449472478945253c91e253480f1ef880d10bc31610b44230c5842110ac31610a44270c58425628c00e628571f5c7990d14cc31a14c45370c6853514bc31a14b45270c6852514ac31a14a5e5b0c69e59800c23a19b5f37271a001332ccca7cd4e5f0c58e5d52ec31252e5eb70c59eb5808c9c628a47fb1fe8995807c87622b601b0a487620b360177e18cf9804c07203e4eaf3348ead803cd2e3465fcb26482795fcc9325fc4fbb2448a253bedfca3be4f233c88fb9802cdce28a600708e827d800c9162895fff218885e2ad8af62d35ffb26388697fdc8767fcc90e2295f530c39f517fbcd3634c8a857faca023614fc33e58ef93efcd023e28fc22868fbe3665fe73318c7a3435fe334a8a1a1c18cb63665fdf37d8ee17f6c6027f5ccb2340494b2708949346c7763465fd31fc88317f3cc223e49fcb3e58f657f1c30e1635fbf1639fbe164494b32289497f0c29a21f8a057efc08e0d04f233cf8f213b8c9ce28a4e4f3b88e4d02fc0be05f4f033f08f017eecd3a31e8d7d7edcaee2f85f1b34e9f197ecc0720505faf2868cae7eb5f030c59f017ebcbba3078da23dbdede3d7495f257895a16e47d724787d53dacf6e3da5e731da8e8171edc7a0f19e713a9cee23a94fb33f38ea33db8ea1174c5d23ec5fab7e28cf97e9c2920b55fa32c788317e7c8762815f9b27f88b13c7ca0a3c745d33ed8f8d173c5ce26485d13c7cd2232b891a2688c4a3c75f9727082797e4cdfa7de5f8f23581811d7c75e64f4f1f24e8f1e3c88fb63cf8f8e3f18fba33d8d962fd8d657e2cf123e34bcb2f29f817e1dede3e24f2b3f08f2a25a5f833328cd22a15f7f3f38f0f3db8f0d7decd2e36f5f7731185917dcc9a2284891a31282a624e5f6f3838a297dac76a7995f6737d8a29252c91e08089497d8c9aa2c78d017d7de5e0125f5b34c8d7d7d5ccc63435f532af833d3b2ce123b25f4f1d09f0e2c3828a0125f4b1cd9e657d1c28e0b14eb72808d7d330cf963ad4cbb3308cba2a15f4334e8d7d7cfc75236f8a020b25f3b3508d3e2a15f372498d3e3105f33351876a372494324789491f5c7d62505f2f2ac8ba57cac91e250410b06f8525041c10600481097c9caee7c8cab22d44bd72f28bd62a14dff2728dfe28a5f1f14486697c6c51219c5f17) (ReplayFast.packedGroup 6 0x1b89449864ccae86460d7375a0d588dc6ee88d4e531528e517b4ccb67b4423f08f82c57f5c9b27f54f430ba8f41366cdde366426f02a826d86cc07a86c5f573849f55833c24a8335f1b1d69f193c7ca1a3c7632308c9f498c7c9b6251631b2739f6d207c5862074d9b34a86e23664ccb1488cc98c5c23a7e263132ed88c23674d9b32b8d991d7ccd61d7630f167858a30d8c918c0c2928ae62f70a482c58bbce0a8bacc7a36262e32998a562d35b433f1992e3595b3b8b587ba29e8a563e19b3a3248c9626da2ea2515b3b3e1a2d629c803e29980320aca2ee05ea2e68bd8de68c082de412814e6d08e026cea2e18c2ce023b85b3b2f88bb66ce62ef8bba3071ee87c27fc63031eea2fa31282de41462ff1cf84d98bec9b67ca62f70b790618bcc7ba29e8a5627089467ca820232562ef295a2d629c8ba58bac2028b362e70b790598b8c2de41a4f233128f218b2c0f68b262df2f988f18b6c3e20d05b2b2ed814e6ca62d73838ee28b362d34018b1e3fe62cf0b782e23f662cb1ee87be275886587de1727a059c7671a1f58b1c31e1129a1d8b0c65a28162bf34e8d818aecd3a28162b70f99fbd8acc3e689e62af26f89458aac9da24887be331823a2655c8b0f98d0962cc11e10a4efb23e9fd23be8c213c8ca0a3c889392cfd8b27229bf92cdcb362cf621b2e68c192e1c12a2e1a219087c9b20879fd58a9c7a28a8c11e7c08732397629f00981418a6cbb64f962972be83ca2af834200483918a4c3e60d0628f15e86718a2c15252562870c6831619e4f3b0c08f398a0c0ae03e61df021a1dd89fc11e107627b2afa277021834189ccafa0e343eb2af83ea89bc07a0d0626b0fb84f5899cafa0d962630b6908d897c73e1e8625b2be8395895c0ae02984d588ce23251e62531c4963d893cbb6572624b02e8389891c14e567624301d810188fc0ae0e45ecb02b83890d7deca0d7623b1be86ee1b8943588dc71e1c1944d88cc7025a1622f2c1839111ec09e0d8435f028847a2ba835d88ad51a1a994fd889c0a605e4c5b2c18c5909bc26e06d622304a84b6109621f2de9e9d886c4c610962173bc8e456dee2166de856e7026217154854e6d262132f08d9d811ccae3768d95212cdd2811407f2128aba01f87e9883c1ba0498049828cd2a828620b09287420b45faf26a8b1e7eb4e5330a8e51881cb1e4104cfb32b8cf96efdc8a7059bbe0eb98a5722dc8a0e883ba62f5c8b64583a672262032048b4987fcb224b75bb32c794d962cdbb20f083aa62c5bb36ec9899701dc061119a4d700dc021119a4987edbfa10c9cd16f3da3e1119bf9681cba236059bb66e84321119a0566edbce10e99b9671c43a10c99c587dda161119bd987cc59e6f8c1be14d5a1f687843a1119be1687da1e10c99cd87bc01600d820d87ac01200a820d879e1e6745843a69f61e710f844e68361e30cb8c861635bef73184326fb61df2b28341876c6421929d11875c90e28861d32b4833d873e1422d361cb0218339871c01e05061c36ed9c8e86099dd86fc93273b61bb1258b8610861b703b80e20125bb30ed9bb186cc3e20ce5f937e489767db61af00d821986acaca0cf5f3b26d8a29353c29219c866a35382cd370cdc23718cd27ce602f32ba02d057c16a0578049869c08e254619b023809625149eb0c6831619a90b1230c9ea2304acf26da19a30d9e5a2b361a330da19f2b08c95865c9b67caa1962504acf3258ace251619b2509f2a06fa19702482090dcc3722c461933748d2233eccfa7e18d95863ca5e2d2618b2c79e457a2e16e0b482ce0919e89861df823716183021a15d85fc11605f4bcb36f8bca370617b1cd829219c61770a482cd85cc97a263886585bc28a08f82c985accb616d60370a2a035859c7360b3616308f9f49855ce423d4604b34e8671784cde67845f3f30f852d59bc246812520f0b6949d3e3ce023e34fa332c8cae4d64f8f28a897625e9f3d3cdcf36340496b28587f225a4f2b05c82cd3c9ca161fc8f35398ccb28554e2332c8cae59b4cff25e8a29094c25210c8446680425366d843a6f241b706d8251255e1422d2893f2988c9d213da4a10e9cd9207c08e206cad20d248172c7920d09ac91a2058f1a3c98f123ca8e223e3826a2078cfd205c91a255893e206826a3988e223ca8fa2205481b206882a3ca8f8a33f483b213883a2654af72bd8af2265542723984ce238520f48382e250961432ada141857caca0d2542f48482e250b615b48582e250c6017348a016366566732b8cb25994fd719c990e19a4ebb3ae8fd5855c9a23128a0a7ea421f7e19fe1084c21e0068211854cc4a33e614f00580fd7d5c9ca7d5614b2ee8da1851cbba30761432ac8d8984fcb7a38e613b30d8c9d84dc11e10961332b48c91205c81633f60a31c3a0a184bdf3a36e593f25e89761cb993d7c6c2927c6612b0218349849c0ea03c80492d0cb3a2d08a85848c4e21e9611f3518671846cbd22f18a85845c28e05782c5844cbb63489ede8358d9e))) (q (q (ReplayFast.packedGroup 6 0x3878c61955c02a00d817d538d4ea53994ee3c794e1954cbb6258654f0c383120fc43f710183f602b8399143ca9a389847a28e850d885e2161f2654b0b2a20f0a0827a029807688361c3717843e10c843a870654704a841d76add9633b9da9950c232029828188ec9c207fa2390d1c5860d1652b2a48f3a1f28eea39f652794aa52594fc7063ef653b2e2842976ce53a703855e76c653b14f854e70749633c09ede25865371d087a994cce027ce480723888ea201817594bc9da343652b112844669065276ff844e66d65232c2a0f5947cd2e37d8d7d16eccb616e651b2e28421945c1ba08265132478926328650f1bda149822c23280fa509258c8ca2318962822650b08c82d1941cd4636e650320a87c92fcc6522fc5b4b6e285726d24b8f2e3842584ce13216464ff0a087a202b83d60e464fb38087a993dc2029025dd383298d72788221591c23a3319dd1512cbb65a14f83591944908fc28a08f442f16f84b21948f82635842d088c9aa088426b26b826993cc9023074957255a109844cdd68444ac72b188a993bc57e30d8ca1540c0d254064eb053814a57164e72f688f183ec76683e64e32b48ca1937cb3610164db0238349935c0d654964d324a892614b631336889628c464cf2ed95c5932cd2236764c720088e5930de7e12ba0f1250c9be25064bf2eaa0f192ec70a58f64b721f8135823e08e31c8a86321a08d0b0c9220b0637710e9cdd84ce13216247570df875583fc31a8dd4eef314a0fd396ce5a3bb634b0dba3491f9c7e62515eff2279efd05bc16205b64b33ba8f49259c96623264af3128cf520cc0da20c60f321d890a83c64ab1d98bc9929ccd61d18dc564dd93670c83a67274f9f3e789397d7c98608d9f5d928d6061a59675821cece82180497f6cb227f6649f2ed937d926c1d624e649706f808e0864d7b3aba3f679b8d79913c5fe187916d1bac6ea913649325c88e5837c976837648f1b786fa4dd4fbf32b8fbd922c08e0ce608f8239e6a36141cb07c81c9921c6ea1be9359591c6fa59151b77d989767de415746d815647364830c6831619a647f3228d857dccfc63c49f7138dcbbe38d647b020820d91dc0ce7f44ac72b18ba58dacd2232ba3693cdc9b21818cb23cd64734b6a4024c9646f2978ba591aca762e94c7731da08d919c0a60126153268a151395c9aa39564632eaa329917c0560c941cb0a581c9839e0e622a645b25c9ea5915c0ee07e8271914c14e572644f1bc9565912c98e0a0644702e81751dcc36a335877217764433858ee18cac90e8caa03990fc90e289643b243a4372738a251f8c7e28be64331ab937138dcc1e38d88c9498c902241926190bc6ce26562531c7a25190acb222c7950d909d64a180950d6c1da4e642818e6c147fb33687f9907c14a90764233218c722a14fb33ec8481907c14e47c641b3118cf5905c9c62448a21904de42494640f2c79fd5902c9b6250640727187f6244885d650c7be65064030da87558ffcac62ac88598fecd2234996858fdcab22d263f31678ac28c363ef3218c722f563eb15b9c1d8f9cb0a0e563e32998a7a337a3598f7ca562998b498f6caf62d262df29987be29c87c28b75fab2689fa98f5c3e28e463d308e85dd8f3c4b20fd63cb0298175333c5de1738cce14c61cf3aba1cd8f1ca4e2978b4d0d1c08e0d1447f12f847d8f0c08e85761f387c858d8efc11605d63bb2938a5235463b706f85310e3cb1e3d6438b0e2838e0308b09782cf8a7b79ed16cbde0a0ad9b2d8eccb7a10a54f71018b4253d604f623a04d8ebcdfa8e15e332c79e3153dc4060fc8afa79b522b48a862218194f58dfce028df5bb32c89bb18e5c1be19c4f238e58f218eac4e21e863a70b891dd233c8ce281522b474860248a63a330c8d518e7ca4e29b8c956d0cd226d0639b2938a6e32463973498d2254263932b4a275623c25e099988d090c5ce177824214c5b436d08849813e04e6e147ff1ff88698e3cb7a108638b2b08c918e1cd2e360416f05b80498e0c73a79e60d383484057b1c9767b160d383480fd8dfc73a1ea635f8d79d2d82ac73a82a60ff32ca0fd8dec0ae0405873351987219d63770c385898dcc74e7e4623b3e98275591c6ea1b79645512e23a51294618dbc01200581757f3dfce34047571d59ee17decdf67de636b33d85d31748d658d9c11e01248ef289897223b5d3f6ff84327355c4f74f8432713636332c8cae5975aef6b484326bb635f73e8cee74f635b1ef89222656357128849a37241cb14781c98d4c96e2618275692da4a24c9999072c22e0725bf36fc844a75c634f25b898609e5fcb25d9fc98d2c2360325dd30c683121765d531e687927545b8f77a9b8e24c9dd1512c6de512504f01c810140ad04e4148049409d02a409804987fcb1e87f4f232688f218d1c59e1628c3614d63431d89e658cfccfe0b4633b32b8d2a2eda0c93eec9c63ee63370b4897a28963331b886d64d6632f092876e0b4632b25c8a258c9cb222c791c9512c6d6) (ReplayFast.packedGroup 6 0x55d91e228ba02e2c780d63f28f323f09fd2243957147cd1e67f88fca3cc8cb647fa58e47c91e634a874a4c38e9638395b2557c90e28b530f095a4cd47fd1e67f88fce3da8fca3f08f3232d8fbe267874a4c3955e2c78cf631191fe8c689ce83680ce2419fd290f95c947fcb1e47f8e0e36289062e58c21557d55e47e8e9647f555f8c6955b3e195d54c3d1e67f88fca3cc8cb63ef91f647cd1e61a9874a47c51f72678b1e92b51f33e193113efc82e479874a3ef91f68c695d21a9930d3efc2ee4c3482f479874a1d489b67db882e5778fbe48082ee4c64fbf1d2875208c9f8a080869a558482f7ce8dce26d9f6e62e91e61d0874a1b48d2a20b957a5758cb67f889aa2c78fca3ef8f3217c860633d955e93d91fd20bd1e634a98ba1d0874a1b4882e1d291f247e82327e282024c4869655651f31d288370bb931120bdf3a3739e4223d89b621289aa32b8b1e3f28fbe3cc8fc233d8c468be87c620b88361fc80ce83691f203591e147cc60624391f1479c7361d0874a1d486d2559959632da6363738e0e3849592563a0423f28f327cd95862c79f6226a9fd617c8cf6479954e31282327e5958998dc7361d28a2a27391e60bb92fd571d5c698d663b37486065f6663745986a647f55c793382ee4c492fa26c860657164cf4c582ee47f5f970809f9560ac2023de55c74c6a6324c355bb3e19f3656e55b31d4874a2fb874255d95d6571a4ce7db8e0e60a899a2718fd21fc95b955cd57290395b17efdfc67ef663337497d998bc2320869f153f5cfd61098a6e14b65773828c7a8bb8d0a95da2b61ec662b2738281989c2aa0a999a113fccb613f9fe1988cb1e778661f7db897a7d251b71da91b535ecd2e35e47df21a88621f799417f9ce062729fe5230c7f223e8bb6230a0457c4c76e2c34ebb27f88a513fceba08984fe7c4494f080894d986c20225063137b78f022ed89028c464f7311a4f5985c17280665230758f1d824c24a331a091866e19a2064c67319a521984c49295142870a1867d8a4c2360a05be36f88536167801a8a462b78ad858d940c05a940660f00f80460a782c1982e1aa8748d89981cdce3b848070af8126201818188bc4a288b66032709f2994ac072840450f20a805a94a41b306c850d1f4c09e2b983b60d841ef1f4806a24c81ed97fcef239180dd885e21603765fb12a9f4d8b6c07a8b6615729b8ca1396cb2e85580dd07bce5a07b65f720480fd97cc49e91161a7025a1a597be0ce280a0b597ad66e26545bb32d8cc23cb85ba1fb834e2c460171fc97df23f88c93dccbc23dc4ea73a98f15257ccc225757db3128cae805579f5f797da16a979d3acc9ce3ac65e71d88e8181ec66281e649b283a499250cc8225065e33838a2d977c0ee09f65db01e8271542c8d62fb53db4f6870a1c393f54f6d3da1c895092c3c2322c343472b48345975c31a0c485cd940ca929405d1b0a48d461da867528eca3a0d8484325c898e25f8af60fb88422d45b176c59bba0ed99356c5c31e0f0993561dd8766c55b133778cae368587761d882a6c458db746882a6365c2f20a9c2d974c77a05c8dca27e8a0223c898e0b55fab3149fa9973e4d27968c3e28165cb9348a05971c22e07c9f15966c5121cb9ee29668669970deb62de9ef610a65bf3228e0e96ee0828be889636265b72c88c1d96cce0e1ea5a470c6831619f59072d583ee09c543702ba2414ffc2320b14e370548e35313c19664046e769181a264146df1b794aa315949d1b7cc4e31494a11b5c6de1b594361b693fd1b5c6d61b9940196bc19606498411bac2363e546df1b786e991bca4a91b65ab8e6a05d969c83e02c880d917caaa917586f61b81a265e470356094061c095697d7c22e7d748cf0af88cd92cc9062c79d797b5c75a7b563eb08b8535873c01a14d5c0b1cd874214d5b4b34ba1cd15ddb4a15da3e915cc57270245571559db17d4c3e67d45f931ce9f911f3c0522a3882a24c87ce92c8b2d968e5a270d8a9e70b65a32ab8aa2785659f08ca2f5966c58e965c6321e865931cb851219a9ee212287a1963c6067d8658b25d8a29961c9ca384a2ee31ea57634365831d287a1883c24a1cf9ece1e882d2883849e25d85dd95fe05a2a1654b24388ed2c3c9ce234e54a94240bf273824a3358776833a50a2c389f6289899623480bd343cd7e3428d0e2bc9fed95edf827d3657731fa5732ac8d0995bcd223758d9595ac4261cc8429959c8a225444cf36c84ce2fb4abb2ae87e920ec83a2d565632da839603089950d7c35e0c9603f80f8785703c11a0b15b830b79379154c0260058101153c55215b85721539b81154e562154857670365636d185566d3655f009801603e5a1f687844e10f99b130ecc2e30e8599956ca960c9450f16a850d841c3a20c940e7275994201280e62174f2b1d28f29541c7527e449637b78f022ed89620ada3114fbd2ea0bd82ee0b7951647593ee8c6a32255095061a992e9387ca6214c4c6309ea10609c41e706c893230a81e6)) (q (ReplayFast.packedGroup 6 0x421873a423a31a531473b1ee9082421a2fa8c78a7a2958cfa3388d56325858220d90724058a12085873a3f190911ceca72299873a3808d2619a87a61258be93f1cde63388d568bc8fde26c87ba8be8c461f08cae348a0b23f18fca64b8f323598cf62e58b1e229891641f5083405908a420908d422c92e405883641c8cfa33882160088a720118a668c68e0e7e4820e8089092075cbe237681d5420ccfa20d9072085a37e4249f7282c4d27380a38133ecd263e18cfa420907b40582f641e50830ba91e63e18d25414c7c2248a2b9401cbb63788da133ed00620d8cfa407c2f640c4cfb33e82f647f50073498f8640e88364398cfa0bb8ff53cdcbb632d8d95366cb267f44d273668d253b2c2928594d9b366a2e64224d9b20d90f233ec03e00ca59e979817d20dceca20d8d9a33ea31a349d0060bb905933ececa20d91561a99059217c9d61ee87be216885e03da2e120dcd9a20da60618f8de63768cfa418901e41a4cfb376863e33e901e0bb900d33ecdda379900a4568f8e89848373668eca0858022011803e00c88363498cfa26c8f3640a94c694c90621eea2fa31189b641a8cae82c8fca3cc8a2633d8916881504b1d0824a0b485ce1e8849e05f4f370858d9a20d8eca34982ee33e4d278c6a2f24538d264548bb682c8fce3da9f364509131349cf8e44b4cfb4008fda53186a64024837412883633e86a63f64cfb24b8a7a3b28a5620d8d563248c4a3498022011904a08389a236682161a98f364148e0241a8bb60978cf93cdcc4a3c79baa380906920dd04a3668eca42088360bb900920dc02224b8046412820e3668eca18f821629c8a66383901e2f88836075e3de42981d6403a2d23cd50a76e69ba62c78bb644e50834188e0e414cfda0088032808a3de410a206480504b366a31a085904a414915a4348bb68278fce3da9f364509135414e31a3e39b3a423504b36686a68c2906a3c781ce6ce9f8a08c9015407d50647847531d49ecd366d04a366914608582f61a3906247f890237c9fde41a86e28c48bb63d7a5b6307901e2c5a2c9412ceca4149145409cde24124f372ed9e45366ceca4518216366908242991f237ca3de18f8a16008804600f803234b8df69838d1a55590428818fda40987f260782263cd555737d8df20bca2d23fa85fe77854c71ee8022011a31e8be8c8a08251f347c9059420c68e7f79081366d1463b28d9a414c2f64164d9b451821636690514c3c2f2403520303f80d66554d9b3668fce3da8bb637c91420bd904147fc2fa3f651f30bc9005479c2de40e51e334ba60d452e31e207a2f9451d14643a903a7f786a644851470858eca446912a3768bb634aa0463f38f6a45091021ee80221f0803e245814222a51432c7a4f144fc74e1e9510b8b19a1d42adc9216a9dc515cddb215c856676c4ecb42a8eca3a591221a990393b2ceca442512f6ce9085442d0aa3e190eb3fd82ee40e50d334a8d2645650bf0bd8fd942ace96429c68e420c2f641850530bd9069412c6e2367cd2a2ed8d9d3ffc2f24144a833318a81212cd3a09a4217085910a0bd90490b0c9c2251426b0a482c1085c26a085914634e90823ff82c2412829221250834798269085c216412484b0b69081085d1fe355826a085914229e8a568c890828bc913e32490a68df9f7221250a700880468c5a59a086484b45290a6212426b09a914643a86a6412426b09a914a3e391f109ac216450a31a3ff920243482261818e0e47890be32c804629e85360088a1a41290aa7cea02244f820e44b9f7609a494f270894d480d0ea480a31a4c39049480cffe43a904a1a9914638382da94d9081478d0ea1a590492a0c9ca8d642173a5821643498ba2a08a5629e8ca27d542172a090be62e913e0088a7a0118a564788ffe08581da17b8e964518ca23159b89478ca8262e802201191e28b5a62e42051e32a098ba29e8a5632880220118e1294b821a7f24a8347890ea41292022a0930f1a991452a0c04629e85362a0a575480d04a8aa91ff0bb8ffd47ce2d642051e347891e78c89b3a42051e34128ffe38482da1ea873642050ab1ee81ce075a31e44f50a7452871e4344fbf13b836a13d4e9b65f8cf266249df5b18bbe56b496b69a8cf26ab482f1ca8e9a10445bb7a089d67fe45b72b4a4ed13fc96a20b91e61d0874a1d486d27cd956e57090a642a8cb62868dda80b8fca3cc8cc23ef95be8c69f6e38391ee25d899a26d8a2e089860613f9fd62779fda56d890e16d95562c58c46531891a2fb84fa16e8d7e8789fed3efd1e620b874a7cd86a64c1496b20b874a56e48372719f6d20bc74a1d4883620b8f86576482f1d2875220d91e620b92028c695de1a9931920bc7421d2875220d957e32c8b1e33889063ef899e246882e47986d20958226035896a573890e28b8e0e5714837478874a3758dda55691e23a5a31a1d28dda20d91f9478cfbe47987421d286d247c91e255e91fe3e1957547fc84a32b9f8647d51e3241899e2048e968c68e0e) (ReplayFast.packedGroup 6 0x3728382567909e5018bae2918776746956a14d837e56043832ea898227c8dca249892a2ec8bbe441946a2918776746964e14d96760dfc5025ec406701982d6000979a261896e13c879a0f5970e0a082662ee91e90bccdce0b2c96e28a406701997ba25b879e28a40672ea82d627d89f226186d219d82ca0bc870e0198bb65034067000979a27b897e23ca5f204580650bccbba50042d7000979a27d89f227b897e2608986128a356127849a23c975a5ee82d619d82f20ad945214194610bcc0025e6849a12797ba5d682b6000979a24989f627c849a19d892a5ee86425ec85360e0837e0bc84e2261849e0b5897e27b84a223c97ce260a35614293e652683be43786a236497c60d9949638297d5142c2f21388986000979a12789f612682d65d684a25f3898227ca35622f97c214193f60ef83ba11197c65c39736215904d141c0025e684a22ed97cd0bcc0025e6849a5ee878e27d89f2261849e0b5975a25f89ee12888f25f389828d582b651a8bb651e407f068973501bc82a549406327b88b1000c55e24780022ab8aa22a597be5f297c6228807e1429735000c4465cd82f216a97b20c6800243a970e06a97c222790dd000c3a201885065ef806e5d6835e5f380020bc85a25eb898625b8a2a150c4aa1e78db280f42f311197360188e723b183a2247892a1e682f2189976a095a4790bcc79a0bc45071418065142c1a25c3450739d8e420e8891e022889a5f085065f1807e2ae970e2048056027826603745072288c0e5f2406325b8506841806e01897be5cd889a289400300085072ab8aa25ef97ca22880671119735000c0023a18ec639f8e6e26089860d385de14297ba16b83a2247892a841804e019976a1e58626095820d000c982261834e177850a5ee85ae0e8891e1418e2639a800226e83625f18a32841806e01597be01f970d000c3a22478002027a106956970e2ab97c601f97bd142c53a150a4d25ec45075ee85ae26089860d385de0e889f627c892624a855e19d85365ec8642141850a0028a3943ac072248892a045a465439d0de5e3843e5df50df11284325f250db25b8a0506cc1b238f48db236844e10f9a01236da4210e9cd5201c8e220188d9435ca4a2938be500cc03200f8175236c97e2368a05434c12a05d50cf08e85d915cc02a00d8175155c55615c457715d856215785666d350c7197a2c1316c3d631650b706f820d42bda4a68d50a70a4a11d428c14a9144fe301190a62438a2e2898e0227390a20be8fe1429c0461ef87c229c8a662f9890e238509320a9939423cd4692a47031b58701160c1aa160508b376a09d421c0e28d25083378a50d41fce067ee50632db9f2d269c9a69265053374a07d2fcc4c22fc504b8b780452e3c1322e3502b8c18045407e4de53d41eb97581e93e7c9a23e75017376a339403c29a61c500b3749b413bbc9a23bb50031bea251365cd963ffdf7e8054ffb0e085dd3fbc0727a84feb09880dd316c0ae88b44cb1328c593f7dc227058ce670743230c8989e3cbdc160ed9bb5388c46211d9ce9377d28e0bb93c116cddae16c9dc133eccfa71e9c7633eccfa63c83b67554cfb0ec83ae63f4a7b28189860b24a17293a155251c316005803e04a9e8920dc33e0ce8a4e00584291eee546107828e0b3473b01ea04d160c1a268e42f3097862509ad47651b8c4a51c41d72f7a5d1011c0460b781d5089e40210941d7075903a0ba8045085c9767d341d76ce804733e8ce220d82160088a720118a661ce894608990320bc90fa16094c643b820e09aa022075426b25188360898fee40c85823838269160c22620d8cfa1ce89460bc90fa40c8fee43d858294890ed160c836089821633e873a25182f243e90323fb86c642d89b21eea2fa3118a161ee8836089a31e8be85822518fee1ce8cfa00f80321878606439904a4314a172eda1910bcd0323fb8f8e09ac2f243942271ce8f760858cfa1ce8946089897a0a4905209a8f8e859814629e9f3628a8dce37782ee4038a163fe4ddf41a9042285cbb62854a7b40282ee418426b09a894643a426b33e8946388873a0a4905209a8dde1e28ce238587ba0088a7a0118a567ce820e3cb8c926e34f2f3ff900109ac73a3518269377cdea3779159089c73a7da8225388c61e17f8fe9089c73a0a490522518cfa338a3e226689b60899f4a7998ff644890ce444912a1b4a639285c7f281f8fce3c397dd089ccfa338873a8f889b6271899a0a4905225182168d09e661b4822637a8a164358fea437861e5f64a171b4878a3f785fe37a8022011803e00c97da40082f240a4227285900a45390da42b8e2244d915a24682262f087f23cb8fca6c449471ce8cfa3388232251901e2739015407c73a79c89471ce883633e894640790e53c2cf0a3f288c1251c232273a35a3388a7a2998f8e8c690fa33790f68bca31643b81ce3c745877ca8586251507315e857e25450173dda3e1368cbc21bd8da13f7d12a4c390693f1df32349c9927da473b41e9082)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc23209d4f477e1905139dc9ca384a1d539bcb1e2418c1d1abc2328bda30221fa54205f468b1a286ae1a0936d1a2d3361a295f939ac21242d858d1c0c4262e384220a68a051b5c6d61c08e6a1bf87165134e6b92e9439186d2d21869351396c4224038425390dd027418ce673d4b372cd8d0938fc76a4294e2704a817d34fc9be1fa4c5b37992812eccd3e3508bd68614baf328854d2c2c2ee4664ae38178ba62b285552aec5768ed85552a5e102004a17d0dec37a1774a3b0bb920922fdf3a0844753005a0710dac2ee090c2de46741d309081d21a983691b7c2de51c46bb0b7942117bcb0a178436b07482421ae8d460da86c657d436b0da8d460908f8e8c2941e0b692050dac1d21b182430da8e023b8824245a81d2351869a45c436b1ae932617b81d1090cdfe07486ba34f8d2e35186de4c893264cd8e023e392a222f8cd61d1875218882424b3836a4bd870a7ce8c9a4cc8c4a78447531ae86de4c98e020748d2e94c87524cd48bf1b786ba4c98e024cd81d234b931e181a5321d4d3323128c9a3799de91b7c6de3e38d2e1d48c9a095821222f82e207692b922fc2e24af475394c86df07486ba17bcd461a6935d076c6160768c526e241d30748d2e17b918a1ae938a3e382e24b045ef3b88d2e07486ba3809389074ca0207485ee1d488be1ae8d2e3518aa117bc1d21ae82de34ba30a51d41d32b88a3a380a4a62ae8a9622f8d2e37fa5320848c9a074861617b9669074c1d20b686de6e24ae32ae8a961ae8d2e0b694752aec8be1ae8d2e3518f8e2a8c6965a04a9722f8d2e35186964904a3b0bb8da61ae8d2e28e8a8b3b8925928ecd2e36982ee3b88f8e28cc2de46b48bf1ae8d2e58488be3e3943122fcd2e4ce88be34b86ba8c29611248c2de50c48bf0b692151aec6ba22f8d2e35188f357f868a4ce48bf35186ba14248670ba92a11aec6b21ae47cf0bd92a91aecd4634b85d71a0a431142c6ba1a39321141c90e21da09a80745031d8816512ec4be951438312da5450dfc9262478d7632443638fc8d7616742ff0bf98190c9d77a608893260542ff6088cee60042f30c589262488b7a2b28a8509fcec63a141b3260898612e84c2177407f2db806f2b08d762e9406760289325fe40570689705014c98625b8281000d7ae015970e000977e27d89f2261896e019881e2b4976a01483428e4a1d2004973615f82ae5ec867a5ed827e098916245c83ae0f18686190979a5f191765eea2961cfa259014c0565c380025df8066207976a014839e0f283e65e697b65f1809e2b9806e5ef882a3fa8e3e2a6836216885aa04397b101bc09e000977e207976a014891e309a026204853a15f8fea06c97b1019c056000977e247897e260896e5f4806601b839e0f283e65e697b65f18d122a38cee01f8c2621a889622697ca113973501fd7c62b9970e02780025df897e25b97be219805a20a8b2e3d18f522a68e420d880de17b85aa587857a5ec406f000977e02397d25c3897e260896e7af83425ef97b62af97c6344886633b83c601b40675ed80565c3976a01480025df891e261896e098827e019839e0f283e65e697c60278ae62a38cee1f397be30988123964067015970e09880025df89f227b891e25f89827af97be24c91d20eb83c65e697c68a594ba128a3565f388f24a28bb649d40575ed80025df83e227d89f2260896e01583465f4a2da86c83ea2928aca15e97c63448d865f297b219e8cee35895425a883b21a186425e696d65ee80ae88f873e0e540575da97b6000977e01e83e2247898225ba2da0fa9ebe2b497c65ef97d2344893233b953e0ec979a8d3a281000d7b65eb855e000979a0c4892624880665f38b06316970e01583ba01f878a4378b6e2a18a8a2ac8ac20c997c65f48e7233b8ec609986390b5cb6e2fa4067019807f0b584ed019c2f201982b22ea82d615780025e689f627c89821e797ba37286760ad975a52e97c60ef82fe0f5970e97c811601f42ff0ac8982261a24a4f685a217594ca1c494b50bcc2f25f540672ea80025e689ee25f82fe23c94ba5f185022ea82fe01982d627c89820df8dca1e784ed0dfc0025e682d625f89ee23c94ba5f183be0df83d613b970e27d89f227b898625b879e0a08a7a09991b10dfc9f627c898289284f21e79f0e37293f50bfc0660b5838222f970e0ee850622f970e0ee80660e0850a2ea82d6000979a27c8982372879e0bf97c689ca0b64f38bbe4f942ff22f970e0ee805601982d615782fe2a5a55a39a879a0df48bf01983821428baa0b580025e689f2260a23e7b28afa5f183be1418dca82d879e1e693dd142cbaa0b580025e689f2260896e5f58dba142a23e2be97c634583be33c9545142cbaa27c898236e82d65c383ba141d53a2ef94c90e0c0025e683da5f18382140cc025f54383000979a0f697c60e7855e0f5970e015a55a39a8a960198baa0b582fe27d89f227b8982261896e0a0879a099837e1e78dca29e91b10dfcae22ea89f2249892a26089de) (ReplayFast.packedGroup 6 0x19f421737d82150dfcac20df5383087938107fc9c207f54c712b9f8d524dbe214a501f953901d2a9e48282141e72a981e547dcde647d54170339b1531dcb2244b45ef65088690a1c29226d891e144824a1d6a5d60a18d4a31d42870a18cda17b4ecb8099149387c77a2ec4ccb93a94160549491323d66e14047e732387e1081c2061f94c672ed99652f2cbc23b24bb32ec8bc90a1de8e0a18a852f5ce067ce41ff07f87e52a0ccca20fcbd683e41f708ca23a790982a24789ca3318a825919f068009eaa07d816a20f8c669698e1e17654bb08c8a825919f1152dc8027a945030a487626918501529de8e95f54a30258861527c8e601145b316c9c8d525c62e2e946eb3788dce3b8929105ac232845816a1ba804912cc4b20fc46eb48e86e9523c9022eda31243d546f243a03950fcbb647354338259fd150ac76e7c2541334b9a063608d7e2e7a3ee95e53f707ea5dd4efc90e807475f092875d4d3c77a075a16e01191e1075c77a075817226482d14aedf321da89927e9467f1da829219f52872218a054a0c02a08ba0f5165c20e165520f298920d2f5cbde0118bd548ec9f60b1520f29b8be905ae11605a8049450c96e7e7511323f96b9443cbbe3b2c1528054cd30878cd2346c2f65b24cd30bd8d1a0878cd25b48dda273920e34689ce0878cd25b48dda0b7946e9798a2659e8eca5949fe23f38f6a3769f3624396aa45096b93b2d1124439f11334ccd27f78d19334cd1a087a442346821e2738eca334920f5689f3628996aa23d890e2c789fa5ae4cd30878d1a0b7946e444910e1de8b0d2e0c29237d876a7de9e7a25d8982334a1d62e051ab37d8a2d405c17279f4f8b2418f0a3f089b13b2ceca37c8dee5bf4ecb5b28de65b349b326c80d67e84d1b0bd821e0bb925127ec7f238d46cf1dd824a3358916833a5ee0b489f628086ce3468a1e26549e727e89fe19c421f0878dce3b8821e3e189e63b282ee40549e73e289e654194f5405d3ba4ed8dda4ef95065324fff13fa33d3b2c21e3e18eca3e38de648393b53e2d28237692893d1cbc20548ffd3b2cde63759701087c21e8df9f3650a8f46273a31a8c88a263b294a651f94a2241890e2c78a1a32b8d224fd948d3d1d42a0878f4698794c64ae4f4750a9f36087a37e3b292863e2934e59991824ee93be4e5a58e48e8f453b2df363e1a37e5bf970252796e63488f767d28eca598897a0518cb6289890e54996f53e2d42a7cd821e8df92863e29f4a3b2897a0518a26243901652e966634891aa0bb926546ad5260bb92753e2d6667cd91aa529947e528943e9638f8a3cc9ede3c29052918948d4a1d42a7cd821e8df8f76529947e52892862c7993e9648a26504943223da1463db905150ad42a8c6949550adf363e1821e8df94962738a2624382de4ee93b64ef93964e9923a3488cae0538d9548ecbaa2eda32a4e9421f087923a2738ee28c6a30a2898e125a69f365a788f624396965a28a1a3488cae5a48b1e4fd523b087923a0bb93694a1d4b650a50170bb9285087c21e2738ee28c28a263849f3623d890e1a79015087c69e087520f4839281531c2ee46a421f4608f867cd94c608793be3e394c9531d4c646055272ed8d95531c6a24ee8e0e94d94c5450cbb645050174ef93b64e593a62868cae2c78f0a1fc98d640554f746082de46a421f4ed934e4e58b1e087438f241838d532d182531c2e24ae54bb0bb928952dd2ba1b194a1526ce121ec54970b882de460545385b815a0b454332ee9411508cabe2b48d11262c8762f7898a83e541f32f8dc9316c17201149e73169285278c9e6278512f44b9541503d40e112844e672540f6a9844670f54030ea98b54fdcf0a2ed87f277449e3278a0c93f4e0ca2788fd14fcd3f25be8bbe57753f32eea24d09dc9ce09d53eb0c5831a1cc866923cc50a4fa45d71ac85d5142c50a23c53eb57d96121a993254f9dcce10c9bf54f6e15e2068d894f4c43263153cf25c89762c4533376a9d614c3cd3a19e52ab68d843a73248e31ef87c22388045490d2426ff843e6f252431129d3d481da2e1139d59399c51e39952030478e5e310e53a3604c3b34e852231c8c3a31051ff047a56947cc91e281446f000981211b9761479c02a0048219478c15a7a251d3270919946bd1ae096825e63351af62182666d8519b8099199467d19e6d89d021569ce1467d19e6da8546739519f15a854a6d7519b8669f29456c0360068141455c01686b51532b4a129453c07a0ce5147292a065085c21628a513b09e822e8d1513703593e1132ccd609285de97b84ca0b45133080827144bcb1e54a512344893f544ac74693e51234fc8f1e4fa51074768f1e4744eef7828eed43edf3a0864e8f2988e8d43dcf5e30650f319a9f3e19d50ef3758dda55050eb8e993f5429c2de4bb509f42790a6464509f0b8909d437d1be0b893d5429c2e20bb9299427c2de45849bf26f9f293dcc1523dc504f2898a2e2728e15403d2ce0b793d13fac9ce8364f5386d8271)) (q (ReplayFast.packedGroup 6 0x6ec94e62c9961d74fcb6e2f85ce732c91f5738c1fa09c9c9301e80761675c7b31e9c1d708c7321e85b8f07e9b8d366c0da3665be36f88271707c31a7f15bff1d291e16f8c27a2758102006807a8d1523b2fd9d810e2e24a48e83896f2c2a60aa99a96eac31a296830e29f8c9216350ab2ee871a42a9db53f5cfd643c5ba70bda22963cc76a63c5b9b0bd86ca1a796816b0da6e33b9ac16e3c32a167599b177a1f165fc2a666658f33f1997e74656d337598f1527c11a527557f21f957d3ecc0865b4455b1bd8fb1079c55a0795b8b0bda4855c3c3d65c35b7725291d11abe5e61ab513b3aa9139201c80623a528324a928127ec90627e49b324189b117dc2f617d415b05c804605656df094a3b2949555b1c695595b0deb68e38422107a27e04b88b2293801647c87e9305cf5e305547b915934d3a9c4823a988c94f2d5ae28148d308c88d14b1d2c60bd947932fd6de0bd93c931bd36e3dd92bd2a0db7675c8932767483f32f883e31b8a8119fc31a0c5867e438550732c950524bc25624b96c124fca4a24f461b5f7938517dc61a17d85fe4ba5b6b0bb92496d7c2da4b0436b0bd83696d3cd2234a93715bbcdd65bb56c30848c9a07646eb1ba925552bc2ee4a454ab37993c9433ccc643354774f082f65b553af4eb82f65b052c351d82f64b052936d3928e3759291400d4ae52a493720a89353e0cf8240054af37594ad6d3cde63769295230cdda2305b433798b416cee0ba81b5b2302c9ea53e9c9b63e980fe02a80b27aa5b1f2c58fa96c5df360415b137cd9329559d56651e592f0bd992d4acd4660bd92b13dbe0d63d74eb30738eb13cdcf6e3cd5a6b12882d5692c2e24a855cb57292bd687da1e4f04a3328c82ee5714a3328c9189691d3c20b794a9313cc4e6be586f96b986d3f4ca4e86349df3f489dd63dda3206898f550ecb9a8135003400a2325975003400943968de43e4df5a1f4ce81da4625a07240937d65fcb8685d59670bb9231478e16e478543b88d94395f7c2f65f75943273a0ed64fcbb645f593b0bd82ea4ad592f0ba92c563ec906035811213b98f9258cbb62588f5e88658f32ed890288658d72978a6235456e37cd96e162ee49290f58b70be9189160c58263e81a6610529f1be929d61cd7d24e1582b4e282de51d581f0bb925d602d25a0bb93895f7c2ea4af57db0bd97d70be91855f4c2ee49557cf03480da49a57cb93591d55f1d4f654b43932de848a0e497b22e957c309f86255ebc03a5eb57bf2db9ef921acb0221a549f456829d370c7be1f0949d11fcb7a0c59f82370a50611f57b32de97b28e357bb009a14d5edc72e1cf84215eccd3a1c057af010829d31acc6a7d6579b5559e695b2cac295c43932928a4e5b283915dfc0128a7576b0479eb9235c4ae2358a953e5c0aa3e5576303696b15d6e0c23604d0b2af8d095cde3ca0ff570f01ca3792dfcb7e2f9570397a9ee514ae1f214a56ff065819e04456fb36ea506946541b4289419573d5ce4e256f77ce8c9d5b9cd528e8a3ba30f859284a56d389e833a0d08c7e342490b2428b49211c84682e56cb009842555dd5761014c3330c865e56b569f57e929d5a6d46e25ca1d55a5c08602588b1386c12a02dc17a02d8e195a4c97225d8b1284b568b2728d1502dc0b605e4e3303595290e0c382888968a0a48e315a2c4b691150630c59e8e94e48432db8ab22bb83ee13d906221084ea8dc88e62f8566b0298101599caca8b6566345880d64b749bb16b89b9594c8d67a65647927938d575d5d68cc93761bb9341575d35e4e387064d1530b5758bb62ee9309464d24a03691c544dd13646880da46451370349135501d406052a245501d46a054940557ec14a0539309577d2be2c792b1576cbb64ea55d74c68bbe4ec55d31cf87a91c4e48e4d787124e355cf4e18c4a4e055cb0b891853d0cf424ab82fa45755c74b082e246255c309285ce9758f5602e82d156fe43e01155bb8be889679055b78c5a3ea7e255b32948a6e2e955af2e28d51568c9468ec559f3dd9655565c9b690f55930bd82de50e558f59e967e3129681090c2f6090558b79d8d8694e9241561c20a945a39555fc87a7ada56a279557b01ca062050557701ca0d155cd14e0ce808e09c4ffb3368ff955ac906580556751c946a0889465512c0d6034950d3f4cbba2ed959d3c2d44a59d49af23e89ae32d8bb61fc8fd1286df3658049e390f9675088ccae2ed82221fc89e1088ccae2868b1e3c287f2088550717c95050deccda0de4d0332c85fe340555b32ba14a7e19fd9145c1f2145a035555c03a871553b005953954fd0d614150071bb9005230c8fa2c788c1316e50a3168b0d54ec87e8394b4324095391f7cb42245a1261f7553b2c789f92fadb226c791468e68be9541ca0e0779fa9230cbb63078f5e3c09ede2304fb34208bba3ec54f703580da477545303580da4704e3708e80be1dd9451175c90238d41e701a81e507dcf7607d450b1758509132c77613254cb268a63119fcd46) (ReplayFast.packedGroup 6 0x2c99399082dd8e1139a3d06dc6ca75c410b15d853a1559e5a04295b215d820a004853a024a2fa34381b625e8cfe17a8a2623d8dce7f78e9690f89161af86aa4e1937a4df82224e34d0f08c821117ac10a15d853a1559e5a17a9f5a56c45eb15d853a1559e5a0428e0e56c432319487a1042c576082808214e810a155910a198a5ce14e810a79d857608280921559e5a29880120208d0e01d8a52442a5262e3897a28986be2d389163e184e22d485ea50383223704b4f1b086aa4e245eb949853a13d8f862d3a17250386be17a8dc387f92e9343d10a0e6848a949420b14e857615581be3438209352c44a11399bd343cd0e8be8d49052c14a4904d4b008853a00b857615581be08d91560124d0f008853a00b857615581be08d804a0429e5a3528d0e37080222618a067d781324424dc315d853a155810a7968d4a343898638a4d0f008802e1958ece08d9585335c3ba6374ca35f897f25db49538aba19e25442bb85d8a7a0ae9e65325cb0669a4a7f0f2a275299c79e2994a776f984466884a672998a7310c843a675454f15399d61139c51153c44a1534a671e7868368984466fa454f1119abd152c25a6674547097826660c43130c4856a1519db90c4db9e6df854a6e141770bd905500eccd60c4831a1dd824a178402f00b9d9215382f600e817637d8a6505dc02e05d9d91153c03a00b90ba05d802e40d90ba37d8a7107ad0360bb8ff100ec02e00e90ba0c5831a40d81ea41d86c61a5911e43882924c341777ce817507ac02e00e82de40d403b07a803a404802e76482f605d891e26d9e427ce8dce153a43e411454f0bd83160c3948e2e5910a1ac8682221905e8c0902d05dc30e010801e0c6821a05d854d07ac02e07a403b00b803a07ad1260bd906500ec0220c5831a1b4866a00b8a7e29d8042007803a2968c96438870607a90c9325c3160c686d219a82f61b8902d2ebd0da2894a731b1911d299c6b241749eb0c5830e094417729f8a5a3288e96327402f29f830e010801e296831a00b817627a9f3a43e8bad27ac17600b8a7e0c38a5a0c68e12325855505dc9ea00b830e0c681761e7855629f8a5a3a596f505dc3160c3825205d924127ac3160c6866a00b89ea1af902d27ac69200b4177227a5e1052c79e766402f00b909a4fa8a6642c402f00b8a6642c873627a402f115803a00b906e05d814a29c8a760c5830e29690c22e98b9a6bb4a7341b82e28c68fe5299c69e4084a574bd82f655448e386a833a02188d9217cd3a946484b1119bdd1f0d5ea57b95f208895e51efc6ca1a78e0e57f44c787c9fbe87383410b9c02236296ca2728d0d011c01208ca32291581fa6f8403f4d4936e7f893c5008ca560088a722e9902900cccee7674023011890e56f884a00c90be37088e213184ae008907a56f884a00c8dc223884ae01187c21ef942600f82f60b9906900fd0be56f88e2212803237084c612b802239d911a217a2cd008c02200f8e0e0509da1217d5be212803237088e212b8e762998a568c6885e2d2a4b244046fb2419d790b9ce760bd86fa0b99d663f689062179041212c84a0118e0e557484b011884a56f8fba3f882ee90e8ff53f8c04639d906a416903a40c90420be86e20e38fda3f889ce08c81728cba3e12f7cbde08555bf011890e46a50bf373955e0114e7739d95be7848ff742f8ff5784c2ee39d82fa40e4e7739d8045768e37669355bf27695bd737dcde10f9da1782c89e2885deb27f891622a5de321e862e229542331f94221675dd772483fd774c9ca90f5dc708ca239323c4163235d9b7669c5210f9be9766c4321129d41404c2f60ba901159fd67e0bd936d764d0ba0bd902164dd2de4b892ea23092f1425c2ea4ac501b42582f640652cb1af86921aa935d48ed4c20bd92c92ffd23a75e9d8e2ff9d9148ed23a3038c06766523b48e9d7d505d41664d9eae6285ccb10f9ac96b4dcca65b844e6b45ccb11284466635b5b10e9b5a24c9cc966cd9b268283be6865db71139da176cc49213a5cc710e9cc576bd1ae10fa04d76acc4a3159335760e52689f924175cc6c21a893216dee5267a89241161debe16152fb2af99291bfd2fa1bf934117ac5ea4c786124d445eb17a86024cd54332c994323675b4787ba345157d1ba03594d914fdb7a157856214f9b455a7d69e57e81524ad561f587918552ad4aa4db5d574bda0a24c85c877d6a1f1644cb265ba52a37219dd60ed9911042c5560428575402cc4a40247ff4c7871e4a840eb03a87fd6ecc0e28a4595f4cf93364bd838e4ca555b16781be163495f23da0c50d4c6020d49ed21c6955a2578fc958dcd463b3867558bc97291252470b89245510c2e251056277cd8b552c2c2de2c254ab37693754d6d35a4f08dd64f1535b37694a94bec6fe4be870e4d64d5f357995d1bfd6261bf871a4dd56274bf87064c6561f376918d400c2de4005563294852d412d62e58d95622d09625374ccae3488dd231285d285450034008de637694b100cc03241254e7))) (q (q (ReplayFast.packedGroup 4 0xa1c0220a1416b0088169140c02214050fb0089f11430c0225044cbb0088cb92cdc0222cd4f530088f51059c0220594bb30088bb12c3c0222c350bf008a42142ec02259b508f008908d42cc022961509b008a20d2a9c0222a940e700880e541ec022823501f008901d3e4c0223e4506f008a0a53b3c0223b3506b0089e89419c022846505b0089fed3d5c0223d550570089f81411c0227a350430089e912a1c02279a4a730088a85012c022012468329c8681174cd2232b8c4a17491f540ec2aa6aa5033724966639aa3f140ad00a44b50238c9926a2c991d531bcc6e4d44dd31888dd1404d2ce1b092ed402cb226444ff7282900900cdd8e00c9d59296ca5a91a4ff36259bae0eb9bd13f8c3a23f880823f983a71139c1a6f083ae62a43a311283a664683a263043a70ee83a67234fe30088ff63f883ae7068d4a10f8ff26f44fe30089bc2113843e3f88ff26eb4ff700898aa113843e3f898963fcc3168d94fe73f8844a61683ba6984fe360d99ae0eb99bd335c4323354fdb3f69c3e10c9d2d3f6c44a10f9bdd39dc3b266b43ab0ef83aa67743930e799ca697974a10c83a266c839267b4dc378a9ca20ec9dd9343c02258d4cff6fe844a76345eb0e7a1fe) (ReplayFast.packedGroup 2 0x781843e74453eb10f9cd1323c72e7c7a5967b8452707186628d18525008c022323416f008816d057c02205751f70089bfd234c02223451e300891e1475c0225e6447f008847d44bc0225c051270089691418c022418511b00895c1440c0225294e1f0088e1d38dc02238d47df00887dd)) (q (ReplayFast.packedGroup 1 0x25d897a20e84ea1d2873212a849a2c4862e3628d8234d90bd18be60a0c38aca0d0905a005801a35f829e18b90bd509c5ce7b1857a3aa5413) (ReplayFast.packedGroup 0 0x62f0c38e0e7db8f86978a60a1ea87b225b8972)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,14315832778760),(8,2309217870772898178180),(11,92323),(12,8601235770897004),(14,34273576607),(15,3527912513830494728220),(17,6803115093078661),(18,11152187264132),(20,55390856),(21,14519709476877),(24,31730796684),(25,8599512928251925),(27,34558302954),(31,34558303981),(45,4439156316484214410),(47,17548074106521),(57,1922089185056257545348),(58,8177645701649031),(65,26887663753),(66,16792023019061),(67,32931145381),(68,14317174956040),(82,8316800352209024),(85,1903155066357981917199),(86,6168419049741956),(87,7294318956584580),(89,1755598917556950869124),(90,1163698137837200065761924),(91,7295212712435332),(93,33328787521),(96,27694546063),(97,17073763356869),(98,16930540704391),(108,16452322942635),(109,48851069),(114,25146241683),(116,66975412),(117,34279874207),(118,8595173534886425),(120,5640338248188568580),(121,4370911592198165),(122,25812611136),(123,4121320164962325),(125,17139786137241),(127,55915141),(129,29046958725),(130,16248981231720),(132,28501422229),(133,66976494),(135,55673428),(136,1995009075275844591177),(137,4221961328801960586),(143,41756302),(144,13215385795096),(148,23666968716),(154,2328764796420014506014),(155,12528190827145),(156,40183944),(157,21380802696),(159,160551),(161,8036699231578783),(174,17207031068319),(176,28639834772),(178,131283),(181,16455824940206),(185,17626208528546),(188,16317441463973),(191,8601235780072044),(196,4403829000085991989),(200,13288004739243),(201,4403831274281687125),(206,24203315844),(207,30648914085),(208,30645766788),(209,32927468181),(210,30648912516),(212,4512343255703081),(213,10347922430381574),(214,10351222040580135),(215,1025597568283200200196),(216,4638442456232577172),(217,17074301029544),(218,25811300381),(220,4439931887864602281),(222,15899748553366),(223,17694255864531),(224,7402622468038282),(225,17486887373998),(226,3897525613549665942),(227,8743633058863),(228,2190124752111453360652),(229,15829951401606),(230,15829952974470),(232,16240112325157),(233,4257249942263056397),(234,5850240597117452),(250,61164169),(253,4187445390393037476),(260,10492234943714826),(263,25010198154),(264,31455796395),(265,31452649098),(266,31455794826),(267,25682597543),(272,16105368540839),(279,10351220562611727),(281,4294123577359228424),(283,4294863827322305583),(286,10351222039006729),(287,4620674420414961295),(300,3446954613702740104),(302,25684432527),(305,4404043547412097704),(306,34273579167),(307,17693037657743),(319,25954172462),(320,4510191152239551620),(321,16248453832392),(322,33871718465),(323,7224818159113),(325,12599999410835),(329,6415879500805780),(330,8601641915344548),(331,16654588274322),(332,16655125145234),(333,16655125669522),(335,23933823029),(336,4638122631760260238),(337,5216926064456204),(338,5216915318642697),(339,17623904491648),(340,26887657097),(341,32795871285),(342,4476532890031118),(343,3609224454159224841),(348,23395378831),(349,32792193077),(352,27963496584),(353,14872042885285),(357,2254328210102042043524),(364,4258095333309968439),(365,17350247147173),(366,15970888659592),(371,25549431974),(372,1182883855704202979913),(373,8810072411183),(378,17069301322268),(379,1097585026463819270525060),(381,17066901930553),(390,17068241514524),(395,34007765157),(396,23801450149),(403,33609558669),(410,25550480554),(411,33460399240),(415,8985230941388858),(416,17615046121600),(418,17067441975361),(427,4565257106058198681),(430,6767790170073117),(435,34280402591),(437,6768205737049151),(439,8738939655454749),(441,16378894553198),(442,4584396160260960280),(446,15970882080841),(447,8949636806508060),(448,17211331271851),(452,8950049631125020),(462,8314870425770009),(468,24199113355),(469,12875151531655),(471,17548613347999),(476,17548074373782),(494,13081710778015),(495,9055671497549853),(496,161299158589337436660824614661172),(498,22278551144964),(499,12803046143006),(500,20217633197577),(501,64072393),(503,2236279015829785879690),(504,64080597),(505,60140213),(506,15696547383940),(510,8142461598002838),(511,3284964590441228316),(513,4511987829414919854),(515,15833181032070),(517,3609223766982578740),(518,32930613892),(519,64309909),(523,595997009419594941093386),(524,5912387943877872681),(525,12806026776741),(527,4602448221754973858),(528,2208663541534544960649),(529,14388851446406),(530,8174478674646029),(531,16791219279988),(535,34022972587),(536,15970888681608),(537,12390729279516),(538,4313619921335587464),(539,33885112491),(559,34407002261),(560,17077411401),(561,11759150178276366),(562,11759150178274318),(563,4511002735713009295),(564,14868950892185),(565,16452052917901),(566,31721608332),(567,203559),(568,12393172783269),(571,31998451342),(572,17343126792244),(578,8741766846063311),(584,8878852511131677),(587,4548366534435957273),(589,3138039863450818351625),(590,11970670340647444),(591,17075374237876),(592,33476143764),(593,25546276491),(594,34013014681),(595,16796192172697),(596,4548159357590792340),(597,4620428610305626292),(599,102993),(600,4512343799143967),(601,11759150178250254),(602,4403685648710821900),(610,17551298748046),(617,23380213643801),(619,2310319818867502617),(620,22556249461273),(622,5299931857844981254),(623,33484286660),(631,8951012538244672),(632,7613043495698490),(633,27296102066),(634,46220940),(638,8810072412719),(645,17350253193396),(646,13218317631540),(652,33864364156),(654,6767789364766749),(655,770350791050321567075556392),(656,26488164517),(657,7011619336587609122),(661,13218344364078),(662,66181795),(665,3483511313606449280),(668,16661580728482),(669,8385584916651050),(670,17207031053978),(671,15691841096333),(672,4403830240805181525),(673,17418570550434),(674,9024542365220888),(677,27694538381),(678,199463),(680,4546396622312991261),(681,4510297532135967876),(686,8601641914812469),(689,8882779743949964),(691,4548368810390939288),(696,17349179171893),(701,16042699105430),(706,12390752086045),(707,25543917209),(717,4620463727171949218),(719,8174891275718697),(720,8812354114095),(721,17143951617705),(723,33873226268),(725,33347178664),(726,8739490763428382),(728,32932193941),(729,12806297577125),(730,26757124263),(735,17488498511022),(736,17557472763039),(737,62740111),(739,53304491),(747,33609061530),(748,9024753372847778),(754,22969371628079),(757,66450133),(759,34291949231),(762,312561520170317535323272814606),(763,34154060974),(764,16449637537418),(766,9023998812868724),(767,16386971771056),(773,28327216730192),(777,28506688165),(780,8954181571673771),(782,8918370117568660),(784,9024617006585482),(787,16241456124012),(790,13080231231129),(791,16455287541928),(792,7613590855297156),(793,4620069262046567944),(794,34426188531),(795,8733978414038044),(797,4548367915143983721),(803,13288005790373),(805,16455818633895),(806,17350658468020),(808,8599512952154197),(809,11759150178275854),(814,17144362944674),(815,17488620354684),(816,215863),(818,8739903885602831),(819,3429292609877126290),(820,33341614109),(821,4185331157277364773),(830,15966584508457),(831,16248981244008),(832,6777925768231027255),(834,17625670339237),(835,4600369524016483460),(838,8740318608402461),(841,34290366111),(847,8776605868591748),(850,22048463416),(851,13081846047391),(855,4403826111322318856),(862,9024756743525064),(869,1182883749945193304590),(870,11546532117254697),(871,13449243297348667),(872,6886012573481468463),(880,4259575138522013737),(884,1173624313237338346009),(887,17350634043512),(895,130809),(902,4439156316487629967),(903,9024753368908959),(904,6696727920795175),(905,14179610992262),(906,17211733936794),(907,25819964047),(908,4546676860332814857),(909,8984612331926148),(910,33885115557),(911,34274632863),(912,4620286970984427562),(915,221969),(916,10774465837557287),(917,13238136257932841),(918,8988123475827883),(919,31858448013),(920,2310249382204698132),(921,17205419666067),(922,8599577370372740),(923,25305979083849),(925,1534039052508746500108),(926,17486885510315),(928,25550470809),(931,34155126446),(932,5534646872772732968),(933,129785),(934,4184346273108990988),(935,213805),(936,217903),(937,1016014860318876128270),(938,29039080084),(939,17626477220583),(940,41759253),(941,34426185883),(942,31730010267),(945,204601),(946,55928997),(947,12872326122628),(948,33885641444),(950,204607),(951,208745),(952,131225),(954,201541),(955,2310319750948612655),(956,208709),(958,2309650080056775176),(959,217929),(960,211791),(962,4582918421191884858),(963,217935),(964,213845),(967,8744182524436),(968,615014228366796951662120980),(969,6795586052321743382),(970,14250881662618),(971,4185192337487710217),(972,215929),(973,12991846471474743),(974,20217631100425),(975,16312200422059),(976,25811300380),(977,26336625988143),(979,127617),(980,5957312012428426),(981,6803181262408836),(982,4476744291613743),(986,217969),(987,12991777472552462),(988,1182883747329690074159),(989,49114783),(990,33461973652),(991,39131786),(992,8950049662385215),(993,127681),(994,8743634637337),(995,66945695),(996,12597447169156),(997,16934037426823),(999,1182775522678407211540),(1000,17479206497820),(1001,16933632159881),(1002,17143959761079),(1004,17625650383501),(1005,17211733942938),(1006,106185),(1007,25817866919),(1008,215881),(1009,34288006815),(1012,33347719880),(1013,1755815795472300844170),(1014,16248979671144),(1015,4620286970179121188),(1016,2179711971346157210665),(1017,4257249942824833548),(1018,41759368),(1019,44898953),(1020,3068299640637510180),(1021,4477021458573886),(1022,15899748556438),(1023,17618131819566),(1024,8954181146182173),(1025,13449173369913911),(1026,8883531072721449),(1027,12392095836200),(1028,17341511389212),(1029,27835850399),(1030,25813927464),(1031,4422058356892846216),(1032,8739490761855512),(1033,26267906507323),(1034,8883531084265577),(1036,1192328153814815945863305),(1038,8389842295115805),(1040,4151346568494662810),(1041,17279518602914),(1042,1201772200929390133050420),(1043,34157469888),(1044,26267918594670),(1045,17556679805090),(1046,17419776673954),(1048,17279518594698),(1049,8988677133934242),(1050,13078485605508),(1051,4565750924758828186),(1052,14663602759333),(1054,4566455027196848802),(1055,34022454965),(1056,26267916730927),(1057,6978554304994439),(1058,26267917808207),(1059,9024753372061346),(1060,2180467588098120782405),(1061,13769706606657),(1062,6803183008038553),(1063,22590074920),(1064,8880641364999695),(1065,17339889242143),(1066,4294124130333912623),(1067,4402421487771888140),(1068,17419498515106),(1069,14592593963652),(1070,11153935504516),(1072,9024756725931682),(1073,14458252261035),(1075,17135758298265),(1076,11980181675654),(1077,34154072750),(1078,33611420826),(1079,6415121838533672),(1081,31730783396),(1082,8948396628966440),(1083,8883526779076136),(1084,3429327725530789010),(1085,28329633175632),(1086,12599194893977),(1088,4367592541150594202),(1089,1191994740330681581187092),(1090,31720032396),(1091,44849467951),(1092,3826313670095573568),(1094,6803665122311812),(1096,1201809201376509737057300),(1097,2365785302908874869922),(1098,66945719),(1099,1163698193148064988730500),(1100,28635902600),(1101,7048440536120329),(1102,7612630530339476),(1103,17626462249135),(1104,33611423386),(1105,17350658477780),(1106,55937189),(1107,24203315849),(1108,32930613901),(1109,28501420683),(1110,75405),(1124,3609646666627428361),(1126,29046958245),(1127,8597241712372266),(1130,66976464),(1131,11702210941977),(1133,34291938975),(1140,28635646617),(1141,17418570550413),(1144,13080231231108),(1145,28501420679),(1148,33610372250),(1149,13286389661316),(1151,16106311734925),(1152,17626191976077),(1153,31721592888),(1155,32677665966),(1162,3825467605035296825),(1166,13217537481768),(1168,31721608356),(1169,8949632767390751),(1176,14183095640600),(1184,4439649310021333651),(1185,17208109773965),(1188,8954181144609304),(1191,3140073207554137116),(1192,4186670229302046761),(1194,13492684396612),(1196,13769706606622),(1198,17555459489422),(1200,17343119423518),(1201,17480558378014),(1202,50426933),(1214,17074569449637),(1218,17482441612828),(1219,17411173078170),(1228,9023997991780473),(1235,17546997218948),(1238,17488635036188),(1248,28476211228),(1259,17345007384654),(1263,61972108),(1266,2347284654861798954650),(1267,16386434642598),(1268,12117480589832),(1270,17626190400132),(1273,14317318129744),(1274,15966585543272),(1275,33330098216),(1276,8954175513229423),(1277,7612285319457925),(1279,21381067406),(1280,2995182450250107400),(1281,7261198185168911),(1283,16248978085992),(1284,8319480277553214),(1285,4186670233074835497),(1286,4546888383467641871),(1287,17557086395582),(1288,8777844433971860),(1289,6697630698130073),(1290,24607800986),(1291,8738115030151220),(1292,310085563465345227899556360),(1293,13766487779977),(1294,16237696449049),(1295,3716887529899446296),(1296,8738252460682265),(1298,7050091122668041),(1300,6555858500875273),(1307,62496454),(1309,17350644529272),(1310,4600052039899758233),(1315,8813167025726),(1316,2254870475083609630385),(1317,17349177615514),(1318,65372848),(1319,25005995661),(1320,8177094996856965),(1322,8953897939137564),(1323,8954181144609309),(1325,60661390),(1326,17135757508249),(1327,17556950864025),(1329,16452052925583),(1330,4477021452532792),(1336,1201809851444486590189588),(1337,8739492376662580),(1341,8948395816817161),(1344,3609435549655904777),(1345,4511926107007517),(1346,17486880005263),(1353,2310319824103576078),(1358,14596498856075),(1359,4584082532642689198),(1365,83597),(1366,32796657811),(1368,15761235076754),(1369,161299158589337616030753523531806),(1370,7050092737757236),(1372,24203315865),(1373,4186389445971357837),(1374,26883463817),(1375,27296883883),(1378,8918445412403338),(1379,2328764796423772602426),(1380,13218608606237),(1381,109263),(1383,4474339101706846262),(1384,16312066201247),(1387,8954181570884779),(1388,66184941),(1389,16655124869780),(1390,64084693),(1393,17338554447900),(1394,17063676538908),(1395,4548368742997065756),(1396,34410426031),(1397,8950049662336540),(1398,8739897567403548),(1399,8739489407319068),(1406,14179574233103),(1415,8953893375719448),(1417,65131176),(1419,52245128),(1425,8951012521705500),(1428,16454879893135),(1432,7048439701452809),(1433,31856085641),(1434,13766481482372),(1439,17068248854586),(1442,34425138408),(1445,31728421509),(1446,67230927),(1447,14179607525391),(1456,17206761577643),(1458,34425133797),(1460,49425480271),(1463,12805488056458),(1464,17344989535304),(1465,2347284973168262195341),(1467,4584396706928717896),(1470,9024755801349291),(1471,27963232271),(1475,13767695735433),(1479,14311925769224),(1485,2142962775479327202954),(1488,2272847610726866517004),(1494,17626205096076),(1496,4546678509606556169),(1498,44911245),(1503,72327),(1511,14523746569271),(1515,25007307931),(1516,17417892355243),(1517,16106311741099),(1518,26883462793),(1519,17486887345319),(1520,5316503284382453784),(1521,4582705661132427273),(1522,4474619270073962505),(1523,8739488605950473),(1524,8738938850148381),(1525,17062862815772),(1526,33325903937),(1527,33327476801),(1538,17343117850688),(1543,8950045084254237),(1546,17343119423552),(1563,23659616392),(1564,17068239941696),(1565,2143576213353649967630),(1568,4475677003494018184),(1571,8313700577473049),(1576,14311925762056),(1580,31455794829),(1581,17337741771292),(1582,27971654798),(1589,17488635875002),(1590,1921998196476869644842),(1596,66942623),(1597,13080359669822),(1598,14319456653849),(1601,8741762806133396),(1603,33734350474),(1610,17074569464008),(1611,34132786241),(1612,193353),(1613,4584397128786268188),(1614,27690310721),(1615,7258443085527064),(1616,48050824),(1623,2347211117458758330396),(1625,6768201681630237),(1631,12114528844300),(1638,1163957023745201439066262),(1646,12254926936114),(1649,14316511238224),(1665,14182003277852),(1671,1192328151805179125082652),(1677,14869197258780),(1681,17350635616376),(1682,12390725859353),(1712,4620280643155448332),(1716,16239845513230),(1723,8315216172996622),(1729,9019312978333824),(1732,24178092060),(1733,44118153),(1735,17143955549801),(1736,27820364423),(1738,4295599394819972639),(1739,4403689086428172319),(1742,3754115897466621061),(1744,8606195683887),(1745,1958711965951973205131),(1746,9024756743525032),(1747,17342305990172),(1750,3537026259552086541),(1751,8879677144840729),(1754,7050088977301533),(1757,34013006489),(1758,31721605252),(1760,13769684058143),(1762,17479191789087),(1763,16791890113157),(1766,33873294365),(1769,8879680914477085),(1770,17350649801379),(1772,29035410055),(1775,8174203805159465),(1778,17612087033885),(1779,15966583986280),(1787,13080367548478),(1788,16244149405764),(1792,16791217707124),(1793,17615851427968),(1794,8527906587098770),(1795,10946566757003),(1799,64055971),(1800,25953132719),(1803,1921997983236976035849),(1811,8601227446249580),(1822,34022451875),(1825,4620604457130486436),(1826,9024343200060069),(1828,32796643973),(1841,13080367496205),(1842,5992632336795662),(1847,17623907652736),(1848,32796652165),(1849,13237930102657591),(1862,34274628767),(1871,17486887374030),(1876,49897537),(1877,3526685141362666137628),(1888,16242807233700),(1894,17623906076800),(1896,17615853000832),(1898,8738110591773212),(1899,16240652390425),(1900,23801450639),(1901,17623907631117),(1905,28630135429),(1908,127695),(1909,4403688471589898373),(1912,16177317382298),(1914,27029223052),(1922,34421977229),(1932,4619863103614787657),(1936,109264),(1938,4276814039497913485),(1939,13081309175465),(1941,12389946041485),(1942,16654588274325),(1943,33609554571),(1944,12393570708109),(1945,25550470806),(1947,17075374771400),(1948,34274623129),(1949,34021169339),(1950,17626474052795),(1951,54366862),(1953,7258858741051407),(1957,32132126375),(1959,31453435535),(1960,44898948),(1961,54365326),(1962,33073499286),(1964,8178677569393288),(1965,53310635),(1966,43326090),(1967,51728549),(1968,17211733914765),(1969,29175148198),(1971,25543128217),(1972,26268053302831),(1973,17136296487583),(1974,199467),(1975,211839),(1978,33191962760),(1979,32128459407),(1980,17131724417160),(1981,17208107947659),(1983,16387099430029),(1984,31855302282),(1987,25952075418),(1989,33460399252),(1990,17411174394527),(1991,13081847360170),(1992,16317849112744),(1993,16455825723560),(1994,32805857988),(1995,33885115625),(1996,17556546614943),(1997,201),(1998,131285),(2000,34426185915),(2001,21380013195),(2003,17626478013678),(2004,31320007333),(2008,13238136269738552),(2009,66976472),(2011,66433217),(2014,34291969214),(2018,40184980),(2022,31726843532),(2023,33609588378),(2027,7588573702766236228),(2028,37033097),(2029,17486886589134),(2030,17626208499381),(2031,16798201504936),(2032,33609578123),(2035,1182775522128650346552),(2037,13238136266059289),(2039,66976409),(2040,26268053304887),(2041,34022452917),(2042,34021169307),(2044,31729751236),(2045,61972164),(2047,2291817406919859064968),(2049,14868009003144),(2050,110721),(2051,34291936927),(2052,11565310218886),(2053,22967089926670),(2054,25144671886),(2055,31730015884),(2056,131273),(2057,51734693),(2058,8668436842238614),(2060,17626478009534),(2066,17411578094746),(2067,16237696440345),(2068,66450128),(2069,14321487261326),(2070,33616143514),(2071,33887214314),(2074,8883537141147848),(2077,13764335571590),(2078,14458251208363),(2080,67218128),(2082,4582425151189889678),(2084,17135757513375),(2088,26268053304879),(2090,17626476151483),(2091,17626476148383),(2094,13770376155782),(2095,8389854532038313),(2096,33750616204),(2099,34273574554),(2102,29032788616),(2103,64828040),(2104,31998184590),(2105,7473407698475140),(2106,16864778488461),(2107,29039080072),(2108,62496457),(2110,17556546614959),(2111,47531668),(2112,37558916),(2114,8883537141141684),(2115,310057506617008104526875716),(2116,7445551224578154575),(2120,17618139963049),(2122,30648912525),(2124,4548370807282558100),(2125,31452649101),(2126,8742591207139507),(2127,33885083301),(2128,34426180325),(2129,12956662094667823),(2134,8878852518508596),(2135,31856872068),(2136,25953123987),(2138,5588936221332890646),(2139,49888915),(2141,25550470798),(2142,17205822317727),(2143,14179603651206),(2144,31856872077),(2146,4620075859114777673),(2149,16796187963538),(2151,8883537143519924),(2152,8883537142180019),(2153,32805046917),(2154,31856873637),(2156,24205675145),(2158,32126886571),(2159,3536811502715556885),(2160,12392366370854),(2162,24203315853),(2164,32930615461),(2165,67219663),(2166,8175853869495859),(2167,31853726349),(2169,16243342514238),(2170,28494080647),(2171,28494080651),(2172,8601641915345572),(2173,15969947824776),(2174,15966585571432),(2175,13766475698716),(2176,17073763371081),(2178,25952075406),(2180,6886012574018337839),(2181,923636670851837070340),(2182,25305980132432),(2183,31856088719),(2185,14177456166025),(2190,28628561029),(2192,13766483055238),(2197,8385998717784711),(2199,25952084143),(2201,17074300997799),(2202,31323153033),(2203,30645766793),(2205,30645766797),(2206,31316855437),(2207,25010198157),(2209,33603536538),(2210,4546887279372418063),(2211,4510297532946265237),(2214,3716887942216306718),(2216,16312470165133),(2217,16312466232973),(2219,33476151444),(2220,31319214733),(2221,4403726887391158946),(2223,34426181819),(2230,30648126089),(2234,17626208524469),(2235,17419509793461),(2238,64072388),(2239,4294230028402379918),(2240,17414266386079),(2242,66945689),(2243,4548369845209876628),(2245,48050836),(2246,66421401),(2247,55937172),(2250,122063),(2253,27967176334),(2257,6556824489765010),(2260,28360124552),(2263,4403832713893959722),(2264,8950049109503552),(2266,605636534121103834003544),(2267,23395376773),(2268,34291942063),(2270,13766487773828),(2271,66945723),(2273,34426714860),(2274,8883537143519956),(2275,31858449579),(2276,32927468173),(2278,17350658479828),(2279,17350658479796),(2282,25953918633),(2283,34291964097),(2284,31858448010),(2286,17488635873978),(2287,11978432912006),(2288,31856872085),(2289,33347719848),(2291,4186072787429708452),(2292,16930540702873),(2293,16860071664265),(2294,4475784486135107734),(2297,3898511325723962502),(2300,4548370463685167252),(2301,17074301029576),(2302,8950049647425088),(2303,8354461990884038),(2304,12875151531689),(2305,27835861128),(2306,64072340),(2307,13238136257932825),(2308,7331563957157912),(2309,67215049),(2310,6782042823091343448),(2311,7259958248484879),(2313,1848139587001627213881),(2314,7050091137651264),(2315,4439965969907002511),(2317,106649),(2318,106137),(2319,110799),(2320,17488635068569),(2323,6414017338044956),(2325,24337789573),(2326,56991374),(2327,10281883818543625),(2331,66181863),(2332,1774262574371994357788),(2333,5913550128744013385),(2334,14588969297037),(2335,17419644021429),(2336,49903267),(2338,24203315861),(2340,14940098106510),(2341,14592735267477),(2344,3717734298396688413),(2349,11703017871499),(2351,54366831),(2352,27835851439),(2353,15902170780814),(2354,13449243309431870),(2358,30648912533),(2360,8883330574543013),(2361,8141842048179854),(2366,66945726),(2367,2125273482218558010006),(2368,43514104329),(2370,25543127694),(2372,17350251357876),(2374,33737497771),(2375,66976500),(2377,31721605260),(2378,37558921),(2381,34410426015),(2382,33737496202),(2383,605636480077080975667255),(2386,62496398),(2388,14539958832373262),(2389,27694540431),(2391,22588495497),(2392,4439649310553493671),(2393,16799417837709),(2394,16106311734922),(2395,26267918593134),(2400,25950248607),(2402,131319),(2406,16793505459893),(2407,25140474510),(2408,8317831813843536),(2410,17350658480852),(2411,23659089935),(2412,66421438),(2414,34426185941),(2415,34013020853),(2416,17211733931179),(2417,33467740819),(2418,8809998831412890),(2422,22186109061),(2424,66429121),(2425,25144671897),(2427,34288004767),(2429,10463783487561),(2430,4620675452405375663),(2431,5857215542374697988),(2432,32805062809),(2433,78465),(2436,25010984591),(2437,27832180383),(2438,33476143769),(2439,34007774879),(2440,9023159384969784),(2441,15962819579933),(2442,40184968)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25827,get4 s25827 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25827 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c8ec6189863a16b8cea69f879e15348b791ba3f5126cf8620d422f0d3932504ec22e126813920dc34e238413b58981390a0ce9622d8b5504ec22e04e82823e288b6041428308b813a453883650384f604e914e442822e0a08e1243c483708b813a45395b27cd849a539a19e56e84f608788363f840af04180ae50da3160e5483756ca19e0e484460aa9c4276a9339126cf8613d422f04e914e094a5262de834e0ee9bce08b949a0a0422f08b94d50eedf2e3a5962508bcb26286413b126822e04e83ba9498b7a7cba05e7cd9bce53989ca5268d12837834e28e97f10eececa84fa026874a48a42b834e087960904ec49a04ea1aa8749e7620d413b08b834e0ee99b60aa813a4c943bb111984268b83ba09994d68c691b908bc22e12684ea123a5b213d422f08b849a46682ee33384ea76c848e85d9a49466d2161b2916943cc7aa403c48e13a4fe353a86ca4b3422f3e2834e08b88e35ab932508bc49a13a848e1ea8e1208b82837cd94e508bc49a13a848a273828208d822e55c8fea09c88e23f8900d238c4ea12387aa384a4fa12282720738f8a55c89ce2dea46e0d9a05e6ef8a262259f2a538449b238849a650827255c910a3e295b291b9f367968ee213d99ba38483661e794e6876866a43c94d13e2e31a13d48b72719f6e13d484b2129a19126c8e27cd84f63e18b56539849a86aa48a76ba62645a449b7cd88e222d84f63e194e62d584ea243849a38090f253693ee46e94de3e294ed43cd10a0e4844610e9bdd126c7aa1d2849a6ef900d22dc8e213da5e213a9f3622d8ac667189022f3c9065864ac74efa32a21d8bce2b150bf2dea569401c33a0cf801a5584fe73f9843e10c9c293f9dbd61129d153f5c07202082713d1df02005a15d38de38e76043a73f983a20e948e32388251367cd3a972a049333c1b64ce4ca78af92029494a5704a9f01219c9ca87546db4bd86da1a7954d1b6c6da0b793f91b6c29229584fe3dda1623f5894643c434f0bd834e219448732d90050d3d5f60bd84864bd834e4c789ce1b6933e7f7933a37b8ca690f932d329df3637f932a2d093351b6c2f64bd8de27b48fce3c3a43e4cb910e6c444870bd848690e932d121c2f6121933e1b68e964cd88c26c446db9798509121c02e316434f0bd8e36092878a3dd82d24c881460d381724cb8902121933e37886e23678bb63f38f0e3299b11121cf7680385090d3c2f60d3933e02f95f50d3c78a3dd93220bd92f61b6824a38d82d2051a16e3789d562ee8fce3a884860d38ccd38dc2f66c482f61dd933e1e2875a4c8876e4bd86d22048de238d932e0bd9dd26574e370bd933e34a8f468844dd303390bd0b9ce060b94d9b2828dd1008c3160084abb14e8ab930fc8fa36645e718385e526ec3b226e4b4f1af8b4d161c5864664353376835100ec03a38d466730f86656f8dc1e00b5bb783f802d446c31a30d8a71258cdd6258438304a8381088cdda08847df27187dd3dcdc1e8ad47431d091191bdc6f63dc5bab4168d816e7d6a6035924d626d6a60bd93914f4d3d26265aab000843e5fb59b36aa9eb55abc2f61b286be584539b5ab82f64e6586b21d99b1506c9aa84350a34289419444d1125aa53a710f9869428d0a28a253974e988fe4e551977a1a41e4655b9b03280496e1c57a8f05b7f7979eb9290c576155821206fa19522dca42872a1aa22d5b636ea802d6d6dc8e777850e773591b646843e633544b6d8a1be7405193512919156bd5ae6f4844a73e55af10c843e706466719995ad65ad78211297ed357db5a35799696d6cd5a35899616ced37a1b196b14c6c2de4e1529f25ca43d1bcc2f61bc929e4c646f31e286f21bd92c56c8c2f69135aab14489e53d0cf4275f43b76ef9aaa0e883b60f19bb56aac3a26ef989e0ec989169ad90211298993d0c44a6fd436b0da8f414d4cece19e45e70bd85e64d457eb5fa8a054b2d2ca4c8869e1a1932568ac512162460b0bd860e1829185675c812095887624398fa66cd9b26ce80fd66cc0a66c859af7579cc21189c75242caee2428be1667d05683e4f6f2408f6e5b44b932e48a71644e02622c455f505855d57dc2f60be91694c8d3220bd95f55e6db9a5e658ef2b28ed1076d3a64ea917e076932d5fcd32a2c992cd5f2cb1229c579b5e6935e1a893895e6c6b61a19371450d14290f576f97084dd5c0c72e7c756f727d8a02046864e7ec82715a4c6ee85a509b5df81423b3811e19d4047426804647d48d34fd877e2344c5b1de8c594fdc2324fd827a6ec81f20569f46012566f32e8d1158dc00210c9781562d58a047924157cccfe2279bcd4a3d23e1a8928d04ec44618b978204ea52609487b235b97b2708a5c157bda2a10e9cbd57ad1c20369235579d8ee10e9865310e3b231055c368f843a7345587561984156fe0222d5558710e98c5557d7ce5f253eb4fa9d8d554d55221350af2a0844e42b55536d690ad529c03210f92a37369cc233b9cd142fd2a20eb83c6727483b2078ad289b8271) (ReplayFast.packedGroup 6 0x84080b102ac10e13883b618b9ebe0c380aa2e680fa28c82ce47d9db2023807a1389dae462813e3849f3610f900a2d59a190b3c79e28c9f9a0b340fb1389ebe091879e021a2765da81428408a4a29380b3137887e3809ff22f840ab13882460ed810e18b80aa02c80868aca1023708b6a3808e122879f3690f91a502ac4e295780a902cc0b210e81a23399db263840b33529a6102ac3b604383121389ebe091879e01ea26e0fa810603e80aa02980b22928a4e2948ad237088523808e124528912087a1ea2f88326137899610a8c8e3374313138a48a872a1d255c862e7af8e12452813a1af821e1b09a1d043c4e20ed862e043a48a45386be404410f138862e7af830e091879e0c48e02384914a4fb834642791f6005807a021810e1738592353a39a10a9dae87991de16891bd043c30e138831242791f6021807a005879e85b9ebe452821e18b810e3808e124fb834615f8336146853214d8a6e10a9dae87991de168c7064704533806a61612b9db25129dae4bd943e47743470c381ce02391e243a91220b891050c4ce1213893ee20e9ce20c382461e794260d19ebe2538046043862e38089ce0c4857a1ce431316485b20738b9a4299121043c4e2043853255c410f0438312138862e0918e0238493ee1689ebe18191da477914a2e6922a3fd85ae1699c8114cc10e138862e7af830e1e78dce20e80462538592073821e3808e124fb912214c90a62e68f2114cdebe19a89e65da88b1043c31216884e2401810e15e853273889ce1cedf363184533138830e1e785320218b9114cc31216884e2043862e7af8e1245293ee48a860647691622e68c4a04f9ab90c4c4e218b82461e78312146c4e21ce833655c833a0cf801a29485323dd909d0cdc2461e784e20c3942614683362e4d1e242743370c384e20cd909e8829f0e09284ae76c89fe2808ffa2e4473b18b830e40194fa15e8b9a0d190de46f873a47d434701191b90c4c30e17394fa2e683460c4808e47891bb4f582de4b443130c4859253343470d18ad220ea2da62391bd453d57245391ba50e94e94a2dc321129e2946cc98625f892a6e648e3776844a70443b746c849212584e23838e0238483b62388a1e7cda43e1388e0e3808e1249ec8ee49dc6ca64d48ef54a953655088c255248e323b9f362d588e21128b9a40a9c31238cb564699e290edc24613891b238496260ed84962388fee50348e32c583b649d8fee23852770ec83be6f08bf66f151b348b8e022878e1238384e27cda43e2d591b10e5daee11283953fcd5ae0e892263fc83ae10f9bc148bd22e10f844a6f6522f74a843270d5227625843e62a43977329aed091c246128848a1388e0e3808e127cda32a2d5839646cd1a63f64b6b65281966c9439713882463838e0238491b27cd80ae7af914a128a32a12283962d591a641443971388a7e2da977e292839502bc27202b957220e8a4a15e9fbd488daa210e9d2946cc48a1389f365c3a37a01e9109335c1420469e5e180cd6e525449f2b2808e0d042470919f36127a31a91b449f13880af27380ae014a0de650a561091c49e128848a138879e3808e0e384a46e8999f368ca80ae469862209191b2335858618097ce63798a610ea1de615458726d9e42161889e21251b346c93ed091e20a0b482460e551b343a91b2473d1ce23091c946cc2660b8a29a65351a740a86ca17a9935414d052686844e74b505310f843a6a94b6b138862e7af848a8e4808689da1ca2938a523238d524568142087a47a797800210f8325188dcf610e8432697a1de705460333886221808b6a8828e0e7cda32a56ca38a41491b246888c246950536cb90526ca92963129289414d27a31292752dacb6a48ba0e248988c27cd9221212c84a10e90514c7dbd21119a094bdc43a69952cf74e843271252176ad8446712438304a8b8e0ae83825cd519b5d384465e3503b247841d286ca1a89f903943cd97610c996d414c432672503b3f68cf2766500340093593e2d2920bb935939ccb8e431841d352d85a0eb99f1339c192068987d25ac96a6ab9a5e33a9ab125adac2339896920dc836113843a8d74b2b2ca98fd305d0da2884bcf7688bce10e95c233c9cc12f3da2e33c9a3d286c54e5038cf2238cd4a6988446706483720d9a0a10f9a6120dc83610f9aa633c9abd20dda1a33c9a25126da0a10c99bd107cb8e9469ef6107418704e84e256ca19e56e9f362e581861b29336379849a8e3a37e087932a4cf8a0a174449b379813a13886da7cd8a6693e97be8ca849a2ee9049126c13a1388de6299a4fa41290523f38f6a5b48bce886418704e84e21b695b286795ba7cd8b9606196325888b1e241849a671890e58a910e2ef8f02305449b7cd8b7a7c0a38e2e9953a8df90d6243933a4fc9039061c49a06183db7cd88b5061c13a126883613886da0f683e60fb839e4428b8e7cda10a2388b9a22c93be061962a29781527a79ad1238c8e211181a262a48e31e2985a6739a6267c9aba099a45e)) (q (ReplayFast.packedGroup 6 0xe780b61e7806a00098d2002836660f400b16b878a0aa82b214e800a207857a63a98ca33b86423a48e51002c5ae46b98860df8626017800a07842b38f0827246b9886158916901ac43a0cd80de07b83e20e7879e01a8ae61e2a026228853a61285ae116835a3a18ec6189862a1518cee0ea406b0cd80de2b281ee0f8839e0c780aa1e7806a0ac98a2208984e5c683650accae61e2889e61285ae191845a0d68e863b18eda1c982b20ad982e8dba15e14e8b1e18a406b2b9833603781ee0f8839e1e78346227984a16b845a0d68e7e3a28eea3b7984e2a487ca2cb806a33b98320eac81e61843470cd80de2b281ee0f283e20f980aa1e788620d1984a5c583650e4d1ee0b894090d1c5ae116956e7b18a250cdc0de2b281ee0f880b6633971210e836661140df0688346037879e0cd80de2b280b60009a0a0d9c08633543370cd9a52116850e695889606a9a590cdc89e22881aa772833676f43470378aca07b83ca02da1c271797a20ca843a33599dd037c34606880dd0d1c26607b839e1e7878a22788a2860853a0d1809e0df839218e8ce233b83650e4cec23baa50206a9ded0dfc5ae5f089b90d9c89e1e7836601f81aa7804367227879e0d99e023019e0d0d9c0862b2837d0d1e18214e88a2021889e0998aca07b83ca0e7878a0d1839218e8ce233b83660dfc37e33543933b08eea94081aa725436772e8c067294347227889202180aa2db98ee37e8bee2f9880284088e5037c26607b83ca0e780b602a879e1e280de2db98ee01f8dfa2f98ade0d199fa1598cee18e8ec23baa50206a99e622599e90d1c2661e283466a19a0e1598cee18e8ebe2a6845e06a99825429a750d1c09e1e285ae26e8e7e3a18eea3b1a502189863614e8cee8099a95037c26607b83ca0e780b61e780de6839a2267684763ce850e3a19a123b1889606a8345037c26607b83ca0e7879e0d981ee0f2839e1e78e0e03743671e299f66a0809e26e85ae1168e861438ec66a4862614ea025037ce3a2d795b20998366678864611a80de679889630199e9037c82a940805a3b98ef27b68e4610480060374367099878a1188f3a1438e863b181aa0d1889669c85ae189863614e85621598ce28f0a19e66943471e29a8a69da02616b853a1894337116850d0c4c7ea16e820d0b4c1ba08342cf770826664941ef02a84e902dc0aa2e3830e1e78e0e7cda13e13a976a05c969622c83e24ef832e1fa903a44c80b602a8a322e686ca060969e339998d05ccb8e3d1991102dde6625190b902ac0aa23d879e02d817207b8e0e091c90224196e105cc1723ca82d227fa05507bc0b61e78e1235580aa23d9e426d88b0e8cd81727cd890624093920bb926102dc0aa23d84e23738e0e3808e1279080b6241824607b9f36289899a27382ce0b8926a49c92664088c4a282a3690b3d47e52291a2366948107bc0aa2418e0e23d81ed091cb9a07bdf365218a260b889ce49b40b713880aa24089067cd95224f8a43e0b889ce47240b32d682e240840ab0c480b602c80aa09184e21e78e0e3808e12287810e7cda43e041889607ba13e03e909e4699bbd07bc10690f81ee46998de10e985507bc2ce5f38b222128622161849e18483ae099a5aa7269b5672ba62607b431302c84e20c49b16044431313880aa02d80b20918e0e3808e120439f363748ac60b3d6621b288ed03ec49285d95a102ddf36138824602a80b2877889e5dfa01202d808204480fa50596623849e420d88e0e1af8fe103ec4e22d59f22382a46d02dc0aa224889e84098ba02aa102091879e7a884de01f814222780b2138977e804811287782ce1d485767cd9f2615740b302a8246138879e02c80b63f59ea2050a10222784de21f88a201fa60203e82ce45582721548842275885a26382790b3c07e555859e0b38986260892627c909a66642cf2db8cd61938a4a3698be103ec87e79f88e6154962d02dc4e202a80b209180fa12584922de82ce3838e0238489ce0ee9f362e9a05e95287e249e8b7a817a46e56c9bbe0e4855202d844610aa2425e291e63e5875633742cf7cd84e23838e12273902a90f82ce1b285e90b3ce0e38484e240a8e0249d40fb02a879e03e8e0e2968b0d03ec4e202a80b203e884a138810f3838e1291b836503ec4e202a80b209180fa3838e0238489ce4fba43e7cd8b1e31d8b5a54b896254840fb03e844610e931e0ec9bad03ec49a0ea8e7502dc59e15d813902cd666127827102ac246138879e0ed830e7af831202a883a509804673883422928a4e29480b202d80aa0ed810e0c480b2138883a73883422af830e01182461e7942618b849612480fa0b3844e0cd83b22fd99f50cdcbf669942cf1139a5e67b9a7a6ab998a16b8d620ad944503ec0fa0b39e067779caa6c982aa16b82b64a942cf0b383b20649b090b3c1926b740fb6a99a620ec99f102dc2461e78e0238489ce3378a2622c890e27b887e2f880b613740b30ed84e20c480aa20e9ce20d08a4e2929ebe091879e5da8142) (ReplayFast.packedGroup 6 0x804859e21894e502ec53a1559e6215d40b701f924102acd3a42640836b584326bc407f01f800a02a8e0e3808e1202e80b61af95564568a96020818603180a227389b691ea3f205f40c72a580c60e54187047a1367a88f7e293808a3f5a31e8c3817f1b2a159031c6ca4284083002879e41aa17688280828d187bd02ec0ba7cd80c3243a32a790953d02ee46e0e1a32902dc79e02a800a01f8e0e3808e1202d8bee3738a964c29f3655e80c202280828c780ba031827e85da20a1bf8fe5031d5c62e6a04e4659b3502ecdce0d8a5aa290932a02e932d030c0b67cd957a4c28a965df915a5558bee13a81427a8906a04681225718b9a4b395b291b80a222788a222d896e26d90da77883fe96a820e354839a9668576076932a02ed3362d086d902dc4ea3f589ce6ec80a285fa50a7a8969e0e540a32278a2501fc00a02a879e02d8e0e3808a5a91b807e2738b0e90f82d606080a24c2969e66484466b540a302d8e0e0318b7a81780aa13a807e2739bb291b8dce1e7800a3808e127cda43e0b580c20e68a5a2c3818228988f609588b60e786be05f80ba02882aa5d240a31e280a21b293f1028d7aa6019766028981105fc58e1b6904a42a87c1031c07e27380b6383a46e7cda43e56c8e12380879e02a800a13a82d60308cde4a09bb229688b60e683fe03b804a2038b0e060884a92d80c627d829a1af87be265826e44e40c329689ce6ec8b0e90f818222da46e08e99428c5a4fe03b85ce17781be260804a02e884a92d829a03080c7060930a57795fa6649ad610d9af1030c6ca0b7869e51740bb2de86661c0407f02d9f363838e1222d80aa13a800a1e780ba01f80c22de9f0281797ba96683fe2908185030cf76212866a5c0a1a2290881650b407f1e780aa00280b63838e127cd80ba22d84ea8e3884a03095ba26d9e4201fa05e8e7a43e22582068c78b621d085ce06081a60f58466068819643c40c302e80b63838a5a38080aa13a80c65ef83768ca80c2060817e0058f55030c0aa13a80ba031837602d8e0e91b9f3638097be8ca880e56c800a384a5aa2ae88b68e3884a1e7a20a06980c228780df03799c5069c3922c795ca0bb91f9030e20a8e38186163859e17185ca0738996030846d031c0b638395b20028e1296a8aba02a9f3622d84ea0ff90321ef8ccd030c0c2031870a49140c752c86a251840c31c3872251694563c7945d02ec0b6383a46e56c8e123808cde7cd88b629680aa13a800a1e78dce02e83fe3e997ba96a9f0240c8a4203080fe006852e19a87be1bf995d030c01200a80a614b906a19a81b685640bb91b95b23378a5a5ef839a03180c28ca801200a80ba7aa820e41aa5aa16785764128b0a1ff995d067e3da0ff40df06781a643c40b702d8a1e3808e0e00280de02a879e07b879e02a800a442827e3839f3628c8b9a078427f2e387ba251990e0ae41e3384800a44280aa13a879e466841e0789e9e2e28fd20e041e302a800a02d910a466841e03792161e78e0e3808a1e07ba17628c93be07841ef442831613a8b0e6ec90d24ef9ad24288b9a48581e31b29309037c0aa38093be2fb40a3028837d02dc00a02a910a2e388ad002c0b607b83e200281e2646879e02d81ee00280de0f883ca078827e2b9839e1e282b263898d211385ae60f82b60b3835a3a18ec6189862a76b8cee20798e90b3c0b607b83e21e7800a07883ca09f82b263898d2113983e021847284093a50adc53a159915263a42b303783e20f2839e09f8ae61e2843e10e992661685ae1168646021835a3a18eda1c982b6840987d09fd8c210f98ad078c79e02d81ee00280de0f283e20f9839e09f843e10e82b207899f202181968409add078c43a10f809e0d182ce11681e2143853a1599a8e4549e210b3c2ce0cd9df10d1e02614e81e206aa1e62269df9078c78a07842b310e843e7239dc2698845a6d6889a06a9dd909fc00a02d879e07b80de0f2827e73e9c5e1139a0a0ac8c0e73c42b373a889a73b850e388847273f88d66b9427f00280b61e781ee037839e09982b2027827e8799d163039d0e2269d0a0cdc82a940805a97f42b300280b61e781ee03783ca71a844e67681aa0659c626b68bf62359c6d09fc78a2b9809e16b847a0df8e7e14e85621598eea809a5026d9881e74740df0f283e20f9839e1e2941201780de7199cf6414808609f806a11ca1026ba427f14e85664549d31037c78a10f90527779caa116806a14e85664549e39017d94a10f98dd002c1ee0f883e602d8aca002805e637972210e8366615405f068800a2b281ee0f980b601780020d99a19017c05e00281ee0f9839e1e7878a037a3c286099a26979a7a15881e31168069037c00a2b281ee0f9879e0ca80de69e980e33540df07b832a14e805e0028aca0f9839e1e2845a01a9a5e5ff8cd501ac09e09985ae189827e0d5405f0028aca07b83ca0f980b671997a610e836667b400b2b281ee0f283e202d80de002970a62b843a0d99839002c3360378aca07b83e2))) (q (q (ReplayFast.packedGroup 6 0x8c82c61299ecd10dc0867aea10270344230c5841a667441f6ee844a728441325a843a390440f779844e69b43d77ad93c90f1c0160d043b7041919204443b35e4978636497950ebd7861788f810eac3b20f198910e0c382113843e682438373e843a69843473d28eea94043273028325056e58a056a4f90c2cd5e40a805d056cee237f815a29383460c2874e1d1838276695ae294a0aa3e383aa2868cea8088d7a2ad9c4e2aea1f22e6a1590eac3821d3830a0568a4e0d18f8e37f8a2e243818233283950e0c7b21d1874e0c2815a293834682a8f8e37f83828c284ea2af8ad220d832e0f88b6650b88be76b919e47e840e48f43833b8815a2b4a51e1ec9f3a1d18a5282a83810e4db2610f9ae90e0c00a37f9eba456853679783ae074434782a838244f84210c2c15a2b28ac21f88ba23b8a0aa3e38dfe0c2915a2248346527a47a281a3f2074430b0568ee22ac8aca2b08a5282a826e2ae8f8e37f912a0e4415b056801e010802e6ed8ee20c28a5a96f820d0c2c30e0c59556442415b82a8f8e37f83aa947a3ae7de9f4e8c6a3728e386d22eaa02235e87b213aa5e20e788f6243889e22594c6325830a8b6881e05683b6332998a60b997266183ba0e143b70ed91960eec54615298450edce9a665415b0aa843a46b917e459917a46581590eac3aa1ec43af87ba1310eac3ae0ea83ba0ed8a7e8ac912628a43bb0ee83d50fdc3f67948cee78f43f733c8cea78e43d737fa0220ea92fa0028ee20e083ae3e38dbe1d39f3a28b8506531920e32483d66df88350f5ccca6df95ca04f998e10f99750eecdb693e43b78088dba8309f3a30943ab0e083ae0ea91090ebcba63b48d4236e43ab0e08f8e37fa4fa1d38a2e243889e0609d9a0e58cca37990a10e4e1f250b438382aa1ba371874e5be437776b928d0c9cc024b342ff0d38a3a08b416f05b95e90a8d73a111978108ed2da37b92ed05bd452540416741782f6447415b1fc8ea504dc69a1b1935d028c90e413408f1ea806701f87a1018c9da331942208e9ef21449a2a43383ce89b405771e90b1003c0e2012400b247800a0879f36015800e0f885527ae400f0148056247892a91e8056021800e002805224780667a89dad015c062003c96e0288982261800e12783ca8f0857a176808e599830e27c82fe0c9800204d8e2e7bb83763728165003c382003805659997122479f3630997fa2b2a2b229f97fe5e884ee115850d003d6660c389ee24a897e015808622784ee003815a05b88e5056c00a2479f3644482f64e5400f5dd8262003405713d8056599a3520ca84ee0da83ca599830e27c892a261850205682a1015d6662b280550e0d6668d4800a2478065015e1aa01583490a8c32604d400b25b800a0e089f60a896668d489f227b89860da82c638b8a79002c00a28a438702783350e0c2a20239666247892a014820d059c9f624a898613b81663e0437725f8982261896e10e974104dc9f627b81350c9c3ca0f9897e26082f286e8b110bfc982261a3c215e849e0f285da0f9881e27d89f225fa28e19ea21e0bc8b1284f854235f413704d91b10a8c91e7cd8c2627b88b20a8843e5da8001018c91e7cd8c2601842a30bf891e7cd8c2624998020dd83262b485b615f8c9e454977a27c8d821588e0a0a8822d0ddc91e24a808e15e82190bfc9ee2479f3630988b20bf80860c389f627c892a25f898619e837618c811e293804a8b6a10203242ff0e080020e1881e10f898225ba2b234489f23618382000891e5fd82fe608864a5a886b6356958e00298250e1c382000a2b22479f3630983868d4843e60598025de97f6606972620a826219292350e1e3d6164a1b10e0c0860c3863204798b29848a4e8b691b10ddc9f627c867a19c848e84d433308796790abd73a11397ed0a8d74e0ab9779097c9f627c892624a867619e875a14b425b000843a5ce406708792520bd9181015c0520cc8086025808e0ca825a0dd80565ca81a25d44057247821e015806624c825e15a97460a89169015c0565cb43772478926260896e9448c9e3828d160f987b1096c32a023808601483765c4973e5dc82a2096822e1aa91750dfc3e634543770ca808e014837609782665c143770d9879a1af91750d9c34e482434725b9e090c2ca66212830a12a8c0206f430b21281820c18cf233282d743c843a0b54307126843a4c742cf10c97310acc2ce6f584460ac43030c083060c29c590b5c4466b242cf10e82b10adc43a73042b36838432670427f1258e7909bc96a1118fde09b9c5633c9c4109bccee33a9c45081c4466fd41ef01f97b68f383f5078c252869809602381db554821d06ec1c606e859106fca7610e843267441b764f918d069c5be0e6873214d418708082c102dc07e09480b60438d76228a05e2dc96361938e128c7a5a905fd49635b9ec1043c0b601f8e0e384a46e02ea1fa031df368fd40bb02e807e094889e90d8b167cd957502ec07e094889e90d88a28be8e12043a1fa5df915a02ea47a) (ReplayFast.packedGroup 6 0x6aa854602691522b4857e2078e120568e0e7ae80b6046a39a4519e5e41096e5026c09a01f8066236924202dde42226914902bc6ca1a885d1026c07e02687a201988da49080866aa8e120568e0e05f9eba8409f367fd812279788a602b83d22af83ea3f4890a2d284d62988d521cd807e01988da4908086840832231340af019807e49088da7cd9eba3838e121e880ae1cd860a87b957a529837502bc07e019924205f8e0e384821e02d8a8201f80660268e1238380b62369242021a10202b83ce31340b72e694a669140af019807e49088da071817e7fd80868408e121e894a67569cd671f9d4e6be8cca19285aa1cf8732590409b087807e01988da490808689e809a3849eba5df9f3687b810202b8cfa52993ed026c07e01988da49080860ce9ebe89e93ea16487a289d8a522938a4a384815a7fd9eba5df915a8409f362f8823e15481a612e8b5a76b827233e84d60554067074809a019807e1e880b62de90be87b8e0e384a5aa38e8ae2166813902dce0e02d807e0948aca09681d2087809a384817e96a955252581e20b441d30748b7a0ad8ba681787e10adc07e01981d255f891e35b91f2970865a1e841d302d807e074825107cdcce10e9a39074de422259149026c1f202d807e02691d209482c207441f302680b6019807e0ad82520a88b7a55f8e123839f3632688b656c9c026f381f2280812e1c090be8ea821e5398c5640a41f305681f228142c304b842d0ade15e8f0a5d9074c0b6026806601f82520a8957e28181d235b95b207cc3d619787a1026ce0e18480b601f80660b0820296a858e84f809a0f695c1026c06602d807e18482c207e820296a858e84f8aca0d0884e38e8b5e2dc82b60e781f209589ea2c5830287d92aa561833620a809a4d486150c0c8960c442b70e7853a095807e27a878a03883ea03d83ce4d495c230983022a386162c78b1a0ad8c2a57b42b74aa87b62918ebe18e82b5185c07e185968e1a896e9185ccee0adc2b668b42c356c8612019a1320b089c22258a25184c07e526460b3f596f684093fd17ce2ae26f8c82795457b166802d02dc89e289896e15e80b616fc0862b28cd515ec07e8a9432310f8b9a4289ae1071c57a925417f7cd8c25019c17e07180ba01980860c6811a5df804905fc06602e83226e1a5662288aca01f821e328817d12edb026bd89326b141db222889647c9f36839406738380ba0c8807e12e857a0769ebe01985be17c8e3a56ca13e2dc825a38a81c6195853516fc06602e81da7af84ba15e807e38e95b291ba13e2dc825a38a81c61959c0a14d829e16f802656d9f3682e988108fc74a702a55608f45f32508b4630945e77319a31076c0ba12e907215e8322076452714d80368ec44bb02e8322857a1a68f0a026076c07e84f81d90c8c81e30d857e35da4e2809895102ec07e02e832201bc2529498b7a01b442f42f87a10c8c07e0c887a28a880b50c8c07e1e8807e490811e65a80ba47f865210b84ba2fc8b8a89f8b628bf852681641ef7928e5d043ca0227d810d02ec32201f815a38380ba90d889e09482a21998fb6043c66297040bb0438e0e384832201f8a427cd88b604e80ba87e413b3848e0e7cd88b601f87a291ba2a22de81ee04e410f167832201f87a256ea1ee42f810d14acd4694e432301f92420c8807e490a52638d98b229ba25e14a45e301ea15d0d1ca920d143bf25f89265f243ab6ef83be0ea45df36ba42d176c00a6df45d3173815b3808159173cf864dd936e52a85da38385d217388c25659365176d4aa4db937680893622309366243a082174a31a45c8e0e905936224180d6243986a65145d308793764db8cae4dc9b4e2828c4a2e685d235993623eb9ede422a56e92f9365173df364d845cb18293861859175171c5e64e185f24d145bb34693b516de4360da40230a48762399802219d45b337f947658485b65b385b24e2982a79c8aa116dcdfe584938a1a5968216d925a16e8ace38f9b5d16ed38a3dd9b5d16dde7260a45b324b9259169d6ae2d3822d168c902581459747a92321c3925d0d1c82a2b983462cb45872b08d762ec905697e43af26183ad15dcf4e15740433a5855d007c31a0078042165456b06f8c02212455f157a6061ba82ee159c55e1598de24f145671579385158e0227fd890e820a0e9157cdda37c938e37382ee3b8925d155c89e28b454b2aa8aae78645470c3831649045436a09a7a2fd9a7d081c20668e453324096bd14bc902593451b24089065a9451379e8dbe140cb6e415449f27388d1126c1ca6eca4562a9403b7cd8ee25659606580803a2f58df607fd60e230961500ed602565960608b81fe00e95e21ae9612373849a37f961623c8d2232da59e0519525126cdce00b960e3858b424d386d900ec1fe08b803a07d86b900ec22e385803a1ae447b37da38511dc07a5284473273a005034d7c653d80d249c446f4b3843e1129be511acd82119cd3a94e4463489844a10c98e1117d85a1129835116ccc65a242c7)) (q (ReplayFast.packedGroup 6 0x13b8a1e3a5836612e82320b1827a280864d12ec6be17295ad086c01a12b84f60fd83661af89162438a1e3a588f635d8d6e22788967ca82ce3ed84b20a28a4208c827a08680ee83644b30da82664e393864df82224de44af094889e49042cf000843a0b34367103801a0d98252490963622788a235b9e5e4f9834e7ec85a290195690d9c01a13b84ae930890e0d39602675a4360d944af00684ae0d3960512bdf360fd801a3a584ae0d381fd12bc34e580440f103842f00692c9103c01a0fd8d3a3608e9615785561a0440746583950fdc15a0fd9242094889e46a43f700b847a9478b9e16184ed0c6c31a15e43f353f82f64b543db12a8bed0f4d64a595964e230965d0f0d9360bd951e543951623095110eec99e50c43a3790a43691e438711e80c37cd890e21da32a90f80c212ba491099c36a5f7993a273a43623d992e088909507bd17a45f88c2463417705d9115071c10e07b405b0e784e20f983ca0e8840e071805a11399627899e3e0e19cb5016da9a6af9ab261999fe2a7882a016809e88541c7071844e0999865071d96207182622079ba10e8c3a25799d227419c720eaa50202783463b983362a686061f443b36a6843a74843ab74d843a6ac43a30028aca5ec886d0e6dd8a75d8826642400f072800d0dfc02a3854363808969a21990d664a433f63c833e0bd86ca60a433f0cf8d462739e7237d8d7e288847a2b083762278df687583610ddc766920908d0d8c2f613b9406060813e65e433f63c83690c0c81e0c082522de82a227a8ac235d8d725ec9c06970908e105804295a87ad0c0c30235c881e0c98f7d0ced6361934327047811a58d9ec10c0c81e052a05e58d8b72193416f3ef83627b18a2904dc8f21428135034cee2056801a0cea022034977e59886ca1a7830205b80567d0a2be987832631c9e0a47589720cf9efe7a98bda8ef433f44d82e2473433b08f815a80880d2006833a18ba2be8bb92020c98dda766433b056a02203480ce0dd977e456833e0ce86ca2e68dd62d585ea78f4377056a02203489ca0c98b563768b2278f8b9a0cfc15a80880d228a89ca40283262d58dda78f844a10f9c465da9d350ceca22226a022056801a3ec85f291e859e1628c7e0ce8d16116821226489828f9433b3178b522978afa3fc83a2047866610a91fe0ec86624a143273b8a02255743230bda4a10c4cab6418911a19c430338c91d90adc2b6750844e68942b710e843e6af421f6229b926e5850e6d442130ea9bbe084940262742130f08f2d071d9627899e3e72d83f60d1413704d8aa24e241a71129c39052cac221b401b3e1801a00a815a052a5e2808890e069932e4cd933e2309329069c14a069823e00a9f3a8c682120069bca07182ee48441c70568dda0bb9219069c02a0ad8d89052c02a7ce821e006815a069814a1b2869e57f808e1cd8921052d33a4cf8b9a3fd86d2023401b00a8ee2006802a7ce814a0848a4284e853d006c6be1a4802a7ce814a056802e936834a0cfa12a005801a01e81d208781c61738f5202384e21cb830246b843a0ee4303587916e45991863bb918d0b0c56a1a042b700a9f3a052802e3268c9e2989ba908fc02a15541d300a87b1071c14a0cf834a005a12a07181d211a817242fa121074c14a0cf834a005a4e22858c9a30ba56a272837e1e941c7052833e0d2801684aa02608781c613880b77c080b610941c71e990be42b414b00a815a071814a2b48aca3628abe8098eca2938a4a7fda0223b88be22fe821e07481a6312962258e88c258a41d33158c5237741c70528ad2342414b0528ac200a8ee2290814a2b08ab22e8802a28b889e3e1826e069d6321b29335052c02a05281a5070c48e023414b8508f8628a896e05241a729281a62b681c22268a2d069ca4a06981c3153940e442a526056827e3008c0a48541a77ce8a4e292815a1588f862f88c9a8af98b276683263f6414b00aa0223b8815a2d5808e1ec80320fb814a56b8462099929104bd222113843e685412317da4264e640bb70b98a102dc87a5a540b34e393461c792ad026cbb213b40672e78c6a31e8b3500cca4e95a812e04c8e724318a061d3a3b900ac09a02d976a01f87a202680ba13087321d280b202d83ea0199206082802a02b80b20fa806601f8e123838032691402b01f80b202d83ea01987a202680ba13087327ad874e1d2881e0ab8e123838c322ff8a0604b829e95a802a07081c67e2884502ec07e1e8809a01980b65da807e048403333b80322fd9da502dc07e02680669498fee02cc0b2019807e02da52602e84061e883f21cc872e2be977e0e640bb02c806601f80b6949809a89f84b21e840b301f80b202680b602e8066949811e96081a5071ce0e8c7a399069ce36643a179055c9e67ad40b3384809a019807e02da5261e891fe055a3c633f9f3602c41579498fd66de40b7026976a01f806602680b604887a102dc07e1e8809a12f80b661b413b1139841048c2ae39c40b75da809b01f80662369242) (ReplayFast.packedGroup 6 0x1cc84c5011cf86030809e00a82b6016815a18b9002030809e00a82b6236815a006805a18b830e13a935a01194ad034c44e33940c3016808e40381d1027d76a00a8ee200a805a89d8ad289e8fb2877862e034a0220418309016c1d2006832e062808e016823e0f283e6002808605680fe00a830e5daa1027ae811a0308a2a17683da25c897625e8b1210d9046027405b02381d20f283e20f9800a05680fe00a839e0069f3a0ca817e0628ee28088f8604e8e720f6816296a805a4a4819a035819d066c19a3798dda5bc419f0678c024fc8d5a654419f639843a617419b5bb96e9016c08e074818a00a9f3a0e783e60f883ca056817e00280fe39c801a0caa02204e83da058832e5258ee20b48059058c3820ad905233c8161062c01a0cb808e0f283e6056802a0c39f6e978808224383da4f3416f2818d7252541633028c026569e1e0d19cb104ee1d6243887626da0e502bc30e63b8bee3a394b62a1409f056949602b98d62df969a42893f20e49b3e3029b3501fcd46144405b0f2839e01f805a102843a57983b20ea99fe69b99aa02782620cd40ff13881d1038ce3a84f8b722dd825a28140df640843e63140c704e9901024dafa10f9ae1020d05a0158c7235f40574168a86360404b33b9d45007c04a007802a08680568c6a5be808823e456957a490a2be030a47a11880d2138a34676b8a9694d8405015c15a007404b007815a007802a094821a8c68056978890e02383da06f82c256f84e24c2804a13f8bbe2ee82ee49f404b06082d60bb9195007c21a0008c7a0079fba7f99c85007ce06000c3862e8821a000801e01282521a082ce13b80821578d2e0dd90c25eb8fb5020c00228b404b00085560e1401f0008a2e000a0220e18ba212b889e13b86821578e1e35e81762128df22c790fd000c3862e88b9e0868d7637d800200784ae2278896287890e13d891613ba2fa0128fea12b830602081be02482f65f6861e06d409359182ee493925e49588c24924083128890a0ff404b7249be216793f639a401f0e18d7608680820079c9216380de289401f020804a0e1800235d801e27f828a22a80923fa95ba083401f0e18d6e000804a09484ee03299c60b38df635d821a7e7801e0f6876e06f8c06212a1f229880c5007cdf60e18d7601282ce0868d6e38aa2fa7e7800209484ee03284f66718b9e0ac9ece0078306038824a0de9079038d5d60bd852e14c8902181924d032c2921d88675020c38635d859e086404b0e18d76086915a0e8859d000cdf60e18d6e35d821a058800201284ee094963612b833a0c9915a7b0859a13b93e609481820a79fb21959bee4f486f206689de020404b0e18d6e012889e2248bae0e1804a35b8d7608689f60c6404b37d838635b8d762e88b9e08682520b384f603283667f080fe0a5836a2739b8e6f8858e01285220db823603887de06740ff086838635b82ce37d80ca0d99fc209484f60588d762e88b9e3eda28619d930e67184a614785221f79102146825213d821a0c1859e05b880a421926217e861e51040cb09484f600081be0b3816237d838635b8d763738b9e0868fbe6f8859e163955a41e80ca009801621f8a0604984de17080de2bd87fa21283fe30180fe12c826614340df27389b642d40cb336825213d80de12985c205b880a03283ee82f416f01281fa0da40df137818a05e40030588df60e18d6e35d8b9e0868bee2f88a6a2c18afe2bb800209484f612a80de27f887e19d836680a9dd63e440df00082527bb838605b8896037416f0e18d6e08680020b38a060588df62fb825212a84f62e78be22c08aee2bf8b0635da2fa22a9dea287899605b8366126836905bc4f68f4816e093a0760ff400337d81620e18b9e2f88afe2c18a622fb8d6e456839626189f658d800213d84aa80a867614d84320eb4397086838635b8d760c6c64e167416337d83862e7890e8ca816213b8be609483f65dfa3bd058c38635b8d762e88b9e0868bda0e5915a4a79ea67bb816258d833a7e7831a29c8c3a0a7439724388760949eee62e4387490838611c8e06142853e7cd847a11c90e6490910a08684f613b955614684ba48b8d6a2879e5e4fd9fb21189b9e06583967bb846e5918bb6607453f142847a11c8dce0da89ce7cd851a12c850f0b79565142c50a11e9f36099450b7cd847a0bd847249090e6442821a13b84ba35a9e5e1939fb209c97da0be81ed12ecd867fa9e7634c942a87c4473086a386766a2ea157440f2748b327ac43f721da4c50d9cf821e082b1086c21a10342c70be917909ee4c2271886a2f8421b09e8d760d9821a90d8a4109ec36609e8d8679d8d322ae427b490801a13d827a3f683ee56b90e6442836635a8d061af864e1728472171427b490801a13b821a48b836609ea4c21aa86be681427b006821a48b910a0d9802e09e8876229808a49084ee4428c0611b84aa1aa86921af80aa4d7427b1aa8519086c36600683f623d8e96287890e24586be12c821a44290e600684ae)))) (q (q (q (ReplayFast.packedGroup 6 0x4d39ece94289f628085de88e8dca563967a32a8cf63e78f9a0738efe91d8275066c18a0bd819a09287760be9172056c9ce3b89ece056a509067c2fa45c419b006818a37f967e0bd80fe4d0819a4bf82fa45c89ce37a82f62d0a43e4d9419b006818a37f967e17f8cb20bd8dea03f89aa075936623f8b1e2e69fcd062cf763f1818a03f812226a8dea0bd9e722ea8b1e39b8f663cc82fa340916d062c01a79c8dfe61c801a3499f322eaa0ae3739e7203f818a45d89062c78c1e3d98f763cc9fd64d1418b00680fe349a0ae373818a7cc8baa79c9d1a1da82ee2418b1e2d08c1e4938f662f48f323dda1764879652739a411062c01a0cf801a26a9e7245d930203581d62c78b9a3be937d052c90678c412337f801a048814a1a3967d052de725f641230bd8dfe4f08df63b897d503fc01a03f81220bd93a20be82ea45e8dfe7f7939a052939d03fc1220bd80fe1a1936103fc1220bd818a00681b604882f608b819a3a5939a1838cae34ea43623d819e4ac8f760a4a5e63a093fe4d293060518bba420855a3f28fce1028cc23c3930e09784fa233969225980fd06dc1220bd82c600681220bd81b697993063dd934a0a493fe072903e0668d8e3a589ce90d939a54285fe0d48bba011a45605798061ab41b700681b5062c18a45e41b74ac819f0ba8121066c1221ad81220bd939d062c2fa048416331e82e5048c01a074801a4de818a5aa819a5198dce04896026ce869638196724e6950606741230068dce05896b60669466048937a06d80fe14681e2385820e5929f1a070420f2f081529548f5e306871a7b48fce3a8843e12041e3006812237381b614681625ad80fe2f081529548f5e381a21a5ac41b724381b60068162066946638581e234e829245041e3006937a070c69e59c41b72728a25067cf76592418b006816206296b24de9f3a1b19602385a61a6da418b006937a6da801a062819a519937a2528f760849601062c01a24781625ad819a5198122115937a592818a3b8894a8228dce790960205188f61a58bba7b496723f38d3a0a48e823c391f2233887223180fd058c01a4de81625ac8df60704163006819a519937a6da801a4de9e720674123006937a04882de4ac412300681625ad820e4e681e206d959a43f821a06289ce97993f625290fa59c812290a96aa5928d2a268a53d086c01a4de86be58042131a59671058c1b637d8161083ce9606d41e30068dce15d816300681b656690fe947a3862b08e1e4ac9fde05841b700681b656641d34de81c33b89b6906dc18a006819a51996b24dea5e6067c6a659c419b0069b81062c01a49282ee4de4163006924a0b6937901fc76637d847a9478ac201f414b00682f64ac82fa45e814a79c868e4d8415b97b89f6177414b3388d56041c37e3b840ff0069899029cb262418831011c0460bb9f3600680460bd91c62738a2600680460bd91c600680460bd80a654589ce3b88e0654686c653582de4f78f7a83681fa59aa59e1a983f1029c01a01182f6543890627380a6243822254440a77cd801a01182f6547801a01182f6029901a0b782ee4f78c5a47140a700684f200680460bd8dfe545a42a2d580a65468de6543801a53089062d09d7a2439511029c01a947847a13983020a99b71011c01a40692da01180a603f92ea04192f237d9b4a80886aa87f834e76590c21394107006810645889ce36380fe7cda43e0f0410700682fa4b640ff3a58045029c01a4b680a64ba8dfe37892f1029c01a37c92d9011c01a4b680a637f92ea01182ea1329299029c0a200680a64b682ea4a68f7600692da4bc92e20ba929a0fc90260be8fce7cd91623c392de64d94ba2f29239028c01a02840a700692da0be91621e6801a01192ea4b6823a4bb86b20d389ca40680fe0ba81ca4a682323de8b0e3faa59e979838a07e80a648e84f20578e2675884ce66b404700680464bb92da33885fe0418e164bc86ee5329f3a4b9410703f801a041929a4b69e720be9161041c01a0ba92d903fc01a0fc9ba64b6868e4bb40c301c807a949408f0069a0501be52662c9241016c01a0da404700692d20bd94f100cc01a169402b01b9c05006c02a006804600ca31a360a2be34d805a217846a32992021108456138849295783a63ff909d016c032011801d00cc01a0118032766815a28a89ca2738f8900cc03202382ca39c403307081d1006c04608f801a3b880c200c805a2de814a21b842616787e287b405b91b815a80880460168b6e0b08f868fd405b91b9f2e2f982c100cc04608f80c200ca46e056a0223b884e27c8805a1a0884a0b08c122db8be224399c5016e02291b9f220418b7a052827e122805a09b969a0849546557953243b8c6500cc7ae0a8825200c886d030cee2006823e011a5be2e7801e03087ae0a897b642f8e7200d84166d140c3011801e0239f6e3cf873225b8e71027dace1129b19016d6ca2e94047030809e0169ebe18b801a45280462b28f860d095b296a81e213a802a574808e) (ReplayFast.packedGroup 6 0x2b78aea6538ed22db80aa416907a11040071ca8ed6237835a0d58a36001882d042c1a210e98dd000ce960f083867cd8002125848e08580fa09083863a5800212582167cd80fe24184ce0b784b1014ca2a7cd80fe3a59f660e18d7635b83c20e283ee0f98002123805a650a62a014810a970849a0d381fe0d444cf27380590f0e32a90f83c2916424303f803e12188c20ce890e133a436090915d148c82a03f451f09482a25ec451b0838a25144ce9600f450f7cd87f203f450b2c780fd0cec33a0bd92b5140c47a9478ac237d9f7a140a03113fc4ea00f837e86243474ec82f60d143d30b082ee0c0401b00683d10bfc01a0bf41ff00681fd12cc01a12c400300680010c8c01a0c84043006804113ec01a23c409b006809913dc01a5ab40b300680b113cc01a16d44ef00685a113ac01a15d449f006849d139c01a14644e30068595137c01a157403b0068039059c01a05944cf00699d5132c01a60a44c70068cbd12ec01a57344ab0069321128c01a5e6448700692c5120c01a38b4473006964511bc01a4eb446300692c1113c01a63e44430068f8110dc01a559443300689dd109c01a60244130069761101c01a50143fb0069591090c01a09043f7006871109ac01a09a43f30068f0904dc01a04d43db00686d50f0c01a7bb43b7006a0890ecc01a91c43af006a3f90e9c01a8d843a3006a2690e5c01a41d438b00684f50e1c01a13b4383006965d0dec01a596436f00690c90dac01a4df436700696b90d4c01a581434700696c50cfc01a493433b00694690cdc01a593431b00696cd0c2c01a4964307006921d0c0c01a49742e7006935d0b6c01a58f42d700692310b4c01a43842cf00693450b2c01a45d42c700693890b0c01a4e342b300696110a9c01a578429f006877d0a5c01a56a428b006958109fc01a4c0426f00692ad099c01a51342630068785097c01a1e042570069615093c01a5a1424b006968108fcb3e0fe804508ec11a05042372f3803d012c96a10e841201283a908bd3ce7ac421b2748d3d074cd6a52941cb37f8de600f412300693660bd967500fc03e5f681c900fc03e90e81d100fc1ca0ba803e07282f64c48bbe04881ca90d97d9084df3603f412307282f600f93120488152805820f24580fd048c01a3c38fce07282f64af803e4c4891604885664f1a0a21218c6d07ac1d607041e31fd9e7e80889c62f48bc636b8da60398116049a01e7e7a3fe2499065039d12e03989261f68a71072c01a4e182ee49589ce802801a4e182ee49589ce0b7947200f95a67cda43e03f80a607496da2f28f0e3f3a0a27b4959e59f415b00681d6910403f006803e05681ca51c81d77cd80a5072c01a056931905de51e11e8df62b08bb1056c03e5f79f36048403f006803e0bd86de006803e0bd97d2006815a59f855e00f82f65b681e25959fe23f28fc207581ca05d89ce90d894a4fd85ba0119f3624380fe074899e30f41e3006803e0bd817643e97d1075c01a0bd8696583403f00681764e181d607897da07a90fa006804605693c6157803e3f38f6a7cd85ea3078baa8ca95d907ac01a273938605681764fd8689078c90224181d240580fd075c01a18641d300693aa0bd96bd072c01a072938691097d1072c01a0bd82fa9109185070c01a413415b006815a0bd86de00682f61d88e825f4419f006833d062c6aa0d3415b00693865f7a5e65f640a700680fe0158dfe04880a64e29386379815a4c0818a2d0937d062c01a04880a6067917605680564e28dfe4e18de606280fe24180d621d890e61a81c265181b736c8daa201419f00680a6048815a4c080564e28dfe4e180fe2739b4268d415b006812202990361de8b0e00681220299176075937e015938a37f938637980fe26c8efe3e6a40e4d186ce006812202980564e28dfe4e18de603f9176075937e26c8efe3e6a40e4d1824a23e87720ed40a7067812201580a60068dce0bb8a89029c01a048805606781ca496815a59689ce37f96d616c80fe06d801a26a81661fc8b4256a947a0118e5664c80a5072c19e0068256015812260241c364786425c7419f1a98189048c12237c818a1a3819e0bd80564d598b6056c7760928159067c01a0bd8056067812232c85fe06280fe26a863e04d8b1e7d88f9a3bf82fa46289ce06d905e1fc85d630f931651e804506de43e4eb419f1a38189066d92219198dd015c01a37f8df63b8819a61c801a0668dfe37d8ee2947847a2b08d7a34b818a18f81b63878b9e5b0800213b90560679f4e0158b062f3a1de55e840106dc01a07a419f0068c72000a1822f3419b37d8dfe0488d7a3b8a00e37c80fe6c8a621062c18a46d819d062c19e06682f60629e7262d419f06682f606293720bd8df63b8819d066c01a19f818a066876a3a081c200681b649641c30bb801a4e281b701f8b81066c01a5a0935e37d8ee2659418b006818a37f967e066935e659801a2738a123558de6278801a03f8b1e241823227390e226a8dfe2d095821de8ee2)) (q (ReplayFast.packedGroup 6 0x1289c603aa0220758b9e28089c67ac907a218888a35d81ba37d85ee09e81260a6828e0978249001c00200796662e78ba207580fe0e283e6001809a02740070e18456000801e0e283e60f2839e03f804e14e9666075889e05880520a7810a69799ee001879a01a819669e8482662405300f81d601440ab000801e0f98281027c0fe09182aa0ac8b1e02581da086803d026c002007804e0e2832a0f9800a2e885da3358d2e35c9c8a137814a00f405343084de2c783a9013c002007966610b800a091a1828099f5201380fe0ac88828c0a3c209c8059013c0020079f52857891611d400301383160e1848e05d8e96137803e014838a0278b96124840a077824624580fe2c78c223d88e9e000831e599845204f809a28780f212c409b6cc818e655404f0c5838612381763a584de00f80520e2839e027849212284560b18246026811e7ec976a2289ea23df8862013821e03f8b1e052987670c9e2e7278d76152856e0d7409b1248246000966604480aa073816603f818e61d40533a58386123809e03e84f20e1848e027809a28780fa014409b0278ab22458b4a2bc8a6200f80fe26a88822278b16091838612383160268b961378c223d98f320e283e602e80d25d584465e540d3027810e0e28ab20f98386123848a81e816e310842e524a5ba167a3d287b40bb2c59e4e02e8f723118cf60e982f63e840bb062842e36783a69068eb5027c09e5da809e0e1849212382c60c581de091838a0f883e63a5817613780d2150879202e80f201689ce87d84b20b7843503ce17641a832a10b40bb025817e41a9b76016409f0278386124848e0c5838a3a5803e6b48192065845e0e8940e14280f203d906a016409f04784663608d8609181de0b183867ec838a3df9ea2013808a027848a3a589160ff811e3df84923f4990610aa01a016409f0e78492123848a02781a610788a696880ba3ae887a7ad81562ad8d060c4842230d88e22cea31e327853a66c835e70985ae1e380190b1c4960e141df07783850a5c29603f42b30aa816610e98d9085c0fe3a582150aada9e10e9d250a7ce0608542972c7a05200f41df24381dd092c1d62e8905a41b8ece5db41df21d81de007800a93080fe091838a0f98249086c21a59b424b814803e2f784de0528b1e749843e10e9e2a16f9a9d091c95e07dc90603f41df125849223a41db3098c8a809404b00783e6218888a2288ad611d800a07581da41b816e34b834e10384de01241d70c3831600741cf0e283e20f9886105ac3e20e2404b722804a00f41676a298526a78862148406301881d624581c1018c06211b9dd2091406303f829609181d6131816a0bd816623e80620c681522f2a5523c38e4a3f39ed20de81ae035830a07d84c906bc1520aa81ad018c99e05a8a0e23e81d60598246272829613182f627e81522f28b169548f0e3c68fce7b4a0a20de824a3ea8c46269893a0c281ce07780620ac429707584e9091c16a0bd84ca05a82f60568425075c16a0bd81d6132416705a82f60a5824613d816a13a84c60bd837a0b7846224081660a7824a1c182c6041a61a90d849e0c6891601180fe10483b90b1c16a0bd84250a7c16a0bd82de118a5e61094247091816a0bd84c9091c16a0bd829605990fa109416b0b198b605a8136273824690f846d05ac3c64c582c60ba8462059816a79c8e8296784c61b4824611b83c20d642470b182ea1188f764d59e721318cb637883c64c58da23f38f0e7cd8bca03f416b0f193160b182ea11889ce059829e02f85163aaa0ee13181fa6d38de20fb8cc605a824611b850e1bd43ef0b182ea05684610a7c3c60b182ea11881660568dfe0a78b0d0f1c2c60ba8462273816697993720f180467cd80fe02980da13186e237883ee43e93567f88fca3cc8e5600fa61a4ee899e289a43e23d943211b43ef0b182ea118a5e604d43c70b182ea118a5e605989ce4fd81350f0c232971866e7c58076057435b00f837e0e3a41603f42cb0f1a3b106ad2420948b7212b83264f99fb206a93d1033e5260339a6a3fb9241085cb1e00f40cf949835a6fc9f3603384a265a924294980fe2098f42221a07a490a5260478f7e16240cf0339242949811e119a47e0b280fe0f09bf220a8cfe0858c7231e8fd24078b55085d242949811e08543c383a8d850b2e5260b2835b0229b790b2c35a0339242949811e1198d863218c7231e8916490a52604784663619bf265a85463ae910227182c90d6e526490835a047846631e8d850d6c06e00f9f3603f8fd22c78cfd0b2cf4269a882603f88622ce9ffd02ec86203f928a0b2844a02e42cb4249e15069c1a678d40ef0b286ca0c2400f03b800d0d5c2f64d043534c282f610c409b37d80990d3c9f22808601085c46636141ff39c8e59066c4b661b40ab790817d001c3e2615976a0e183e2017a1822b2808664583ca62f839e0c38006129987a22796fd001c45614e98de1e6819a64891e216b800636380aa0d68e863b18eda28f40ab648805e) (ReplayFast.packedGroup 6 0xec2f62f5a61a00e8061015df360128042006805600087c603f82f6018805e9028c4601a803e986803901ac90632c8b1e2d09fae5068f661fb8e6e2ea946e019c2de0ce405f0bd820200ec6c600e40570bd818600e80021b18061014cfba10c8bee06084066c3404f1c68716121404b13a8dfe00f8de60008061010c04237384ea80880a5010c01a1b280627cd80fe010871a0e38511010c0fe02982ee0bd83023b8a4360a789fa243834500dc6a6048401f3118c4a9478061006df360fe80fe00682f60158382241801e3b88e060a7803e3d686d21c38e820b6401f0bd801d006c01a0fe890e07a401b018801a00f8de60bd8336008cb42084401b0fe82f601886c60a9801a007c2ee0c1401b37f83820db84563de83b697181fa051815e3db8335002c00a83c801600d81e1002c7f624489c68759e7e83c8dae8db85722f18bd2039400716390b616740030008006007a52600283ea082801a0a78211007c01a381801e0479fb2002401f006800a000800603092426aa83ea050803e0749e5d006c00a00080060308d828e18d8a34d8d3a01b881a8ba801a4808051006c00600280020308d8a3608d3634e806e206a2ea0fa820a481803e33c801376d9a4d001c0220078b7a10a812a005a38e7ad8006004800a000804235b8df6381a5c2260897e24982a20bca4e62b283420f39f360dc84c206c9d52149979e0064043002801e0088b7a10a8a2a27189ce5ee402300180120008252570802207c8042288a08227180fe30988224aa404335d8002004802200195c2814884e00f92a233b843a68b402300480020948aca002807a0d0800627a802234d8d3235b8d722cd8235008c012000825200285e200195c209689ea2258fb60589dea00f80fe0a78bcd007c00600080120028d3a0078022010825a7f040430a68aca01e83420f389ea2de812a04c841628189820ef9f365ee897e7a9a59e02b819e5a7975d008c00a00785e201e8d3a000801227a8aca0d0800e0088042002801e17880060008012570907e00f8bce0a7820d008df020088059010df36001800203f82961be401f0048002007800600480026f389160854007000801227a800a0fa82a2094851e2de8042220804a10590c68c0800a2158002243807e8899fb613683de001404b010800a215801200083ea09482a25b7a5c25ee8d6e9819c05010c012000800a0fa801f0918205004c00a3fb800a01c8002075801e2e8889e22888920fa85e2877801205085be0469e5e019816e34b84de4cc803d004c3ea7cd80fe27d89f25f897e620897e9002c0420128d7635b80120028002355801e0c99f3603f88a22278f7e241844e76197e675b9b6e07181e6752404b004800a00080ce490811e050818a0229ff601289163d084ee1af808d012c00a0048002562804238180ce490811e050808a35a996a193a31e24f80fe79b829e33f4043004800a000804236092420478465010c556004c00a0008252004804e5b74013000800a94980aa22088f6026851e0a889ea8c0891601f80423818011010c00a0008042701400b0178002160809e020804a017800200288da35b8b96561825a01a8dce23d88823eda30261ba5ae0af81a21799a021918792048824e0fca55243d409f017809b0008099020c002017804a01a8e06020809b2438581020c58223d8916004ca1e12c82de090400b01a805e0128002381803e027800a0208d8620785824ef80c60ab8a1e026986e7ba8e19002c09e0128e0601a805e0008b9e1608aca245890e61b812a2e18a568ec817a1b9845612f824200498f60b783420d2800a0899b89027c05e01280020278d6e02e888261b812a295a3b212f82b902ec05e02ac002160409f0128e0600f806a01780020318082361881e09d8582026d3be24580fe03581a265f81ed020c05e000804e119406b37d8049017c04a000805e22785be7cd81f65f9405f5da80020378086065a102024404b017976a808805e0c3800203f804a05ca0264f68e963b2975a005a3b2119807e35f803e13789562c79d95012c0fe017800201a9ebe5d68aca0b2907e56f804901ac32e0ca805e000806a6c1812a2e1846a8ec9f02119847e900802212f9d6a6939d621e5813e02c406b0ca813a0c381620cb8082297805e000806a076975a35c84de3ab90561009e9636e406b94784dd017ce96000805e7689586236a02203f8a2e22592aa20a95c235e84dd017c0864f6830e058805e360889e224823a305405f0008d2e017a02222788a203f84de0e6405f00080531379cdd013c12a61b404b011803e0368b29002c27e1088471001ce962d54003000801e012808684080aa00280fe001800205a8e9600f8b1e01781960e4404b02a8006000905200280fe11e8e960a784de0ad400b000838a00283e6007400b24583860e28006000824604b922e0738476555814200283e20f28ad62239e5e046906e34d8d2e09e822d001c0062458002007804e0e2832a0f983ca0e18006599800a))) (q (q (ReplayFast.packedGroup 6 0x50803202180cd009c89e00784ae021802605080de04581960244027007889e030814204680263fb84ae94a8002018801a083890e013a5f61a880321ad832e4ff800a01f802e02a401f0008042007820e0e2801a00d803200e800201886b6029832e0ca805e243804202a802e01f87620329d1a0a49ece347809e26b808100bc002018814e3db809e00b837628782e26ec808100dc0020188096012805622780362438dfe74f81be1ad80b9025c04a015889e00d820e00f8b1e2128ab2880404b00d801a0129d9a025820e2438002287837e012838a018803200f8b9a1a886b626a8b1e00280aa3be876635180d61268081025c01a012838a0e7800223d806200c86a21ad853a00280ae029890e37f80ba02a809e8868d223cd40370008042007c05e00684161238496124838a000806200c8b9a90086b6029801e262852a10892ba02a941e08387e601f803e00d80a1007c09e24380aa85d801e523401b0e180da00680da038809602180b602688d902dc0da00580b5036c0e212b80da2278a5661b40db0338031006c0da7a8801a03880c703180020188b9a0689a41036c0e622580e2227809b4aa958622780562b2820e20a80da8808dfe02640e72369aaa01781427978d46026c8f602640e323d80e212b8fee94982a22de81fe026c20e24384ea02640e30fa800201888f6083890e0108b9a0268dfe00f8b1e036889e763409b00080620d4a21a3d786b63c08099022c08a08f40db570801a08240672ac806601c81a9034cf9697d408b0228251026c09a44380a902cccba415837d007c01e02c40bf00784b902ec01e11c40af00783b102ac01e0da40a700782cd028c01e4e0409f00782c1026c01e09f407f007826d010c06207284e900ee402017403724689aa32c9ce608a8f2500bc76601f40232b2a26d007c0021b28061006caca01c400b00282fa0bb82e5002c042006806200e802237f803e002809e02682e60ba8dea00b801e02f803617f8eb2398401f010803a008809a0b982ea00b801e316409b010803a0088dfe00682de028400b010803a008801e02982e600282de026802e771934d029c04200e802237f801a0ba80a3056802d00ec042273803a90f812100ec04200680623758d8e0078bb600ea4ca1b48b0e00b82de028403b00e8cb600d895a02a87f22ed890602b803e3f28fce3f08f0e30f88ca2f28046053809a824802d00ecbb601080aa24180ae00f801a0188dd63488d8e007a56e3658fce05381523da802e0268c1e52e8b2600e80461ac80a502bc0420068d8e3388105006c0422738a2608380422739f660088e9600f8a26006890e04840ab01089ce14640a712784a900ec0420b98d8e00789ce0b7826608c801a00f803a3a5809e018899e1b1a11212a8ef61278c3e01140a30fd802d027d36a0bd8331026d2fe0bd8289023c002038408b1228199020c00203b407f9208d0d01ec00296a4073000886d01bc00263b406b000a05d019c0022e940330008031017c0021284057000a46d014c00256c404f2048101010c2d60bd917100dc3560b6402f1f38265008c24e0bd9375007c2d20bd902d006c8fa088400b002805a90e800a0068065002c022006800a0bd801e7cd80fe029834613a802e048870e8288fce3da82ee0cf89ce139838e8519b1e00f402f3dd8009007c01a00882f600b8366007800a3118042245a02290d833e2698f1a7b7804e803875e00d8061013cdce0d1a0a20489ed67c6837d010cc4600680220bd802e0d9801e002845603f80a626783460d48bee13a80423c69ede82881227b59f1a81a84fd010ca0e008801a0bd89a624e8eb20cf402f0068022007800a1f98286048802e1a9806100bc7e60a181227f9a00e322803e0d187d61c3838e03f4023243802237f800a0079fe607040230028022833803e11584ea7cd890e03f80020df8362052402390e8fba02980a202980fe0a4801e00284560bd9fe600f83d20e382ee138401f000801e01886c60bf401f006800a3dd83220028f7611580be00b82f604d8e963ee803e03f8b0e1b4838e0958696093401b22e84560bd801a10c8bee007815206083866bf401f00682f60029f3603f88fa13a88ba11584322d0815244389fa00f8f063c58b162728f12393845a0a78faa0188c4628486c61a98f760eb84fa0938c8236581ae0cc895a24d401b37f803e00080623798021002c042016805e015801a0108456273801e03f804e09882de7d98009013c2de11582f601a804e014406b0bd8396140800b0bd8396115891600282f609a84560ce81821018bbe2408be9007c9ce006805e0128056010845601a801e0f6819e013406b017803e0128b42010845609882de0ce8876875890e06d401f00f838e2d089062c7881233482f60b78396121833a140803e007890e780a06a77d405f015804a010801a1158dfe09882de37f804e1219ed23f38f0e3da82122048dfe1218bba11589064438c1a0ce8b9624385064359dfd015c0560108059) (ReplayFast.packedGroup 3 0x1800e0198089003c00201880061ad800a009801e2b2800e02f807201e884d003c00a2b2805e00c801e00989ea006883e00080621ad800a009801e01b890e02e86e5001c00a007802600680062b280220f3808e01c806e13584d289581260af890e05e400700c800a220802600784ae0a880662de95f201a805200380062c7820d003c2a200580765b7a07a166400700f80021638006043a07a52f83d5002c0320078026949802e0fa820a030800201080120ab88da01889ea006820e2878b261a88046002832e106841602c800e034402f009801e0314027007889e009811e)) (q (ReplayFast.packedGroup 1 0x1a436001800207a8059001c0260078002010800a2258006452802a8be40070028026007801a) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u56 (R u22 (R u8 (zu 23 0 [21,7,55] (by decide)) 8) 22) 56)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25827 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1040 u92 92),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2845 56),(R (zp false [17,23,57] [] 0 0 (by decide)) u24 24),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z190 u72 72),(zp true [31,35] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1267,(zp true [19,28,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (zp false [3,23,53] [] 0 0 (by decide)) u24 24),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨Z3077,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3077,Z3077⟩⟩,⟨⟨Z501,(zp true [11,22,62] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1422,(zp true [25,31,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u24 24),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u112 Z3300 112),(zp false [30,39,57] [] 0 0 (by decide)),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1584,(zp true [41,59,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u24 24),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1105 22),(zp true [14,26,59] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1873,(R (zp false [3,5,23] [] 0 0 (by decide)) u24 24),Z1873,Z1873⟩,⟨Z2942,(zp false [17,51,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(zp true [38,59] [32] 0 1 (by decide)),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1309,(zp true [19,59,61] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R Z2202 u110 110),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,28,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u30 Z1467 30),(zp true [26,28,59] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u24 24),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3357,(zp false [51,54,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z932 u86 86),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1604,(zp false [5,30] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨Z2670,(zp false [6,57,63] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1172 u24 24),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1972 102),(zp false [3,6,54] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2988,(zp false [18,24,53] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1343,(zp true [22,28,31] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,6,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3208 u94 94) u110 110),(R (zp false [23,39,54] [] 0 0 (by decide)) u24 24),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u30 Z1520 30),(zp true [28,31,61] [] 0 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk113.1.1.1.1.1,(zp false [5,30,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z980,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1621,(R (zp false [17,23] [40] 1 0 (by decide)) u24 24),Z1621,Z1621⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [25,61] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1189,(zp true [19,22,31] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2017,(zp false [3,18,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [11,19,28] [] 0 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1398,(zp true [22,35,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3261 u111 111),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z767,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨(R u30 (R u22 Z1537 22) 30),(zp true [31,38,61] [] 0 0 (by decide)),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z1005,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2807,(zp false [17,18,53] [] 0 0 (by decide)),Z2807,Z2807⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1068,(zp true [14,22,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1837,(zp false [30,54] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2857 56),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1281,(zp true [19,31,38] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R u112 Z2080 112),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z3102 u92 92),(zp false [20,30,51] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,25,59] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,(zp true [25,31,61] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk45.2.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨(R u112 Z3309 112),(zp false [30,57,63] [] 0 0 (by decide)),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1588,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1588,Z1588⟩,⟨Z2626,(zp false [6,33,39] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R u22 Z1118 22) u24 24),(zp true [14,28,38] [] 0 0 (by decide)),(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z1881,(zp false [3,5,39] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2962,(zp false [17,53,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u8 Z310 8),(zp true [41,62] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 Z1313 30),(zp true [22,25,31] [] 0 0 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2206 u110 110),(zp false [3,51,57] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3153,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u92 92),Z3153,Z3153⟩⟩,⟨⟨Z559,(zp true [11,31,41] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1503,(zp true [26,31,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3412,(zp false [53,57,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z941,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1608,(zp false [5,57] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨(R Z2677 u120 120),(zp false [9,18,39] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1177,(zp true [14,38,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u102 Z1979 102),(zp false [3,17,18] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2993,(zp false [18,30,54] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [22,28,61] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,6,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3220,(R (zp false [23,51,54] [] 0 0 (by decide)) u24 24),Z3220,Z3220⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,59,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u30 (R u22 Z1524 22) 30),(zp true [28,38,41] [] 0 0 (by decide)),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,33,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z985,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨(R u30 (R u16 Z1628 16) 30),(zp false [17,54] [40] 1 0 (by decide)),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2731,(zp false [9,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [26,38] [32] 0 1 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1196,(zp true [19,25,28] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2029,(zp false [3,20,30] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u24 24),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z471,(zp true [11,19,41] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1408 u92 92),(zp true [22,41,61] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3265,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1572,(zp true [31,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 29 1 (by decide))⟩,⟨⟨Z1019,(zp true [14,19,25] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1756 u38 38),(zp false [20,57] [40] 1 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2830,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1090 u86 86),(zp true [14,25,31] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1849,(zp false [53,57] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 (R Z2866 u24 24) 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [31,61] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1287,(zp true [19,35,38] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,30,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,33,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z512,(zp true [11,26,35] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1433,(zp true [25,35,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp false [5,20,54] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3319,(zp false [33,53,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z894 22),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1592,(zp false [3,51] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R u56 Z2646 56),(zp false [6,39,57] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1161,(zp true [14,28,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1886,(zp false [3,5,57] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2971,(zp false [18,20,39] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z342,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z342,Z342⟩,⟨(R u30 Z1319 30),(zp true [22,25,62] [] 0 0 (by decide)),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u30 Z3176 30),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z579,(zp true [11,35,38] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1509,(zp true [26,41,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z960,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1612,(zp false [6,30] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [22,31] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1181,(zp true [14,41,61] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u102 Z1988 102),(zp false [3,17,39] [] 0 0 (by decide)),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2997,(zp false [18,39,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zp true [11,14,35] [] 0 0 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1360,(zp true [22,31,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,9,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3236,(R (zp false [23,53,63] [] 0 0 (by decide)) u24 24),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u30 (R u22 Z1528 22) 30),(zp true [28,59,61] [] 0 0 (by decide)),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨Z991,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u102 Z2777 102),(zp false [9,53,63] [] 0 0 (by decide)),(R u102 Z2777 102),(R u102 Z2777 102)⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [28,31] [16] 1 0 (by decide)),Z175,Z175⟩,⟨Z1232,(zp true [19,25,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R Z2043 u111 111),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3052,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z480,(zp true [11,22,26] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1412,(zp true [25,26,31] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.1.2.2.1.1,(zp false [5,18,30] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u56 Z3273 56),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1576,(zp true [35,38,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,20,23] [] 0 0 (by decide)) u24 24),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1027,(zp true [14,19,35] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u102 Z1774 102),(R (zp false [23,33] [40] 1 0 (by decide)) u24 24),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2834 u120 120),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u30 (R u22 Z1100 22) 30),(zp true [14,25,61] [] 0 0 (by decide)),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1862,(zp false [3,5,9] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1305,(zp true [19,38,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2175,(zp false [3,33,54] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,28,31] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1437,(zp true [25,59,61] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u24 24),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3326,(zp false [39,51,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z925,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z925,Z925⟩,⟨Z1600,(zp false [5,17] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨Z2662,(zp false [6,51,63] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1165,(zp true [14,31,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1890,(zp false [3,6,30] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2979,(zp false [18,20,63] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z346,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z346,Z346⟩,⟨(R u30 Z1325 30),(zp true [22,26,38] [] 0 0 (by decide)),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,6,18] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3189,(R (zp false [23,33,53] [] 0 0 (by decide)) u24 24),Z3189,Z3189⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,35,62] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),(zp true [28,31,35] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨Z969,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z1616,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1616,Z1616⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,23,51] [] 0 0 (by decide)) u24 24),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [25,28] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1185,(zp true [14,61,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R (R u102 Z1994 102) u110 110),(R (zp false [3,18,23] [] 0 0 (by decide)) u24 24),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,14,62] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1371,(zp true [22,35,38] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.2.1.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3246,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z724,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u30 Z1532 30),(zp true [31,35,61] [] 0 0 (by decide)),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨bk113.1.2.2.1.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z998,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [20,24] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2791 56),(R (zp false [17,18,23] [] 0 0 (by decide)) u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z183,(zp true [28,59] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [19,26,31] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2048 u111 111),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3070,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨Z488,(zp true [11,22,38] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1417,(zp true [25,26,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.2.1.1,(zp false [5,18,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u56 Z3282 56),(zp false [30,33,53] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u16 Z789 16),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1580,(zp true [35,61,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.2.1.2.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z1036 u92 92),(zp true [14,19,61] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [23,57] [40] 1 0 (by decide)) u24 24),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2838 u120 120),(R (zp false [17,23,33] [] 0 0 (by decide)) u24 24),(R Z2838 u120 120),(R Z2838 u120 120)⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1041 u92 92),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2846 56),(R (zp false [17,23,63] [] 0 0 (by decide)) u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z192 u72 72),(zp true [31,38] [32] 0 0 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1275,(zp true [19,28,59] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R u56 (R u8 Z2068 8) 56),(R (zp false [3,23,54] [] 0 0 (by decide)) u24 24),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨Z3089,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z505,(zp true [11,25,28] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1423,(zp true [25,31,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [5,20,24] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u112 Z3302 112),(zp false [30,51,53] [] 0 0 (by decide)),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1585,(zp false [3,9] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u24 24),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u30 (R u22 Z1112 22) 30),(zp true [14,26,61] [] 0 0 (by decide)),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1876,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2946,(zp false [17,51,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z300,(zp true [38,61] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1310,(zp true [19,59,62] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R Z2203 u110 110),(zp false [3,39,63] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk109.2.2.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,28,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u30 Z1468 30),(zp true [26,28,62] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u49 Z2505 49),(R (zp false [5,23,54] [] 0 0 (by decide)) u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(zp false [51,54,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z933,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨Z1605,(zp false [5,33] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨Z2674,(zp false [9,17,24] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1173 u24 24),(zp true [14,35,61] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1973 102),(zp false [3,9,20] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2990,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1353,(zp true [22,28,35] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.1.1,(zp false [5,6,33] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3209 u94 94) u110 110),(R (zp false [23,39,57] [] 0 0 (by decide)) u24 24),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,41,61] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u30 (R u22 Z1521 22) 30),(zp true [28,31,62] [] 0 0 (by decide)),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u113 Z2521 113),(zp false [5,30,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 3 (by decide))⟩,⟨⟨Z982,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1623,(zp false [17,30] [40] 1 0 (by decide)),Z1623,Z1623⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1190,(zp true [19,22,35] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2020,(R (zp false [3,20,23] [] 0 0 (by decide)) u24 24),Z2020,Z2020⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u24 24),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,19,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1400,(zp true [22,38,59] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,17,39] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R Z3262 u111 111),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u30 Z1538 30),(zp true [31,38,62] [] 0 0 (by decide)),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,9,23] [] 0 0 (by decide)) u24 24),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨Z1009,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1731,(zp false [20,51] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨Z2827,(zp false [17,18,54] [] 0 0 (by decide)),Z2827,Z2827⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1082,(zp true [14,22,59] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1840,(zp false [33,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [31,59] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1283,(zp true [19,31,59] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R u112 (R u102 Z2086 102) 112),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R Z3103 u92 92),(zp false [20,30,53] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z509,(zp true [11,25,61] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1429,(zp true [25,31,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,20,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3312 u120 120),(zp false [33,39,53] [] 0 0 (by decide)),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1589,(zp false [3,30] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨Z2628,(zp false [6,39,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1148,(zp true [14,28,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1882,(zp false [3,5,51] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2965,(zp false [17,57,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z320,(zp true [59,61] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u30 Z1314 30),(zp true [22,25,35] [] 0 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3158,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z565,(zp true [11,31,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1504,(zp true [26,31,59] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3413,(zp false [54,57,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z957,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1609,(zp false [5,63] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨(R Z2679 u120 120),(zp false [9,18,51] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [19,31] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1178,(zp true [14,38,61] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u102 Z1981 102),(zp false [3,17,20] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2994,(zp false [18,33,39] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [11,14,22] [] 0 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1357 u92 92),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,6,63] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3232,(R (zp false [23,51,63] [] 0 0 (by decide)) u24 24),Z3232,Z3232⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,61,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u30 Z1525 30),(zp true [28,41,59] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk49.1.2.1.2.1,(zp false [5,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z986,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u16 Z1631 16),(zp false [17,63] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2734,(zp false [9,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [26,41] [32] 0 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1197,(zp true [19,25,31] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2032,(zp false [3,20,33] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u24 24),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z472,(zp true [11,19,59] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R Z1409 u92 92),(zp true [22,59,61] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u56 Z3266 56),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1573,(zp true [31,59,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 30 2 (by decide))⟩,⟨⟨Z1021,(zp true [14,19,26] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u102 Z1768 102),(zp false [20,63] [40] 1 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2831,(zp false [17,20,30] [] 0 0 (by decide)),Z2831,Z2831⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1091 u86 86),(zp true [14,25,35] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1850,(zp false [53,63] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2893,(zp false [17,30,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [31,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1301,(zp true [19,35,59] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,30,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk45.2.2.2.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,26,38] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1434,(zp true [25,35,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp false [5,20,63] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨Z3320,(zp false [33,53,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z907,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1593,(zp false [3,53] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨(R u56 Z2647 56),(zp false [6,51,53] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1162,(zp true [14,31,35] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1887,(zp false [3,5,63] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2972,(zp false [18,20,51] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z343,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z343,Z343⟩,⟨(R u30 Z1320 30),(zp true [22,26,28] [] 0 0 (by decide)),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,54,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3179,(R (zp false [23,30,39] [] 0 0 (by decide)) u24 24),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1510,(zp true [26,41,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z962,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1613,(zp false [6,54] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,20,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [22,35] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1182,(zp true [14,41,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R (R u102 Z1990 102) u110 110),(zp false [3,17,51] [] 0 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2998,(zp false [18,39,57] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zp true [11,14,38] [] 0 0 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1361,(zp true [22,31,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3239,(R (zp false [23,54,57] [] 0 0 (by decide)) u24 24),Z3239,Z3239⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u30 Z1529 30),(zp true [31,35,38] [] 0 0 (by decide)),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 22 5 (by decide))⟩,⟨⟨Z992,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R (R Z1673 u92 92) u94 94),(zp false [18,51] [40] 1 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [9,54,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [28,31] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R (R Z1249 u86 86) u120 120),(zp true [19,25,59] [] 0 0 (by decide)),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2044 u111 111),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3063,(zp false [20,24,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z483,(zp true [11,22,28] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1414,(zp true [25,26,35] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,18,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u56 Z3275 56),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1577,(zp true [35,41,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1028,(zp true [14,19,38] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u102 Z1775 102),(R (zp false [23,39] [40] 1 0 (by decide)) u24 24),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2835 u120 120),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(zp true [11,25] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1101 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1863,(zp false [3,5,17] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z244,(zp true [35,61] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1306,(zp true [19,38,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2176,(zp false [3,39,51] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,28,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1438,(zp true [25,59,62] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u24 24),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3337,(zp false [39,53,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z929,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1601,(zp false [5,20] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨Z2663,(zp false [6,53,54] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1166,(zp true [14,31,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2982,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u30 Z1326 30),(zp true [22,26,59] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨bk107.2.1.1.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3195,(R (zp false [23,33,63] [] 0 0 (by decide)) u24 24),Z3195,Z3195⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,38,41] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z970,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1617,(zp false [9,39] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u24 24),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [25,28] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1186,(zp true [19,22,25] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R (R u102 Z1995 102) u110 110),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,53,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,19,22] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1383,(zp true [22,35,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [5,17,23] [] 0 0 (by decide)) u24 24),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3252,(zp false [24,30,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u30 (R u22 Z1534 22) 30),(zp true [31,35,62] [] 0 0 (by decide)),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z999,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u56 Z2795 56),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [28,61] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(zp true [19,26,41] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2049,(R (zp false [3,23,30] [] 0 0 (by decide)) u24 24),Z2049,Z2049⟩,⟨Z3073,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩,⟨⟨Z489,(zp true [11,22,41] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1418,(zp true [25,28,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u112 Z3293 112),(zp false [30,39,51] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1581,(zp true [38,41,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,23,33] [] 0 0 (by decide)) u24 24),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨(R Z1037 u92 92),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2841 56),(R (zp false [17,23,39] [] 0 0 (by decide)) u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,61] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1042,(zp true [14,22,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.2.1.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2851 56),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z193 u72 72),(zp true [31,38] [32] 0 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1276,(zp true [19,28,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R u102 Z2076 102),(R (zp false [3,23,63] [] 0 0 (by decide)) u24 24),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3100 u92 92),(zp false [20,30,33] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,25,31] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,(zp true [25,31,41] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3303,(zp false [30,51,57] [] 0 0 (by decide)),Z3303,Z3303⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1586,(zp false [3,18] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(zp true [14,26,62] [] 0 0 (by decide)),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1879,(zp false [3,5,30] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2958,(zp false [17,53,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z308 8),(zp true [38,62] [32] 0 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1311,(zp true [19,61,62] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R Z2204 u110 110),(zp false [3,51,53] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,24,39] [] 0 0 (by decide)) u24 24),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u30 Z1471 30),(zp true [26,31,35] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u24 24),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3392,(zp false [51,57,63] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1606,(zp false [5,51] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨(R Z2675 u120 120),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1175,(zp true [14,35,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u102 Z1975 102),(zp false [3,9,39] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2991,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z352,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z352,Z352⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [22,28,41] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3210 u94 94) u110 110),(R (zp false [23,39,63] [] 0 0 (by decide)) u24 24),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,41,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u30 Z1522 30),(zp true [28,35,41] [] 0 0 (by decide)),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2522,(zp false [5,33,39] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 18 5 (by decide))⟩,⟨⟨Z983,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1625,(zp false [17,51] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [26,31] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1193,(zp true [19,22,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2021,(zp false [3,20,24] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u24 24),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z455,(zp true [11,19,35] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1401,(zp true [22,38,61] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,17,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R Z3263 u111 111),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 (R u22 Z1539 22) 30),(zp true [31,41,59] [] 0 0 (by decide)),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 27 4 (by decide))⟩,⟨⟨Z1016,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨(R Z1754 u38 38),(zp false [20,53] [40] 1 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2828,(R (zp false [17,20,23] [] 0 0 (by decide)) u24 24),Z2828,Z2828⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1083,(zp true [14,22,61] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1841,(zp false [51,53] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R u56 (R Z2864 u24 24) 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [31,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1284,(zp true [19,31,61] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z3104 u92 92),(zp false [20,33,39] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,25,62] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,(zp true [25,35,38] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,20,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3317,(zp false [33,51,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1590,(zp false [3,33] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨(R u56 Z2634 56),(zp false [6,39,53] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1159,(zp true [14,28,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1884,(zp false [3,5,53] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2968,(zp false [18,20,24] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z340,(zp true [61,62] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1317,(zp true [22,25,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.1.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u30 Z3171 30),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,31,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1506,(zp true [26,31,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z958,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1610,(zp false [6,20] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨(R Z2680 u120 120),(R (zp false [9,20,23] [] 0 0 (by decide)) u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [22,25] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z1179,(zp true [14,38,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨(R u102 Z1982 102),(R (zp false [3,17,23] [] 0 0 (by decide)) u24 24),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2995,(zp false [18,33,51] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R u8 Z360 8),(zp true [11,14,25] [] 0 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1358 u94 94),(zp true [22,31,35] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,(R (zp false [5,9,23] [] 0 0 (by decide)) u24 24),Z2242,Z2242⟩,⟨Z3234,(R (zp false [23,53,54] [] 0 0 (by decide)) u24 24),Z3234,Z3234⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u30 Z1526 30),(zp true [28,41,61] [] 0 0 (by decide)),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨bk49.1.2.2.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨Z988,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨(R u30 (R u16 Z1637 16) 30),(zp false [18,20] [40] 1 0 (by decide)),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [9,51,63] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [26,61] [32] 0 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1199,(zp true [19,25,35] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2035,(zp false [3,20,39] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u24 24),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z475,(zp true [11,19,61] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R Z1410 u92 92),(zp true [22,59,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u56 Z3269 56),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1574,(zp true [31,59,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2574,(zp false [6,18,20] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 30 3 (by decide))⟩,⟨⟨Z1022,(zp true [14,19,28] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u102 Z1769 102),(R (zp false [23,24] [40] 1 0 (by decide)) u24 24),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2832,(zp false [17,20,39] [] 0 0 (by decide)),Z2832,Z2832⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1093 u86 86),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1853,(zp false [54,63] [40] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1302,(zp true [19,35,61] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,30,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,26,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1435,(zp true [25,38,61] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R (zp false [5,23,24] [] 0 0 (by decide)) u24 24),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3322,(zp false [39,51,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z923,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1594,(zp false [3,57] [40] 1 0 (by decide)),Z1594,Z1594⟩,⟨Z2648,(zp false [6,51,54] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1163,(zp true [14,31,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1888,(zp false [3,6,20] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2973,(zp false [18,20,53] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z344,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z344,Z344⟩,⟨Z1323,(zp true [22,26,31] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u43 Z2225 43),(zp false [3,57,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3185,(R (zp false [23,30,63] [] 0 0 (by decide)) u24 24),Z3185,Z3185⟩⟩,⟨⟨Z589,(zp true [11,35,59] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R Z1513 u94 94),(zp true [26,59,61] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z967,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1614,(zp false [9,20] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [22,35] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1183,(zp true [14,59,61] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [3,17,53] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2999,(zp false [18,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [11,14,41] [] 0 0 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1362,(zp true [22,31,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3241,(R (zp false [23,57,63] [] 0 0 (by decide)) u24 24),Z3241,Z3241⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨(R u30 (R u22 Z1530 22) 30),(zp true [31,35,41] [] 0 0 (by decide)),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z993,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp false [18,54] [40] 1 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨Z2787,(zp false [9,57,63] [] 0 0 (by decide)),Z2787,Z2787⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [28,38] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(zp true [19,25,61] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2046 u111 111),(zp false [3,20,57] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3065,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨Z484,(zp true [11,22,31] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1415,(zp true [25,26,38] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3277,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1578,(zp true [35,59,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1031,(zp true [14,19,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1781,(R (zp false [23,51] [40] 1 0 (by decide)) u24 24),Z1781,Z1781⟩,⟨(R Z2836 u120 120),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u30 (R u22 Z1103 22) 30),(zp true [14,26,31] [] 0 0 (by decide)),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1869,(zp false [3,5,18] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z247,(zp true [35,62] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1307,(zp true [19,38,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2178,(zp false [3,39,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk109.2.2.1.2.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,28,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1439,(zp true [25,61,62] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u24 24),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3339,(zp false [51,53,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z930 u86 86),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1602,(R (zp false [5,23] [40] 1 0 (by decide)) u24 24),Z1602,Z1602⟩,⟨Z2664,(zp false [6,54,57] [] 0 0 (by decide)),Z2664,Z2664⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1167,(zp true [14,31,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [3,6,51] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2985,(R (zp false [18,23,51] [] 0 0 (by decide)) u24 24),Z2985,Z2985⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1341,(zp true [22,26,61] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u24 24),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3205 u110 110),(R (zp false [23,39,51] [] 0 0 (by decide)) u24 24),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,38,61] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),(zp true [28,31,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,30,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨Z971,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1618,(zp false [9,53] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [25,31] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1187,(zp true [19,22,26] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1996,(zp false [3,18,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,54,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,19,25] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1385,(zp true [22,35,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3258 u111 111),(zp false [24,53,57] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z761,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨(R u30 Z1535 30),(zp true [31,38,41] [] 0 0 (by decide)),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 5 (by decide))⟩,⟨⟨Z1003,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u56 Z2796 56),(zp false [17,18,39] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [28,62] [32] 0 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1254,(zp true [19,26,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R (zp false [3,23,39] [] 0 0 (by decide)) u24 24),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3075,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩,⟨⟨Z499,(zp true [11,22,59] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1419,(zp true [25,28,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.1.2.1,(zp false [5,18,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3294,(zp false [30,39,53] [] 0 0 (by decide)),Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1582,(zp true [38,61,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,23,53] [] 0 0 (by decide)) u24 24),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1038,(zp true [14,22,25] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2842 56),(R (zp false [17,23,51] [] 0 0 (by decide)) u24 24),(R u56 Z2842 56),(R u56 Z2842 56)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,62] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1044 22),(zp true [14,22,38] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1833,(zp false [30,51] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2852 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z194,(zp true [31,41] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1278,(zp true [19,31,35] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R u112 (R u102 Z2077 102) 112),(zp false [3,24,39] [] 0 0 (by decide)),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨(R Z3101 u92 92),(zp false [20,30,39] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,25,35] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1426,(zp true [25,31,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R u112 Z3306 112),(zp false [30,54,57] [] 0 0 (by decide)),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1587,(zp false [3,20] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z35,Z35⟩,⟨(R u30 (R u22 Z1115 22) 30),(zp true [14,28,31] [] 0 0 (by decide)),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1880,(zp false [3,5,33] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2959,(zp false [17,53,57] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z309 8),(zp true [41,61] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u30 Z1312 30),(zp true [22,25,28] [] 0 0 (by decide)),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2205,(zp false [3,51,54] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,24,53] [] 0 0 (by decide)) u24 24),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1477,(zp true [26,31,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u24 24),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3399,(zp false [53,54,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z936,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1607,(zp false [5,53] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨(R Z2676 u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,61] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1176,(zp true [14,38,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R u102 Z1976 102),(zp false [3,9,53] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2992,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [22,28,59] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3211,(R (zp false [23,51,53] [] 0 0 (by decide)) u24 24),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,59,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u30 Z1523 30),(zp true [28,35,59] [] 0 0 (by decide)),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨bk49.1.2.2.1.1,(zp false [5,33,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z984,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨(R u30 Z1626 30),(zp false [17,53] [40] 1 0 (by decide)),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [26,31] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1194,(zp true [19,25,26] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2026,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u24 24),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z459,(zp true [11,19,38] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1407 u92 92),(zp true [22,38,62] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [5,17,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3264,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1542 30),(zp true [31,41,61] [] 0 0 (by decide)),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨bk113.2.1.1.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 29 0 (by decide))⟩,⟨⟨Z1018,(zp true [14,19,22] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1755,(zp false [20,54] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨Z2829,(zp false [17,20,24] [] 0 0 (by decide)),Z2829,Z2829⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1089 u86 86),(zp true [14,25,28] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1847,(zp false [51,63] [40] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R u56 (R Z2865 u24 24) 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [31,61] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1286,(zp true [19,31,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3105,(zp false [20,33,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z511 u78 78),(zp true [11,26,31] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1432,(zp true [25,35,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u112 Z2478 112),(zp false [5,20,53] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3318,(zp false [33,53,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z883,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1591,(zp false [3,39] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R u56 Z2645 56),(zp false [6,39,54] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1160,(zp true [14,28,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1885,(zp false [3,5,54] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2970,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z341,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z341,Z341⟩,⟨(R u30 Z1318 30),(zp true [22,25,61] [] 0 0 (by decide)),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u30 Z3173 30),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u92 92),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,31,62] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1507,(zp true [26,31,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z959,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1611,(R (zp false [6,23] [40] 1 0 (by decide)) u24 24),Z1611,Z1611⟩,⟨Z2681,(zp false [9,20,24] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [22,31] [32] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1180,(zp true [14,41,59] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u102 Z1985 102),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2996,(zp false [18,39,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [22,31,38] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3235,(R (zp false [23,53,57] [] 0 0 (by decide)) u24 24),Z3235,Z3235⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R u22 Z1527 22) 30),(zp true [28,41,62] [] 0 0 (by decide)),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 21 1 (by decide))⟩,⟨⟨Z989,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1660,(R (zp false [18,23] [40] 1 0 (by decide)) u24 24),Z1660,Z1660⟩,⟨(R u102 Z2768 102),(zp false [9,53,57] [] 0 0 (by decide)),(R u102 Z2768 102),(R u102 Z2768 102)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [26,62] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1200,(zp true [19,25,38] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2041,(zp false [3,20,51] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z3047,(R (zp false [20,23,63] [] 0 0 (by decide)) u24 24),Z3047,Z3047⟩⟩,⟨⟨Z478,(zp true [11,19,62] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R Z1411 u92 92),(zp true [22,61,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3271,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1575,(zp true [31,61,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2575,(zp false [6,18,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1025,(zp true [14,19,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u102 Z1770 102),(R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u92 92),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2833,(zp false [17,20,51] [] 0 0 (by decide)),Z2833,Z2833⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1094,(zp true [14,25,59] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1858,(zp false [3,5,6] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1304,(zp true [19,35,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2155,(zp false [3,33,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,26,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1436,(zp true [25,38,62] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u92 92),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨Z3324,(zp false [39,51,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z924,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨Z1599,(zp false [5,9] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨Z2652,(zp false [6,51,57] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,25] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1164,(zp true [14,31,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1889,(R (zp false [3,6,23] [] 0 0 (by decide)) u24 24),Z1889,Z1889⟩,⟨Z2976,(zp false [18,20,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z345,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z345,Z345⟩,⟨(R u30 Z1324 30),(zp true [22,26,35] [] 0 0 (by decide)),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3186,(R (zp false [23,33,39] [] 0 0 (by decide)) u24 24),Z3186,Z3186⟩⟩,⟨⟨Z593,(zp true [11,35,61] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R Z1514 u94 94),(zp true [26,61,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z968,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1615,(R (zp false [9,23] [40] 1 0 (by decide)) u24 24),Z1615,Z1615⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u24 24),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [22,61] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1184,(zp true [14,59,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R (R u102 Z1993 102) u110 110),(zp false [3,18,20] [] 0 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(zp true [11,14,61] [] 0 0 (by decide)),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1365,(zp true [22,31,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3242,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u30 Z688 30),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1531 30),(zp true [31,35,59] [] 0 0 (by decide)),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨Z997,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp false [20,23] [40] 1 0 (by decide)) u24 24),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u56 Z2790 56),(zp false [17,18,20] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [28,41] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(zp true [19,25,62] [] 0 0 (by decide)),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2047 u111 111),(zp false [3,20,63] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3067,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z485,(zp true [11,22,35] [] 0 0 (by decide)),Z485,Z485⟩,⟨Z1416,(zp true [25,26,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u56 Z3279 56),(zp false [30,33,39] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1579,(zp true [35,59,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨Z1034,(zp true [14,19,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1784,(R (zp false [23,53] [40] 1 0 (by decide)) u24 24),Z1784,Z1784⟩,⟨(R Z2837 u120 120),(R (zp false [17,23,30] [] 0 0 (by decide)) u24 24),(R Z2837 u120 120),(R Z2837 u120 120)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u30 (R u22 Z1104 22) 30),(zp true [14,26,41] [] 0 0 (by decide)),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1870,(zp false [3,5,20] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),(zp true [38,41] [32] 0 1 (by decide)),(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u30 Z1308 30),(zp true [19,41,59] [] 0 0 (by decide)),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2179,(zp false [3,39,54] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,28,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1466,(zp true [26,28,31] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,23,51] [] 0 0 (by decide)) u24 24),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3351,(zp false [51,53,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u86 86),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1603,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1603,Z1603⟩,⟨Z2669,(zp false [6,54,63] [] 0 0 (by decide)),Z2669,Z2669⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1168,(zp true [14,35,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [3,6,53] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2987,(R (zp false [18,23,53] [] 0 0 (by decide)) u24 24),Z2987,Z2987⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1342,(zp true [22,26,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3207 u94 94) u110 110),(R (zp false [23,39,53] [] 0 0 (by decide)) u24 24),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,38,62] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,(zp true [28,31,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z979,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1620,(zp false [17,20] [40] 1 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.2.2.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [25,38] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1188,(zp true [19,22,28] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2006,(zp false [3,18,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [20,23,24] [] 0 0 (by decide)) u24 24),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,19,26] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1397,(zp true [22,35,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3260 u111 111),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z764,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨(R u30 (R u22 Z1536 22) 30),(zp true [31,38,59] [] 0 0 (by decide)),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,53,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z1004,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2797 56),(zp false [17,18,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [31,35] [16] 1 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1255,(zp true [19,28,31] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u8 Z2056 8),(R (zp false [3,23,51] [] 0 0 (by decide)) u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z3076,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨Z500,(zp true [11,22,61] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1420,(zp true [25,28,61] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.1.1.2,(zp false [5,18,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u112 Z3296 112),(zp false [30,39,54] [] 0 0 (by decide)),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1583,(zp true [41,59,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u24 24),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨(R Z1039 u92 92),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2843 56),(R (zp false [17,23,53] [] 0 0 (by decide)) u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
