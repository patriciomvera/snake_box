import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s38335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641238713) (lf 114354578489356) (lf 57349)) (node (lf 15503515783) (lf 918841536568459288) (lf 1062957271447273532) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 7822284265248361283614) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 1004399483456716814) (lf 794719) (lf 794719))) (node (node (lf 10268778629) (lf 141303419248833) (lf 828755800662409258) (lf 10268778629)) (node (lf 7315365937) (lf 1008913531129298998) (lf 7315365937) (lf 7315365937)) (node (lf 57729259970569) (lf 7822347321140702724136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1004403883784994864) (lf 7047274567) (lf 7047274567))) (node (node (lf 1243006692703223812) (lf 3195187) (lf 7674638258362913259556) (lf 1243006692703223812)) (node (lf 12013838485) (lf 1080973874818842696) (lf 12013838485) (lf 12013838485)) (node (lf 131405532717199) (lf 8855337977568157040698) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 639585917903945736) (lf 16175177963) (lf 16175177963))) (node (node (lf 10738679956) (lf 3309923) (lf 936842186350624810) (lf 10738679956)) (node (lf 16711622809) (lf 8264979098121896673304) (lf 16711622809) (lf 16711622809)) (node (lf 581655) (lf 9371954905720602493000) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 936826793187459084) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597579) (lf 2056435) (lf 140753058463756) (lf 1597579)) (node (lf 31338833158153) (lf 878301993499017246) (lf 140753461166140) (lf 31338833158153)) (node (lf 1153027619828400288) (lf 9371864810638310735902) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564909264) (lf 130856850292846) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11476885643) (lf 3178761) (lf 101165807665208) (lf 11476885643)) (node (lf 16040468623) (lf 927848738104918074) (lf 16040468623) (lf 16040468623)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 140752455073840) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3375425) (lf 8560145024297365651492) (lf 1237015)) (node (lf 34638441930775) (lf 1117005970372755534) (lf 34638441930775) (lf 34638441930775)) (node (lf 62128917192777) (lf 9150593969139103825978) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 1153011673687425032) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 8191210140077751713934) (lf 3457393) (lf 801737494722134064) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 9150485864056349065240) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 9371954909019137376334) (lf 2023575) (lf 2023575)) (node (lf 1675403390463279188) (lf 134151156957196) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13221666949) (lf 17181868268) (lf 1153018271159943182) (lf 13221666949)) (node (lf 128104984289445) (lf 878301994170105896) (lf 8781713142954398154832) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 7822239234749645635624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1062965521542905892) (lf 1892547) (lf 1892547))) (node (node (lf 1171591) (lf 3277077) (lf 1062953976402378814) (lf 1171591)) (node (lf 1450033) (lf 1144021520219095098) (lf 1450033) (lf 1450033)) (node (lf 13893197963) (lf 8855337975369133785142) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 127558314950716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6715326495144419672198) (lf 3457353) (lf 8560054953404329705510) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 6198817661073102192664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 9371864829330008408128) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 8560081958509419560968) (lf 1974385) (lf 1974385))) (node (node (lf 12953329817) (lf 3187075) (lf 1153025970023153712) (lf 12953329817)) (node (lf 69823350956087) (lf 9150593950447406153752) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 116007604027400) (lf 14564368537) (lf 14564368537)) (node (lf 8121147507) (lf 91263491948556) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 7305658333200028598407) (lf 17249067249) (lf 882786895388966932) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 837769597188259894) (lf 15772115115) (lf 15772115115)) (node (lf 4899528711) (lf 7822284270745919422504) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 950360687853895722) (lf 7852564549) (lf 7852564549))) (node (node (lf 14027202697) (lf 3309861) (lf 8707610890496253411364) (lf 14027202697)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 9371954895824997842998) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 1062972121565462608) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7969822186296669536392) (lf 3473751) (lf 8560226090190170095654) (lf 7969822186296669536392)) (node (lf 66524279021593) (lf 9371702677753190219800) (lf 66524279021593) (lf 66524279021593)) (node (lf 119311307415701) (lf 7822338331533634011208) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 7231979435594699227144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15369314469) (lf 136352529055779) (lf 936849882932019256) (lf 15369314469)) (node (lf 12819325111) (lf 7527091324072197799966) (lf 12819325111) (lf 12819325111)) (node (lf 614427) (lf 122607894986764) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 828759092217905164) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445854497302812360888) (lf 134148203708428) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 954870333587488792) (lf 1044949469739221052) (lf 31338833174565)) (node (lf 1441187618913452080) (lf 9371810767442782191646) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 1004407180038225934) (lf 1843423) (lf 1843423))) (node (node (lf 11342651529) (lf 3195139) (lf 1062942981286101034) (lf 11342651529)) (node (lf 7315169293) (lf 1116992774085738550) (lf 7315169293) (lf 7315169293)) (node (lf 99135164195684672269221896) (lf 8855392010868080934952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 950367285326413872) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268876947) (lf 3326259) (lf 1153018272636338212) (lf 10268876947)) (node (lf 16443187365) (lf 1144024269602144328) (lf 16443187365) (lf 16443187365)) (node (lf 8781650092566125265038) (lf 7822338323837052616762) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 87970057519112) (lf 16175177933) (lf 16175177933))) (node (node (lf 1310868) (lf 3228009) (lf 1098971775351881770) (lf 1310868)) (node (lf 1531963) (lf 7527136356769936703512) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 7822347340931912024140) (lf 1827033) (lf 1827033)) (node (lf 7986913395) (lf 765693303332175884) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 872488965) (lf 17114816747) (lf 140753461166092) (lf 872488965)) (node (lf 57728186064937) (lf 900809546275553310) (lf 1153029269497610302) (lf 57728186064937)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1004393987374891044) (lf 843877) (lf 843877))) (node (node (lf 1207006482449645572) (lf 3326217) (lf 1062950677867495480) (lf 1207006482449645572)) (node (lf 12819193999) (lf 1008908582051905594) (lf 12819193999) (lf 12819193999)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 122607895019576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080563219) (lf 3522881) (lf 8560172045895129923620) (lf 2080563219)) (node (lf 93694038668630720082395158) (lf 1117009268907638868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027448525) (lf 7527172407557188288576) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 7674593206973476683784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15100813471) (lf 3195253) (lf 855780690384879664) (lf 15100813471)) (node (lf 1126004372998078634) (lf 8265060162915189489688) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 9150666041026793046100) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 792723697592205324) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1006706695) (lf 14093884496544365527102) (lf 1098956382189092878) (lf 1006706695)) (node (lf 101716705222793) (lf 878304193193394216) (lf 1153055660595642472) (lf 101716705222793)) (node (lf 117111478853765) (lf 9371765736944066543656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 950352991003951142) (lf 1925283) (lf 1925283))) (node (node (lf 1695887) (lf 3408153) (lf 1044942876427747396) (lf 1695887)) (node (lf 62126769446953) (lf 900827140743299136) (lf 62126769446953) (lf 62126769446953)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 129757338239036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10330428896601853558792) (lf 3457357) (lf 1153018272770555942) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 8264852997332330070040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 9371873836529263165504) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 7674647250169005228040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 303139) (lf 3383707) (lf 8707800048277673082928) (lf 303139)) (node (lf 69823216705567) (lf 9372062965723380514840) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 140752454746120) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 792726996127137804) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 40134926082057) (lf 141304358969537) (lf 1098959680723976212) (lf 40134926082057)) (node (lf 3288686605) (lf 864791194952532022) (lf 3288686605) (lf 3288686605)) (node (lf 13893181639) (lf 9371810772940340330536) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1004407181917274154) (lf 16443580645) (lf 16443580645))) (node (node (lf 114361021612168) (lf 3260711) (lf 6789167521225479897124) (lf 114361021612168)) (node (lf 11289920813158002606098) (lf 1080971125838446656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 129756131049668) (lf 7379562422871689527354) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906726059) (lf 140753058463827) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080595987) (lf 3440987) (lf 792726996932493354) (lf 2080595987)) (node (lf 12416639145) (lf 7527091320773662916632) (lf 12416639145) (lf 12416639145)) (node (lf 972894631594852500) (lf 9371864833728054919240) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363561) (lf 8560172030501967134728) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10846928731713944436742) (lf 878294296514854936) (lf 1098979471933276216) (lf 10846928731713944436742)) (node (lf 17114325179) (lf 8855256897381701435422) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 122608297689100) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 936845484885409804) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1335429) (lf 9445854496202495295672) (lf 1062957271447273484) (lf 1335429)) (node (lf 26940786663433) (lf 1080971123154092056) (lf 140751447654460) (lf 26940786663433)) (node (lf 141300197744817) (lf 8265042151815214858270) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 122606553661476) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3260675) (lf 96767761154096) (lf 7379454317793297612932)) (node (lf 12819243179) (lf 878307492936286266) (lf 12819243179) (lf 12819243179)) (node (lf 110514274869385) (lf 9371954888128416448552) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1044951123838697520) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3211577) (lf 855774093315112996) (lf 10268876933)) (node (lf 134152768077988) (lf 1008918479804039244) (lf 134152768077988) (lf 134152768077988)) (node (lf 53331750412365) (lf 7822347331036307374138) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574827) (lf 6125057697579801018376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10551960982613777399822) (lf 3178861) (lf 1153029268155433002) (lf 10551960982613777399822)) (node (lf 33539064487963) (lf 8855301930079440338968) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728711) (lf 8855392030659290234956) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 90170691190796) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483134469) (lf 17249034485) (lf 6272631653468280750094) (lf 2483134469)) (node (lf 97318121824421) (lf 954870333990141982) (lf 1153052359242137662) (lf 97318121824421)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004399484933111844) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1215988393071165446) (lf 3162383) (lf 107762877497404) (lf 1215988393071165446)) (node (lf 16040583335) (lf 1080966176089964602) (lf 16040583335) (lf 16040583335)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 116011227922492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671562903) (lf 3227973) (lf 1153035864822644772) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 1117015863829921888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948559) (lf 8855337980866691924032) (lf 16174948559) (lf 16174948559)) (node (lf 16175194319) (lf 6494019600652427411464) (lf 16175194319) (lf 16175194319))) (node (node (lf 15100813471) (lf 3252619) (lf 1062946276330930224) (lf 15100813471)) (node (lf 9224227823600260169882) (lf 8265069170114444247064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 2040053) (lf 855774093314916364) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4764852231) (lf 141304358953199) (lf 1044923084413141012) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 918841537642201128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 7600896320263237877800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 122606687060006) (lf 1876069) (lf 1876069))) (node (node (lf 10805698697) (lf 3522841) (lf 140751448309840) (lf 10805698697)) (node (lf 16174686377) (lf 918841539252813888) (lf 16174686377) (lf 16174686377)) (node (lf 100344827939109294114947140) (lf 7822347328837284118582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 17181597756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10330573028832560971784) (lf 3457359) (lf 855775192826740774) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 7084306412609045069848) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 855758700152324104) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1351843) (lf 3506559) (lf 8781713125362212110384) (lf 1351843)) (node (lf 12953575611) (lf 7379454321087469649950) (lf 12953575611) (lf 12953575611)) (node (lf 761939) (lf 122606552645644) (lf 761939) (lf 761939)) (node (lf 16712130803) (lf 855777391849848844) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 79791760605869319544422404) (lf 17249018081) (lf 828752502127525924) (lf 79791760605869319544422404)) (node (lf 7315218469) (lf 900819991971561526) (lf 7315218469) (lf 7315218469)) (node (lf 13893165191) (lf 8265042157312772997160) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1062965521945559082) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422724115) (lf 3244331) (lf 8560054952304818077732) (lf 3422724115)) (node (lf 16308953267) (lf 918844288233209928) (lf 16308953267) (lf 16308953267)) (node (lf 43435743043599) (lf 8265006138411358617658) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 765686706262343688) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269907) (lf 3408225) (lf 9002803834970951778346) (lf 1269907)) (node (lf 136902151184567) (lf 8855256894083166552088) (lf 136902151184567) (lf 136902151184567)) (node (lf 729159) (lf 9150512912042392404040) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 8781587002582412951560) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10847144912192639614982) (lf 837759151089598488) (lf 8560226100085774745656) (lf 10847144912192639614982)) (node (lf 140200551833759) (lf 7379535385880762466334) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 129756532932620) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 140749299908620) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1335431) (lf 8523833403) (lf 1071971067906097164) (lf 1335431)) (node (lf 57727112241161) (lf 1143997876692082712) (lf 1071986461069115452) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 7600977379558972555294) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 122608298491966) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 3326211) (lf 1044931881311469616) (lf 2885804043)) (node (lf 11879637135) (lf 900827140340645946) (lf 11879637135) (lf 11879637135)) (node (lf 119310502109321) (lf 7379535399074901999670) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 1071979318672736304) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220741) (lf 3506491) (lf 1062939679261163556) (lf 1220741)) (node (lf 1499191) (lf 954876383787122766) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 8265096210403906191418) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 7231862342004387381256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8191075032088930599054) (lf 3342703) (lf 8707908131370195288106) (lf 8191075032088930599054)) (node (lf 32439015923739) (lf 7600959361861928157208) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 66528306045013) (lf 10737909772) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 10000343173) (lf 140754267570412) (lf 747675607495917582) (lf 10000343173)) (node (lf 101716705222823) (lf 1080971123556745246) (lf 1153052359644790852) (lf 101716705222823)) (node (lf 55531042086981) (lf 7084369471799921393704) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 1004407181514620964) (lf 1876163) (lf 1876163))) (node (node (lf 10671480971) (lf 3326223) (lf 17181179964) (lf 10671480971)) (node (lf 1071953479747289230) (lf 1116999922454822970) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5302214667) (lf 7527172402059630149686) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 116012436029500) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282159251) (lf 3162439) (lf 1153051257985663012) (lf 12282159251)) (node (lf 101717107859607) (lf 1144037463741677664) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353741) (lf 7822338327135587500096) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 8560054936911655288840) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100813465) (lf 3449251) (lf 7231979457584931782704) (lf 15100813465)) (node (lf 35738356244535) (lf 8855392002071987912728) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 1004392885984198664) (lf 8120901657) (lf 8120901657)) (node (lf 2007269) (lf 1062939679260966924) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10134610055) (lf 9445881521099197104318) (lf 792714902304587796) (lf 10134610055)) (node (lf 1400875) (lf 1008913530189774888) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9371783751342576058408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 140752454991910) (lf 7047258149) (lf 7047258149))) (node (node (lf 14027071631) (lf 3473695) (lf 6494001601647080685604) (lf 14027071631)) (node (lf 12953460905) (lf 954870336271843392) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939107644646129676) (lf 9150539923744552026166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052578913616040) (lf 1044957721847988286) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 119307817394313) (lf 3391829) (lf 1062940778772791334) (lf 119307817394313)) (node (lf 66524279136281) (lf 7822176175558769311768) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 9150666030031676768320) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 1062924286098374664) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1351717) (lf 107213658325027) (lf 8707691962986127622194) (lf 1351717)) (node (lf 140200686117047) (lf 9371702681051725103134) (lf 140200686117047) (lf 140200686117047)) (node (lf 680011) (lf 116010288283660) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 1062942977795899404) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11342520455) (lf 17248821441) (lf 1062939682751217700) (lf 11342520455)) (node (lf 4094042149) (lf 918841538581725238) (lf 4094042149) (lf 4094042149)) (node (lf 57729796874311) (lf 7822338313941447966760) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 140752455024682) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 6789194542823244169252) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 954873085252239432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 7527172404258653405242) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722712141) (lf 936823494652559368) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12550660251) (lf 3514795) (lf 8707691958588081111082) (lf 12550660251)) (node (lf 12953526441) (lf 7379535382582227583000) (lf 12953526441) (lf 12953526441)) (node (lf 974931) (lf 9150539933640156676168) (lf 974931) (lf 974931)) (node (lf 141303419314385) (lf 1153049057083326472) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100616656707719) (lf 878307490654584856) (lf 1098982770468175932) (lf 100616656707719)) (node (lf 35738356260921) (lf 9371783745845017919518) (lf 35738356260921) (lf 35738356260921)) (node (lf 1126021966727823514) (lf 17181696012) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 13872496543862660726840) (lf 1062950674377408524) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 155653) (lf 141303956185305) (lf 127550328635404) (lf 155653)) (node (lf 8486322021408760414342) (lf 927831143637172248) (lf 1071964470836232252) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 8265006123018195828766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1004403881503293454) (lf 778319) (lf 778319))) (node (node (lf 11342520453) (lf 9482770504547611443392) (lf 93469226270762) (lf 11342520453)) (node (lf 7315267597) (lf 1080963973643681827) (lf 7315267597) (lf 7315267597)) (node (lf 57729796874249) (lf 8265069178910537269288) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 116010288382000) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182981044251920580612) (lf 3227955) (lf 8560081973902582349860) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 1117002669690388552) (lf 16443138213) (lf 16443138213)) (node (lf 8781650092566125297862) (lf 9150485882748046737466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 7674485120582419595272) (lf 15906726093) (lf 15906726093))) (node (node (lf 10738679956) (lf 3342691) (lf 1044928579018129450) (lf 10738679956)) (node (lf 136902151184553) (lf 8855274908481676066840) (lf 136902151184553) (lf 136902151184553)) (node (lf 974871) (lf 9150666034429723279432) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 1062927584632881164) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597587) (lf 2056427) (lf 1071986461069115404) (lf 1597587)) (node (lf 57728185999397) (lf 878304192522305566) (lf 140753863868476) (lf 57728185999397)) (node (lf 1597507) (lf 7822347315643144585246) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 17181179987) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624500363) (lf 3211529) (lf 855785095008075832) (lf 13624500363)) (node (lf 12819194023) (lf 954865386523361338) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769540) (lf 8855274924974350483510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 122607492366386) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080579607) (lf 3440961) (lf 8707718976887310499876) (lf 2080579607)) (node (lf 65425170178103) (lf 1144027568137027662) (lf 65425170178103) (lf 65425170178103)) (node (lf 12396716465226540220488) (lf 9371954898024021098554) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13503584177088541540430) (lf 6272640657369000624136) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10805829785) (lf 3482023) (lf 828759092486406192) (lf 10805829785)) (node (lf 105015911211163) (lf 9371846792941266337816) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 9372026966613175435342) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1675405039932047444) (lf 17181179916) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 882783596854083598) (lf 13221798021)) (node (lf 101716168319113) (lf 837761893560287267) (lf 1153051260938453072) (lf 101716168319113)) (node (lf 117111747322053) (lf 8264961092519480180776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1062972118612672548) (lf 1892515) (lf 1892515))) (node (node (lf 13892706439) (lf 3293461) (lf 1071961175657136190) (lf 13892706439)) (node (lf 4362477609) (lf 900825483422728227) (lf 4362477609) (lf 4362477609)) (node (lf 15772246155) (lf 9150485880549023481910) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899561) (lf 129749620514876) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253401) (lf 3375437) (lf 792724797909237798) (lf 1253401)) (node (lf 9076653869361651925158) (lf 6715326495137909162008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 7822347334334842257472) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 8707655911099364409352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100813465) (lf 3219847) (lf 7674728336952530599984) (lf 15100813465)) (node (lf 69823350956063) (lf 9371954879332323426328) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 122604673794056) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 936839987327189004) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1122313) (lf 17249067233) (lf 936830091722719252) (lf 1122313)) (node (lf 1053944578863022218) (lf 837769590745808950) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912860231) (lf 8265006128515753967656) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 1004403883382341674) (lf 7852564517) (lf 7852564517))) (node (node (lf 14027202721) (lf 3162407) (lf 1153012775078117412) (lf 14027202721)) (node (lf 63225878470707) (lf 1080969471201902627) (lf 63225878470707) (lf 63225878470707)) (node (lf 1062963875027697860) (lf 9150666024534118629430) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040960235) (lf 1071979320820219984) (lf 16040960235) (lf 16040960235))) (node (node (lf 7969822190145161576584) (lf 3490135) (lf 8707800042780114944038) (lf 7969822190145161576584)) (node (lf 11511308769138242404392) (lf 6863008534118911098904) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704738771093) (lf 8265060189303468556360) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 7674701293364533772296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15369281669) (lf 139651063988259) (lf 1044936275599523896) (lf 15369281669)) (node (lf 105015911309471) (lf 7600878300367170224158) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 14160461836) (lf 1007643) (lf 1007643)) (node (lf 9372063017957968363702) (lf 96761050169356) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1106053) (lf 9445854497302812229816) (lf 17180360716) (lf 1106053)) (node (lf 22542605918217) (lf 1008895936929988632) (lf 1062963868517138492) (lf 22542605918217)) (node (lf 106115691389089) (lf 7527172388865490616350) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827023) (lf 140752454795278) (lf 1827023) (lf 1827023))) (node (node (lf 13490135177) (lf 3219847) (lf 1098971778305130538) (lf 13490135177)) (node (lf 7315365901) (lf 1116999922186387510) (lf 7315365901) (lf 7315365901)) (node (lf 99135754527523827993837576) (lf 9150539916047970631720) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 1004410480854859824) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220755) (lf 3359031) (lf 801730897652367396) (lf 1220755)) (node (lf 16443187349) (lf 927853686511222860) (lf 16443187349) (lf 16443187349)) (node (lf 8781650092016033906830) (lf 8265060181606887161914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 855771899257929736) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 3309929) (lf 140748897353770) (lf 1302559)) (node (lf 34638710399027) (lf 7600923333064909127704) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 8265069198701746569292) (lf 1777863) (lf 1777863)) (node (lf 8255348851) (lf 792714901499052044) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1409359877) (lf 17114816699) (lf 140753863868428) (lf 1409359877)) (node (lf 57727649128457) (lf 900827138461597726) (lf 8560226103384309628990) (lf 57727649128457)) (node (lf 1614019) (lf 8855392005370522796062) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 950352990869733412) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3178765) (lf 1071957877122252856) (lf 1171471)) (node (lf 16040583339) (lf 1008908577555374138) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443769480) (lf 7527136373262611120182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 1004407182856798264) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080563207) (lf 3547567) (lf 8560226089090658467876) (lf 2080563207)) (node (lf 93696104730989123407855654) (lf 1144030866671910996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595529) (lf 7600959383852160712768) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805829785) (lf 3277173) (lf 882802288551755824) (lf 10805829785)) (node (lf 1126004372998078618) (lf 8855355973274968883224) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 9372026969911710318676) (lf 8120901717) (lf 8120901717)) (node (lf 2007283) (lf 801730896981164044) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2617319431) (lf 14093884494345342271550) (lf 140747018305550) (lf 2617319431)) (node (lf 128105521225897) (lf 864783498371137576) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907571875973) (lf 7084387486198430908456) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 950356289538883622) (lf 1990851) (lf 1990851))) (node (node (lf 10671480971) (lf 3424537) (lf 1071964474192019524) (lf 10671480971)) (node (lf 1369155863667154984) (lf 918839882200645667) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 44535388872717) (lf 8855355989767643299894) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 130856044576828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10330573011789929414664) (lf 3359055) (lf 828753594928267302) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 8855148807692109463576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 8265096213702441074752) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 828737102253850632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 319523) (lf 3408255) (lf 1153035865627951152) (lf 319523)) (node (lf 69823216672799) (lf 6715371534432717832222) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564270233) (lf 122605076070412) (lf 14564270233) (lf 14564270233)) (node (lf 7986896951) (lf 801734195516096524) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9740061028098481635332) (lf 141304358904033) (lf 140747420958740) (lf 9740061028098481635332)) (node (lf 7315267627) (lf 864791188510081078) (lf 7315267627) (lf 7315267627)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 950367284923760682) (lf 15638241477) (lf 15638241477))) (node (node (lf 114361021759630) (lf 3309863) (lf 765702100633337892) (lf 114361021759630)) (node (lf 11289920815357025861650) (lf 1116999922857476160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 129756332400836) (lf 7527136375461634375738) (lf 129756332400836) (lf 129756332400836)) (node (lf 16846282987) (lf 140753462091886) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080595979) (lf 3490139) (lf 7231916403891613597738) (lf 2080595979)) (node (lf 12416639129) (lf 7600878297068635340824) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109332) (lf 7822347338732888768584) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419363537) (lf 8707745983091911983112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10847144912192706764834) (lf 819744752580083736) (lf 140749836877880) (lf 10847144912192706764834)) (node (lf 140200551866527) (lf 9150404802561591132190) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 116011630624780) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 1044931877552914444) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 140750642249740) (lf 1597573)) (node (lf 57727649128487) (lf 1116999920173121560) (lf 1062977062656868412) (lf 57727649128487)) (node (lf 141300197695649) (lf 8855337962174994251806) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 122606956314666) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3285391) (lf 855780696961564720) (lf 1138699)) (node (lf 11879669903) (lf 900822184887795747) (lf 11879669903) (lf 11879669903)) (node (lf 128107132035271) (lf 9150666016837537234984) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1044957720908464176) (lf 15503777959) (lf 15503777959))) (node (node (lf 1253525) (lf 3277113) (lf 882795691481989156) (lf 1253525)) (node (lf 134152768077972) (lf 1080976073842098252) (lf 134152768077972) (lf 134152768077972)) (node (lf 62127843434573) (lf 8265069188806141919290) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 6493992579054663139336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10551960982613777367054) (lf 3195245) (lf 8560226092389193351210) (lf 10551960982613777367054)) (node (lf 67624059232307) (lf 9150449835259330035736) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023635) (lf 9150539935839179931724) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 93469226123276) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 17249034477) (lf 738668408241160206) (lf 4630618117)) (node (lf 101716168335525) (lf 1008895937332641822) (lf 8560226106682844512324) (lf 101716168335525)) (node (lf 46734412161093) (lf 9150666011339979096094) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1004403882979688484) (lf 1892581) (lf 1892581))) (node (node (lf 1216014781350232070) (lf 3211535) (lf 127554087092284) (lf 1216014781350232070)) (node (lf 16040386703) (lf 1080966172667043898) (lf 16040386703) (lf 16040386703)) (node (lf 7181279307) (lf 8855301946572114755638) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 122608297689148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893319) (lf 3260741) (lf 8707908128071660404772) (lf 10268893319)) (node (lf 105015777091763) (lf 1117015865977405536) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 9150485886046581620800) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485263) (lf 765686707470549000) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 123708011454623) (lf 3375481) (lf 1071953475719888944) (lf 123708011454623)) (node (lf 4362575931) (lf 8855364980474223640600) (lf 4362575931) (lf 4362575931)) (node (lf 6510288921) (lf 9372063014101892137072) (lf 6510288921) (lf 6510288921)) (node (lf 16712114405) (lf 882795691481792524) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4765048839) (lf 141304358887615) (lf 8560027921910960783380) (lf 4765048839)) (node (lf 8560081976655523119240) (lf 927848736896958504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 7822257249148155150376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1004407181648838694) (lf 7315726437) (lf 7315726437))) (node (node (lf 11879440521) (lf 3359007) (lf 140753058922600) (lf 11879440521)) (node (lf 1581233) (lf 927847087293972544) (lf 1581233) (lf 1581233)) (node (lf 100344237589254090412032012) (lf 8265069186607118663734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 17181696060) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520954929289) (lf 3490127) (lf 882796790993616934) (lf 88520954929289)) (node (lf 66524816023607) (lf 7379454317788934766616) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990867) (lf 8855446067257749012544) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 882780298319200264) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1368227) (lf 3539327) (lf 9003074054247129382960) (lf 1368227)) (node (lf 140200686117051) (lf 8264898036627138740254) (lf 140200686117051) (lf 140200686117051)) (node (lf 761931) (lf 116009617113100) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 882798990016725004) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9740205152083657170950) (lf 17249018049) (lf 90170691387428) (lf 9740205152083657170950)) (node (lf 4093992973) (lf 900819985864613942) (lf 4093992973) (lf 4093992973)) (node (lf 15503777927) (lf 8855337967672552390696) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 1062972119015325738) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 8707628904894762926116) (lf 82814444134824463330082835)) (node (lf 12550824083) (lf 927851485340483656) (lf 12550824083) (lf 12550824083)) (node (lf 61028197556239) (lf 8855301948771138011194) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 792708304429219848) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 3440993) (lf 1153018273038991402) (lf 1269899)) (node (lf 101717107875993) (lf 9150404799263056248856) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 9371873840927309676616) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 9002947931467330224136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282306727) (lf 837753098071392280) (lf 882809985133166652) (lf 12282306727)) (node (lf 17114325151) (lf 8264979101420431556638) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 129757338238988) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 97860561813516) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1597575) (lf 8255332411) (lf 1098992666072973324) (lf 1597575)) (node (lf 31339370061861) (lf 1144021517937393688) (lf 1099008059235991612) (lf 31339370061861)) (node (lf 1153027620231119008) (lf 7822338308443889827870) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457315920) (lf 107762877620292) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403045515) (lf 3350935) (lf 1062946279820984368) (lf 10403045515)) (node (lf 16040468647) (lf 918836589504331834) (lf 16040468647) (lf 16040468647)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 1098994319367241776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295408773) (lf 3178813) (lf 1071946878650122276) (lf 14295408773)) (node (lf 34638441930803) (lf 1008919577168183374) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 8855392020763685584954) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 7674584199774221926408) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 1153049059365027882) (lf 8191210140627843104918)) (node (lf 94905178124558541550665754) (lf 7822320290746845429784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 9150666036628746534988) (lf 1826967) (lf 1826967)) (node (lf 13724918087124272316500) (lf 107762877497356) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 11074084997) (lf 17181917428) (lf 765690006005432334) (lf 11074084997)) (node (lf 128104984289447) (lf 1116999920575774750) (lf 8707908152260916215888) (lf 128104984289447)) (node (lf 46734412128261) (lf 7379517376979811090472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 950373881590972452) (lf 1876131) (lf 1876131))) (node (node (lf 1171595) (lf 3358995) (lf 882809991307231294) (lf 1171595)) (node (lf 1071961176731369614) (lf 1144016568389681187) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893214411) (lf 7600959378354602573878) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 122609505796156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546503) (lf 3375433) (lf 765703200144965670) (lf 10671546503)) (node (lf 105015642841239) (lf 1117024662070427760) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101206733) (lf 8265060184905422045248) (lf 15101206733) (lf 15101206733)) (node (lf 16040911055) (lf 792708305234821128) (lf 16040911055) (lf 16040911055))) (node (node (lf 1581217) (lf 3473785) (lf 7674701315354766327856) (lf 1581217)) (node (lf 35738356244511) (lf 9150539907251877609496) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 1004393985495842824) (lf 15101272277) (lf 15101272277)) (node (lf 2007253) (lf 1071946878649925644) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11208351879) (lf 9445881518900173848766) (lf 7010555462912068419604) (lf 11208351879)) (node (lf 7181131819) (lf 1080971124227833896) (lf 7181131819) (lf 7181131819)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 950356289807319082) (lf 7852630117) (lf 7852630117))) (node (node (lf 14027202703) (lf 3490079) (lf 747687702123823140) (lf 14027202703)) (node (lf 132504104607913) (lf 1008911876090232867) (lf 132504104607913) (lf 132504104607913)) (node (lf 100344827939109294114897932) (lf 9371900852629469298742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 1062972120357503038) (lf 1925227) (lf 1925227))) (node (node (lf 6789122479188201341064) (lf 3473749) (lf 1071947978161750054) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 8264898033328603856920) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632900) (lf 9372026958916594040896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 1071931485487333384) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6778331173) (lf 107214597963811) (lf 1062947375842558002) (lf 6778331173)) (node (lf 12953575583) (lf 6863008537417445982238) (lf 12953575583) (lf 12953575583)) (node (lf 1007699) (lf 122607358050316) (lf 1007699) (lf 1007699)) (node (lf 16577880247) (lf 1071950177184858124) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13490004103) (lf 141303956250849) (lf 140748495519780) (lf 13490004103)) (node (lf 3288637453) (lf 927841584031383587) (lf 3288637453) (lf 3288637453)) (node (lf 57729259986953) (lf 8265060171711282511912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 950357389721616432) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3244337) (lf 792723698397610020) (lf 1220629)) (node (lf 12416606373) (lf 1008916278633300040) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644900102929465358) (lf 7600959380553625829434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 1062924286097981448) (lf 7584194661) (lf 7584194661))) (node (node (lf 12550627475) (lf 3539297) (lf 8781478934883053535274) (lf 12550627475)) (node (lf 16711688377) (lf 7527109335172172431384) (lf 16711688377) (lf 16711688377)) (node (lf 778311) (lf 9371900862525073948744) (lf 778311) (lf 778311)) (node (lf 141303419314353) (lf 738668406630367244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 127005875314855) (lf 900809545872900120) (lf 140750239547452) (lf 127005875314855)) (node (lf 35738356260913) (lf 7379562407478526738462) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1004392886386851854) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 140749836845068) (lf 13872496542763149099064) (lf 13872496542763149099064)))))) (node (node (node (node (node (lf 90119) (lf 141303956185273) (lf 129749620326412) (lf 90119)) (node (lf 1384489) (lf 927848735823216664) (lf 1098986069003108412) (lf 1384489)) (node (lf 1441187619047702576) (lf 8855301933377975222302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 116008006680590) (lf 1040479) (lf 1040479))) (node (node (lf 13490004101) (lf 3162371) (lf 882798996190953514) (lf 13490004101)) (node (lf 4093943821) (lf 1080963977066709046) (lf 4093943821) (lf 4093943821)) (node (lf 57730333745161) (lf 8855364989270316662824) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 122607358148656) (lf 7449927751) (lf 7449927751))) (node (node (lf 1243039678052057092) (lf 3277107) (lf 8707655926492527198244) (lf 1243039678052057092)) (node (lf 16443138197) (lf 1117002671837872200) (lf 16443138197) (lf 16443138197)) (node (lf 8191291231262545068174) (lf 9371846811632964010042) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 666607515668217864) (lf 16175177957) (lf 16175177957))) (node (node (lf 1310874) (lf 3178857) (lf 1062942977796046890) (lf 1310874)) (node (lf 136901614182553) (lf 9371783742546483036184) (lf 136901614182553) (lf 136901614182553)) (node (lf 103367511432038938879508502) (lf 9372026963314640552008) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 140747017928716) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 7158066364012550996100) (lf 2056379) (lf 1099008059235991564) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 864780749256523806) (lf 7674728344649111994430) (lf 57727112224777)) (node (lf 565315) (lf 8265069173412979130398) (lf 565315) (lf 565315)) (node (lf 1153045214564909216) (lf 17181597856) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 909820593553129611) (lf 3227913) (lf 882806692772347960) (lf 909820593553129611)) (node (lf 11476983951) (lf 954870335869190202) (lf 11476983951) (lf 11476983951)) (node (lf 7969930299079227113608) (lf 9150422830154240180278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1044932977064828978) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677910023) (lf 3473729) (lf 1153025969217847332) (lf 1677910023)) (node (lf 65424767508519) (lf 1008922877850550356) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858317001) (lf 9150666026733141884986) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 6494001586253917896712) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1319071) (lf 3506545) (lf 7674674293757002055728) (lf 1319071)) (node (lf 102816351084699) (lf 7600977376260437671960) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 747687700647411724) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 882795696851320965) (lf 14093884496544902529118) (lf 1044913185855340558) (lf 882795696851320965)) (node (lf 128105521160357) (lf 837761900606865448) (lf 1153052360450097232) (lf 128105521160357)) (node (lf 125907840344261) (lf 8855256902879259574312) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 140751649669156) (lf 1990891) (lf 1990891))) (node (node (lf 1302671) (lf 3326229) (lf 140750240350270) (lf 1302671)) (node (lf 7583703081) (lf 900825489529700416) (lf 7583703081) (lf 7583703081)) (node (lf 8634004080183119200394) (lf 9371846809433940754486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 129756532932668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13745439023113) (lf 3391821) (lf 8560081975002093977638) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7084261376612771282968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175079633) (lf 8265069192104676802624) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1153018270757289992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 123708011454617) (lf 3416479) (lf 8707746005082144538672) (lf 123708011454617)) (node (lf 34638576148511) (lf 9150666008041444212760) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711950553) (lf 1004407179635572744) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 1062940778772611084) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 40133852209159) (lf 17249067201) (lf 1062930883168141332) (lf 40133852209159)) (node (lf 3288686629) (lf 878304194132918326) (lf 3288686629) (lf 3288686629)) (node (lf 5302181895) (lf 8855301938875533361192) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 116009885728810) (lf 6778560549) (lf 6778560549))) (node (node (lf 96767761825928) (lf 3211559) (lf 6494019616045590200356) (lf 96767761825928)) (node (lf 11289668611578869858322) (lf 1080969474624847936) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114362968260804) (lf 9372026953419035902006) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846266603) (lf 140751650029648) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969822190145161560200) (lf 3359067) (lf 1153035864956862502) (lf 7969822190145161560200)) (node (lf 11511308765289750265880) (lf 7084369463003828371480) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134704470204565) (lf 8855355999663247949896) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 8560145008904202862600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1026913085091496068) (lf 878288798956634136) (lf 1062950674377441336) (lf 1026913085091496068)) (node (lf 140200551866551) (lf 7822239229252087496734) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 14965768204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 855780690384781324) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138821) (lf 9187586568371679461560) (lf 1062953972912341004) (lf 1138821)) (node (lf 57727112241189) (lf 1008913529116033048) (lf 1071971067906097212) (lf 57727112241189)) (node (lf 141300197744825) (lf 7600959365160463040542) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 950352989795991572) (lf 2089183) (lf 2089183))) (node (node (lf 13490266249) (lf 3227907) (lf 140748898172970) (lf 13490266249)) (node (lf 11068532865974057336844) (lf 1144021519950659638) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 99135754527527676485877768) (lf 9371900844932887904296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 950373882396278832) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295408787) (lf 3424567) (lf 828752495416639524) (lf 14295408787)) (node (lf 16443023509) (lf 954875282128011340) (lf 16443023509) (lf 16443023509)) (node (lf 1712209) (lf 8855355991966666555450) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 1044923083607834632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10551960965571011592206) (lf 3342697) (lf 7674728333653995716650) (lf 10551960965571011592206)) (node (lf 34638710399019) (lf 7822284261949826400280) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 8855365009061525962828) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 81367887151116) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483101701) (lf 16846315707) (lf 666610814203101198) (lf 2483101701)) (node (lf 57728185999369) (lf 918841536971112478) (lf 8781587032269226901566) (lf 57728185999369)) (node (lf 1630403) (lf 8855446048566051340318) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1004396186398179364) (lf 942183) (lf 942183))) (node (node (lf 43432789794827) (lf 3195149) (lf 140749837697080) (lf 43432789794827)) (node (lf 16040419471) (lf 1008913531397734458) (lf 16040419471) (lf 16040419471)) (node (lf 8560262142083443753096) (lf 7600923349557583544374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 1071979319209607224) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3691241495) (lf 3178821) (lf 8707800041680603316260) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 1080987066810892384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027448521) (lf 7822320312737077985344) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 8707610875103090622472) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 123705863954585) (lf 3309941) (lf 936845484885508144) (lf 123705863954585)) (node (lf 1126004372998013082) (lf 9371864807339775852568) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 9150666047623862812768) (lf 5973385241) (lf 5973385241)) (node (lf 16712114405) (lf 828752495148040204) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4764803079) (lf 115457101795695841518534718) (lf 765699907515662356) (lf 4764803079)) (node (lf 128105521160329) (lf 878307491728326696) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377247941) (lf 7379535391378320605224) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1004399485067329574) (lf 1990819) (lf 1990819))) (node (node (lf 10671480967) (lf 3473689) (lf 140750643003460) (lf 10671480967)) (node (lf 12953460905) (lf 918839888039215168) (lf 12953460905) (lf 12953460905)) (node (lf 59928820162573) (lf 9150503894947532996662) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835670185) (lf 130856849883196) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10330573028832560988180) (lf 3408207) (lf 7010591501604692099110) (lf 10330573028832560988180)) (node (lf 1515577) (lf 6715371531134182948888) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 8855392024062220468288) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 7010591485112017682440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 352291) (lf 3441023) (lf 8707908134668730171440) (lf 352291)) (node (lf 11732696719620923932726) (lf 6862945487022662680606) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16711884953) (lf 14966587404) (lf 16711884953) (lf 16711884953)) (node (lf 8523800679) (lf 828755793682972684) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9740205143286557491204) (lf 141304358772929) (lf 765702107344224292) (lf 9740205143286557491204)) (node (lf 4093992997) (lf 878307492667850806) (lf 4093992997) (lf 4093992997)) (node (lf 13490512007) (lf 7600959370658021179432) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1004417077522071594) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845490254889096) (lf 3326247) (lf 7010528450110397169700) (lf 936845490254889096)) (node (lf 12550856883) (lf 1144019869408149568) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 7600923351756606799930) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 140753864745076) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959676955) (lf 3318163) (lf 8560081977201117233194) (lf 3959676955)) (node (lf 16711622839) (lf 7822239225953552613400) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 8265069196502723313736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 8560226073697495678984) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10847144904496058220550) (lf 878301993096364056) (lf 7674701319752812838968) (lf 10847144904496058220550)) (node (lf 12819292319) (lf 9371765731446508404766) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 116012436029452) (lf 1728715) (lf 1728715)) (node (lf 66528306077785) (lf 1062946276330831884) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1138823) (lf 8523833459) (lf 1044949469739221004) (lf 1138823)) (node (lf 31338833174537) (lf 1143997876691820568) (lf 1071984262045827132) (lf 31338833174537)) (node (lf 141300197630113) (lf 9150485867354883948574) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 122607895838776) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3293443) (lf 882802294725836848) (lf 1006739467)) (node (lf 16040468651) (lf 900822190994817082) (lf 16040468651) (lf 16040468651)) (node (lf 128107132035269) (lf 9372026945722454507560) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1062965522348212272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295441557) (lf 3359035) (lf 936838887815741476) (lf 14295441557)) (node (lf 134152365310100) (lf 1117004870861127756) (lf 134152365310100) (lf 134152365310100)) (node (lf 53331750412361) (lf 8855364999165921312826) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574823) (lf 738665109706276872) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86441664369572064459407374) (lf 3162479) (lf 8707800044979138199594) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 9371810764144247308312) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 9371900864724097204300) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 96767761055756) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 16846332141) (lf 7674584203072756809742) (lf 4630683653)) (node (lf 92919941079177) (lf 1008913529518686238) (lf 1153035866970128452) (lf 92919941079177)) (node (lf 55530505183301) (lf 9372026940224896368670) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925349) (lf 116009483075620) (lf 1925349) (lf 1925349))) (node (node (lf 1216014782356905994) (lf 3244303) (lf 129753110380604) (lf 1216014782356905994)) (node (lf 855780697633505422) (lf 1080971125435793466) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5167996939) (lf 9150449851752004452406) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 116011630624828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175639) (lf 3293509) (lf 1153049058962374692) (lf 12282175639)) (node (lf 101717107957927) (lf 1144037459110920227) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 9371846814931498893376) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 7231889363602151653384) (lf 17114718443) (lf 17114718443))) (node (node (lf 1319065) (lf 3408249) (lf 1098975073886765104) (lf 1319065)) (node (lf 173727132655674) (lf 9371873814539030609944) (lf 173727132655674) (lf 173727132655674)) (node (lf 8120901705) (lf 116007603634184) (lf 8120901705) (lf 8120901705)) (node (lf 16712114389) (lf 936838887815544844) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9597689991) (lf 9445881521099734106334) (lf 6494019607249497178132) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 954870334661230632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 8264979106917989695528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1044951123167608870) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026924169) (lf 3408159) (lf 1071986464424575084) (lf 14026924169)) (node (lf 16174817457) (lf 927848738507571264) (lf 16174817457) (lf 16174817457)) (node (lf 100344827885064449117683724) (lf 8265096208204882935862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 1004417078864248894) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715094446217) (lf 3244369) (lf 936839987327369254) (lf 101715094446217)) (node (lf 31339772715033) (lf 7527028270378879615000) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 9150593972437638709312) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 936823494652952584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400995) (lf 107212584542232) (lf 1153051258790969392) (lf 1400995)) (node (lf 12953575607) (lf 8855193846986918133790) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 116009885581324) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 936842186350477324) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9740205152083657170948) (lf 17248952545) (lf 855774099891798052) (lf 9740205152083657170948)) (node (lf 7315365931) (lf 900827140072210486) (lf 7315365931) (lf 7315365931)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1071979318270083114) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403094675) (lf 3309867) (lf 8781415881189735350308) (lf 10403094675)) (node (lf 16308986035) (lf 927851487487967304) (lf 16308986035) (lf 16308986035)) (node (lf 61028197523471) (lf 9150449853951027707962) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 74770817318920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1532059) (lf 3473761) (lf 801734196187250730) (lf 1532059)) (node (lf 136901614297257) (lf 9371765728147973521432) (lf 136901614297257) (lf 136901614297257)) (node (lf 729111) (lf 8265096218100487585864) (lf 729111) (lf 729111)) (node (lf 141303419347121) (lf 1153035862943596552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11342766215) (lf 878304192119652376) (lf 936853181466918972) (lf 11342766215)) (node (lf 9371810785588751548574) (lf 8855274911780210950174) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1663131) (lf 130856044576780) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 140749434142732) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204363) (lf 8255266875) (lf 140751447654412) (lf 1204363)) (node (lf 26940786647049) (lf 878294296917508126) (lf 140753326932028) (lf 26940786647049)) (node (lf 1153027620231053472) (lf 8265060166213724373022) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123709622460577) (lf 122608701145156) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476787339) (lf 3514795) (lf 140749300826160) (lf 11476787339)) (node (lf 12819243151) (lf 918841538850160698) (lf 12819243151) (lf 12819243151)) (node (lf 128107668971721) (lf 7600896327959819272246) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 1099000916437008432) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1745045) (lf 3244351) (lf 1098968476816998436) (lf 1745045)) (node (lf 31339772796967) (lf 1008919579315667022) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 9371900854828492554298) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 8560027915313891016712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8191210140627843104910) (lf 3408241) (lf 1153051258388316202) (lf 8191210140627843104910)) (node (lf 94905178124558541550600218) (lf 8265042148516679974936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 9371900865823608832078) (lf 2023623) (lf 2023623)) (node (lf 1675405039932162148) (lf 127554087092236) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 13221568645) (lf 17181917420) (lf 7231889366900686536718) (lf 13221568645)) (node (lf 101716705222821) (lf 1144021518340046878) (lf 8781695128555888640080) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 7527091329569755938856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1004417077119418404) (lf 1925351) (lf 1925351))) (node (node (lf 13892706443) (lf 3178773) (lf 936853186835775550) (lf 13892706443)) (node (lf 1071961176731336846) (lf 1144016570873266234) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15772262603) (lf 7822320307239519846454) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 127550328823868) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12282224791) (lf 3408201) (lf 7010528451209908797478) (lf 12282224791)) (node (lf 135802505322675) (lf 1144046259834699888) (lf 135802505322675) (lf 135802505322675)) (node (lf 16174948557) (lf 8855355995265201438784) (lf 16174948557) (lf 16174948557)) (node (lf 17114718415) (lf 7010555456314998652936) (lf 17114718415) (lf 17114718415))) (node (node (lf 1843361) (lf 3506553) (lf 8707718983484380266544) (lf 1843361)) (node (lf 69823350956091) (lf 9371900836136794882072) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 950352988990685192) (lf 14564368585) (lf 14564368585)) (node (lf 16443547861) (lf 1098968476816801804) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 8707655917696434176020) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1144021519011135528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 7527136365566029725736) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 1004399485335765034) (lf 7315693637) (lf 7315693637))) (node (node (lf 11879587977) (lf 3522847) (lf 7674593222366639472676) (lf 11879587977)) (node (lf 16174686377) (lf 1008911880586788928) (lf 16174686377) (lf 16174686377)) (node (lf 130306155323595) (lf 8855446061760190873654) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 1071979319612260414) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 1098969576328626214) (lf 7969714099905612644488)) (node (lf 66524816023593) (lf 8855193843688383250456) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762089264516544363790356) (lf 9372062987713613070400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 1098953083654209544) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10773348921001831055364) (lf 107214866432035) (lf 140749434224690) (lf 10773348921001831055364)) (node (lf 17114341567) (lf 7084369466302363254814) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 116010422517772) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 1098971775351734284) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 110511187370119) (lf 141303956250817) (lf 91270203015206) (lf 110511187370119)) (node (lf 7315267621) (lf 927848737836482614) (lf 7315267621) (lf 7315267621)) (node (lf 57729796874309) (lf 8855355982071061905448) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1004400585250062384) (lf 7449944167) (lf 7449944167))) (node (node (lf 46730922074131) (lf 3326257) (lf 7010555471708161441828) (lf 46730922074131)) (node (lf 12416606357) (lf 1008916280780783688) (lf 12416606357) (lf 12416606357)) (node (lf 100949364644900102929432590) (lf 7822320309438543102010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194637) (lf 140746615259144) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627467) (lf 3162467) (lf 855777391849996330) (lf 12550627467)) (node (lf 12416524441) (lf 7600896311467144855576) (lf 12416524441) (lf 12416524441)) (node (lf 778263) (lf 8855446071655795523656) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 765690004797243404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282290311) (lf 900827138058944536) (lf 936856480001851452) (lf 12282290311)) (node (lf 35738356228145) (lf 7527136360068471586846) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 1004396184921784334) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 104457765879820) (lf 141303956300009) (lf 141303956300009)))))) (node (node (node (node (node (lf 155655) (lf 9445854497302812360920) (lf 130849266171916) (lf 155655)) (node (lf 26940786663461) (lf 954852741401444376) (lf 140750642249788) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 9150449838557864919070) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 122605076447246) (lf 778271) (lf 778271))) (node (node (lf 110511187370117) (lf 3187075) (lf 1044928582776586282) (lf 110511187370117)) (node (lf 7315365925) (lf 1080971125167358006) (lf 7315365925) (lf 7315365925)) (node (lf 99135754527527676485877828) (lf 8265096200508301541416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1004407182319927344) (lf 7449927719) (lf 7449927719))) (node (node (lf 1243039678253408260) (lf 3309875) (lf 9002803831672416895012) (lf 1243039678253408260)) (node (lf 12416491669) (lf 1144024267454660680) (lf 12416491669) (lf 12416491669)) (node (lf 8781650092566125297806) (lf 7600977394952135344186) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 7674512142180183867400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1261716) (lf 3211625) (lf 1071950177185005610) (lf 1261716)) (node (lf 9150449853405433495704) (lf 7379562404179991855128) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1777875) (lf 9372062992111659581512) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 87970862497804) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1089541) (lf 17114816755) (lf 140753326931980) (lf 1089541)) (node (lf 31339370061833) (lf 878307491057238046) (lf 8560172060188781084734) (lf 31339370061833)) (node (lf 581699) (lf 8855364983772758523934) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 17181696160) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5167489029) (lf 3293449) (lf 1044936279357980728) (lf 5167489029)) (node (lf 16040419495) (lf 1008908577555300387) (lf 16040419495) (lf 16040419495)) (node (lf 8560226109437932765320) (lf 9371783759039157452854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 140752455090226) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3691192343) (lf 3506497) (lf 7674728330355460833316) (lf 3691192343)) (node (lf 34638307680295) (lf 1080980471888609364) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 9372026955618059157562) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347))) (node (node (lf 12953329823) (lf 3178869) (lf 8707691961886615994416) (lf 12953329823)) (node (lf 855786745484361882) (lf 7822338305145354944536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 9371954912317672259668) (lf 6510288981) (lf 6510288981)) (node (lf 16712114419) (lf 765702099425329164) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1105927) (lf 14093884496544902398014) (lf 1062927584633257998) (lf 1105927)) (node (lf 128104447385737) (lf 837761894164414504) (lf 1153052362060709992) (lf 128104447385737)) (node (lf 112713432342661) (lf 9150404808059149271080) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 140752454975524) (lf 1925315) (lf 1925315))) (node (node (lf 13892837519) (lf 3375385) (lf 936856485370658884) (lf 13892837519)) (node (lf 7583834161) (lf 900825483422752832) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 7822338321638029361206) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 129749620613180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 31337759285257) (lf 3440973) (lf 8707655927592038826022) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 7379409281792660979736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 8855365002464456196160) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946225) (lf 801715504489578504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15101075617) (lf 3359103) (lf 1153029268558086192) (lf 15101075617)) (node (lf 69823216705591) (lf 9372026936926361485336) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 1044957718224109576) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 140748628738060) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40133852209157) (lf 141304358969585) (lf 1071938082557100052) (lf 40133852209157)) (node (lf 4094042155) (lf 864791188308672547) (lf 4094042155) (lf 4094042155)) (node (lf 98531217785703672605851654) (lf 9150449844055423057960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 122606955495466) (lf 15906709733) (lf 15906709733))) (node (node (lf 114359947870344) (lf 3227943) (lf 6567806592340562624548) (lf 114359947870344)) (node (lf 11289920815357227327522) (lf 1080969471201927232) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 129756332400842) (lf 9372062982216054931510) (lf 129756332400842) (lf 129756332400842)) (node (lf 15906726091) (lf 140752455336016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 3391835) (lf 6789194546121779052586) (lf 1269787)) (node (lf 12953526455) (lf 7379517368183718068248) (lf 12953526455) (lf 12953526455)) (node (lf 1098997070630109380) (lf 9150503904843137646664) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107185) (lf 7674728314962298044424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 756694357796782104) (lf 1071957873766400056) (lf 1368103)) (node (lf 12819325087) (lf 8264961087021922041886) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 116011227922444) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 882802288551657484) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1204357) (lf 9445854497302006923448) (lf 936856480001851404) (lf 1204357)) (node (lf 31339370061863) (lf 1080953530968047640) (lf 1098992666072973372) (lf 31339370061863)) (node (lf 106115691323553) (lf 7822320294045380313118) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826975) (lf 140752454844436) (lf 1826975) (lf 1826975))) (node (node (lf 110512261243017) (lf 3252619) (lf 828759099197292592) (lf 110512261243017)) (node (lf 11879669927) (lf 864793393975787578) (lf 11879669927) (lf 11879669927)) (node (lf 99135754527527676485861384) (lf 8855446054063609479208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1004417077924724784) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295408787) (lf 3506487) (lf 7674674287159932289060) (lf 14295408787)) (node (lf 101167016476820) (lf 954875284275494988) (lf 101167016476820) (lf 101167016476820)) (node (lf 44535523156041) (lf 9371864826031473524794) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 140748226887688) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3391851) (lf 8560172049193664806954) (lf 10551960982613777399830)) (node (lf 33539064487979) (lf 8265006119719660945432) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 8265096220299510841420) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 1062930883167813644) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 16846250171) (lf 87970460172302) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 927848736225869854) (lf 1153051259730493502) (lf 89464347826477860678582280)) (node (lf 1663171) (lf 9150593953745941037086) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 950356289404665892) (lf 942187) (lf 942187))) (node (node (lf 43432789794823) (lf 3244301) (lf 104464342564924) (lf 43432789794823)) (node (lf 12819161231) (lf 1080966172666970147) (lf 12819161231) (lf 12819161231)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 140752455139384) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893331) (lf 3195205) (lf 8781587017975575740452) (lf 10268893331)) (node (lf 93696104703966975552176150) (lf 1080987068958376032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206735) (lf 8265042170506912530496) (lf 15101206735) (lf 15101206735)) (node (lf 17114734831) (lf 1153012773199069192) (lf 17114734831) (lf 17114734831))) (node (node (lf 12953329823) (lf 3342709) (lf 1044931877553012784) (lf 12953329823)) (node (lf 1126002723126591642) (lf 7822347312344609701912) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 9372026976508780085344) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 90163980304396) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2617368583) (lf 141304358985975) (lf 87970862825492) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 900827139132686376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747289221) (lf 7527109343968265453608) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 116009617293350) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892837519) (lf 3490073) (lf 1044949473497514064) (lf 13892837519)) (node (lf 1450153) (lf 918839882200670272) (lf 1450153) (lf 1450153)) (node (lf 59928551661581) (lf 9371864823832450269238) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 134155384815676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10330573028832560988168) (lf 3440975) (lf 7674674288259443916838) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 6862945483724127797272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 9150539929242110165056) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 7674674271766769500168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 417827) (lf 3473791) (lf 1153049059767681072) (lf 417827)) (node (lf 106115691405495) (lf 7084306415907579953182) (lf 106115691405495) (lf 106115691405495)) (node (lf 9150593986187708924056) (lf 116009482878988) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523800631) (lf 93462515236876) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9740205152082650513412) (lf 17249018097) (lf 792723705108496420) (lf 9740205152082650513412)) (node (lf 2885984269) (lf 900819985864507427) (lf 2885984269) (lf 2885984269)) (node (lf 15503843527) (lf 7822320299542938452008) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1044951123436044330) (lf 16443613413) (lf 16443613413))) (node (node (lf 114361021759624) (lf 3457321) (lf 7674611236765148987428) (lf 114361021759624)) (node (lf 12282388627) (lf 1144021520621748288) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 7822284280641524072506) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 738665108095467528) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 3375457) (lf 8707655929791062081578) (lf 1302683)) (node (lf 106115288719529) (lf 8264961083723387158552) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 8855365006862502707272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856721) (lf 8707800026287440527368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120682653817520134) (lf 837753097467224088) (lf 7674728341350577111096) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 7084387480700872769566) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 122609505796108) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1098975073886666764) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1204359) (lf 8523833451) (lf 1062963868517138444) (lf 1204359)) (node (lf 57728185999399) (lf 1144003925751349272) (lf 140753058463804) (lf 57728185999399)) (node (lf 869299194036617376) (lf 9371846796239801221150) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348696) (lf 14966587452) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3318163) (lf 936845490254381104) (lf 2885787659)) (node (lf 12819243175) (lf 900822184887869498) (lf 12819243175) (lf 12819243175)) (node (lf 114912455598217) (lf 7084387493895012302902) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1071972721602969648) (lf 1908841) (lf 1908841))) (node (node (lf 10268876933) (lf 3391803) (lf 1044925280483246116) (lf 10268876933)) (node (lf 134152767963284) (lf 1144026468625399884) (lf 134152767963284) (lf 134152767963284)) (node (lf 62127843434569) (lf 9371873833230728282170) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 7010501413119470108680) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 105014032031895) (lf 3285391) (lf 1153035865225297962) (lf 105014032031895)) (node (lf 67624193450035) (lf 7527172385566955733016) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827015) (lf 8855446073854818779212) (lf 1827015) (lf 1827015)) (node (lf 66528306159701) (lf 101165807632396) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630814725) (lf 17248985325) (lf 8707601871202370748430) (lf 4630814725)) (node (lf 128104447402149) (lf 1080953531370700830) (lf 1153049061109858372) (lf 128104447402149)) (node (lf 55531042054213) (lf 6863008542915004121128) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 122606552842276) (lf 1990885) (lf 1990885))) (node (node (lf 1216014782356905990) (lf 3293455) (lf 134151156957244) (lf 1216014782356905990)) (node (lf 1071961176731369638) (lf 1116994973108994106) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7181295691) (lf 9371810780636921724982) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 122608700391484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546515) (lf 3342661) (lf 8781713118765142343716) (lf 10671546515)) (node (lf 105015777091751) (lf 1144037459110920259) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 7600977398250670227520) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452495) (lf 7674611221371986198536) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12953329817) (lf 3424633) (lf 140749300006960) (lf 12953329817)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 122604673400840) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 1044925280483049484) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208302727) (lf 9445881521099733975230) (lf 765693304540315668) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 1008898686447255592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670170696942895236) (lf 8855274917277769089064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879587983) (lf 3440927) (lf 140753461575790) (lf 11879587983)) (node (lf 1974449) (lf 954868685058244672) (lf 1974449) (lf 1974449)) (node (lf 100344827939109294114947084) (lf 8855392018564662329398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 1044939574134595646) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 101715631349897) (lf 3375445) (lf 1044926379994873894) (lf 101715631349897)) (node (lf 66524279136297) (lf 7600815246673852039192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1044909887320457224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1466531) (lf 107212987195422) (lf 1153052358302613552) (lf 1466531)) (node (lf 106115691372703) (lf 9150341752166807830558) (lf 106115691372703) (lf 106115691372703)) (node (lf 761883) (lf 122606955347980) (lf 761883) (lf 761883)) (node (lf 16712130743) (lf 1044928579017981964) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10268778631) (lf 17248952513) (lf 1044925284241702948) (lf 10268778631)) (node (lf 7315218445) (lf 918834390481076278) (lf 7315218445) (lf 7315218445)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1098994318964588586) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3391789) (lf 1153014974101405732) (lf 12013707411)) (node (lf 133603213631667) (lf 954873083104755784) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 9371810782835944980538) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 882780298318807048) (lf 1941613) (lf 1941613))) (node (node (lf 10671579275) (lf 3490145) (lf 828755793951522858) (lf 10671579275)) (node (lf 136901614297241) (lf 7084387477402337886232) (lf 136901614297241) (lf 136901614297241)) (node (lf 680007) (lf 8855392028460266979400) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 8781695088973470040072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15503532199) (lf 864780748853870616) (lf 1062953972912341052) (lf 15503532199)) (node (lf 1581121) (lf 9150422816960100646942) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 17181597708) (lf 2056347) (lf 2056347)) (node (lf 113643491687329514818043960) (lf 101159096745996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1335435) (lf 2089211) (lf 1062977062656868364) (lf 1335435)) (node (lf 57727649128485) (lf 819744752982736926) (lf 1099009158747635772) (lf 57727649128485)) (node (lf 9445602264933327044768) (lf 8855355976573503766558) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 116012436684880) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624270987) (lf 3547567) (lf 1044932980823097394) (lf 13624270987)) (node (lf 16040583345) (lf 927843788759089210) (lf 16040583345) (lf 16040583345)) (node (lf 119311039013001) (lf 7822257256844736544822) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 140751649767472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408773) (lf 3350935) (lf 140748494700580) (lf 14295408773)) (node (lf 34638441930791) (lf 1080977173353726030) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 8855446063959214129210) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 8707601867903835865096) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 8191210140627843072142) (lf 3441009) (lf 6789203556619568693296) (lf 8191210140627843072142)) (node (lf 94905178124557991190806554) (lf 8855337958876459368472) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 8855446074954330406990) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 129753110380556) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 11074183301) (lf 16779215084) (lf 792711603769704462) (lf 11074183301)) (node (lf 97318121808009) (lf 819747502097350696) (lf 1153049061915164752) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 7600878305864728363048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3195157) (lf 1044939577892864062) (lf 10671480967)) (node (lf 1071961176328683662) (lf 1144016568389754938) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 127557509644348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282159239) (lf 3424585) (lf 7231889380094826070054) (lf 12282159239)) (node (lf 100617327796375) (lf 1144050657881211000) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 9150503900445091135552) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 7674638242969750470664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15101075617) (lf 3539321) (lf 9002866888664269963312) (lf 15101075617)) (node (lf 35738356211743) (lf 8855446045267516456984) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885013) (lf 950356287525617672) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 140748494503948) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 17249067257) (lf 855765297222090772) (lf 13356032135)) (node (lf 12550758539) (lf 837769590141796387) (lf 12550758539) (lf 12550758539)) (node (lf 6912811079) (lf 7600923341861002149928) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 950357389318963242) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027071625) (lf 3178789) (lf 8560036937906308562980) (lf 14027071625)) (node (lf 16174817457) (lf 1008911876090257472) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 140752455188542) (lf 7449960491) (lf 7449960491))) (node (node (lf 7969822190145161576596) (lf 3424599) (lf 140748628918310) (lf 7969822190145161576596)) (node (lf 66524816023577) (lf 9150341748868272947224) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 7600977402648716738632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 140746615652360) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11342749829) (lf 107215269134371) (lf 882806686598266936) (lf 11342749829)) (node (lf 140200686117023) (lf 7379517371482252951582) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 116010825220108) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 140748897206284) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 110512261111943) (lf 141303956119745) (lf 792727003643379754) (lf 110512261111943)) (node (lf 4094042125) (lf 954870335600754742) (lf 4094042125) (lf 4094042125)) (node (lf 44535120437257) (lf 9150503887250951602216) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 950360688256548912) (lf 7986815079) (lf 7986815079))) (node (node (lf 46730922074117) (lf 3162419) (lf 7231916400593078714404) (lf 46730922074117)) (node (lf 16443187379) (lf 1080973872671359048) (lf 16443187379) (lf 16443187379)) (node (lf 131405666967755) (lf 8265042167208377647162) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 6272532570977943535624) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10805797013) (lf 3195235) (lf 882798990016872490) (lf 10805797013)) (node (lf 16711622825) (lf 7822257240352062128152) (lf 16711622825) (lf 16711622825)) (node (lf 974919) (lf 9150593976835685220424) (lf 974919) (lf 974919)) (node (lf 141303419117745) (lf 78069352218636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15503646887) (lf 918823944382414872) (lf 1044942872669356092) (lf 15503646887)) (node (lf 35738222010417) (lf 7600923336363444011038) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 950356287928270862) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 107756703416332) (lf 141303956283625) (lf 141303956283625)))))))
set_option maxRecDepth 524288 in
private def p38335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25da99dc1150ad54ce60de8624a66f0db440553358dc61d840ee5333a4ce0532998c12312b14cbe0d29250a65b11b42d149af8d12199c4d7532b8aea185a994c7350e72193a993c72f10a94c9617683a6a6470bb41d553218e4a1ca4327531f8b9a057a977c60525dd4c764e4896ea5cf1814973531b8c1e0f5c09e819aa5df185c4b789c925cf234c4e392ee82ef173497340bf827602fa05cc1770172066298cd253080625dc98bc979124d4b8630481b925c14c562e486c7101d21fe30485c510fd4c4e4b793119392271a987c825261b1c2441e530b8c0a1f3c1e08846a61303ec0c1530792de494a982c11303054c0e08a8182a60318143e783cb108d4bfe130864e90ff06fc43f52fd8b66185a97dc84725f3271c4e4892108050426088810900494bde30492e0a5eb182431249598c0e0eec0b6818e90ff21fc312493d92b2271449e52f38a92169c2af92f18d5e494a977c18f0b06211a976c3e910ad4bae41587d30c1a21a41e98856a5c3171497052e98d122152973c13502bd4b963d287ad0c9d4b8e4bc88daa5c321c431252df92ee25e44de52dd88064b6e46992d99392248294dc60925354b5e2de8568a5ab110c2b452d386be16e40a752d180de238e47189c11141226e0e9869311354b3e4de88cf92f2233a966c6670da10776333870c839307240ee52cb800e3c6c7aa82851df14b2605085f8a58f1dc4333868f04761b42962c5c90d9a2032961c68d094924d64b68934a5833c0c46f52bf88d612aa95ec46d00494aee2128559087d26be3b086d29137017c1014811913626ba404c8090b1a20424c4c8fb136226220bec17d02f60092456c9c3115922164428008a57305ec1d552b783960c7417348899112002295ac42f0bf14ace33e874b0d4d4ac637885f8a54326a44e189869187230c1654f73884a19842ac84409e7f137c2fc4007800e3cfc77c827f1ea923fe4e088fe91a3053c44fc89f11a13dc62f984e6912f1e8408288971359116621584589edf1a243694f678d121b42794c42508821e84783c9331357265c4d54f039382238a4c1c2b30f01239e34487ff0da1223e44788e6923718c444d8982920b1b94480c6e70bf1230e47189c111f1221e09f8348800f001c77c8f5504e60a3c79b4007800e3d521dac0f105c9001e4618f63000e3dcc1da838b12010ed679488c31ec63c1c79b92a11e9e0fe418f81cb052a0a4c7b88f030d0e013c0f888e3110e246c1da4893912624127a4c17507553c1e1398ef892030c0c7a440079e524a847a78007063e3d8c461cf551df20a44480479f8856010c33c8454895b214c44143a58856010c33c8456800f3ca40e580071e0e4a847a783a5040a09047b686550fde1a0c3cf85570ab23d9c21580430cf2115c23a86ab095a26123cfcf29074a090495082051e523db43418f4f0fde072c2568655134e1e8a1d2c0071e0e4a847a7929f1ece19842ac83a51eda1fbc3cf87a283d7072c0f54897912e230a3cfc2170d06072c4d384ad910e238c0f543a59eaa0e943cf8ef8874b001c33684ad1e9207440f28ef91eaa00341d2890184e63cda1d2c6e904c60e940c3488b8dd21c323cfc28b1edd12b60e580071e0e4a847a780f10f1a0c7417488ff110e24b44d384ad253e3d9c2128661006a15643cf843f0fca1fbc23a8f6d1eea1dec36b44ada5423d3c18e81cb0f1a001c78380f105d2240444588e5040a09047b6868303d5001e0e8803f095a3dbc33981e504820c041868f6d1e923dcc32a8006a55f2394956c9c31201001e3c681cf2542001c7a744ad9df20a2c7aa4007840a08c41208f291eda0c743f7879d134e221c47188ff095a001c17452ab8b1e0d22954c4bf09cd4a9e93a8186a54b16f42b552a3915e24c64d88930a54308f494f8f672546009c01f8f0705f60c247a48f731eaa073c078878d0ab2041495088bca54708f494f8f6703a2079418382fb061219447838f491ee63d540788559039e1e343d089a72543221c47f82eb071e0e2c79b82911ec54a7e0e880430cf2079294ec6f30146098a94dc5bb0c454a660e6804f03d94a5e4e488d2a52b1a2493152938d121b3a948c35d06a60d7c5a6528f86ae0d845b2528d80961a0c0f6528b84aa093c33686cea51316242c38173250f028c2fc5285880e4a0e4db89b912452f5e5eb8bd1182a1a84609494193462502940c6090b86150431140bf817e49ea5ebd28117ae1a7c5ea52818d461a9461946d98ef21b5e36c86330dad49fe10982071e3949f630485c510f61892293c6090a4e12ec282527b82de0662937c60b24dd379e6f38de90b4549e6417882d0c9d49de0bb8024895b1a0c0f744a7895a162c25346eb8dda1bac2fc527582e205cc01246af92e21ab64e289588c531abc31486ac92a71304285489d913a254a939c3e719fd15f62c1857d108d49c6305846909761494282526f88d21422936c82b10b149ae412883ea4d30ab41d6526791a62724463526586ee17340b143a98c0e05b440c819102cb211c46d897913a1056e0b2858f02b50e9e1d485f7074d498e33486cea4c31c0c92fc70b0c9d49760bc819aa4b716e41ac87f4a4b30efc92752578e921d1490952558b421634047811306fa0582929c6010b4e17ec30b525182de066a927c12d031d49362d98612a497492c018802d1ded492e7d980291e31) (ReplayFast.packedGroup 6 0x98a283c60b0a0d140e30585028a13182c284450b8c16142a42ec60d10b92156306885490b3183442c4f1b800e3c6a17cc1d705f1499609a9264833f183c0cf52518c1e49420ccc60f0331066e307819a833b183c0ce48578c1a215a42dc60d10b514ce2e18532a637069c98d53d9903e4f629dec3d927794c5e3ec9316a53b075494e412f804a0424097815ca70718240de93828343183c0d046bd8f621af4404532f8c1e04f41f6932e8ad716fc2b554738b921ec4405880910761f54360943ea8e305b4a37c3b7289915ae2a7811d0ad551b60c685e109f151ae234852d095551a6093924d8b6618040a7935f249923462d9925311a225ea9a6c1232699519e062817907ce183c0d2819ca8cb21bc3d893dd10765164a1f53418c1a0fc49a054638a6e1292a30c63f0da1517e0938330a5d31f74974545da8b2516c41e53218f564c829dcc54f023a4ee2a2dc7012731516638287b91081515e10c90da8173183c05c45338c1214cc31154558ab2121aa29c70f0ead4d9e33686d2a5fb1f4c4338976a5db0e0409a936692ef183441592ec927b24f424348cb8c024bf44bb897312f226e44de88cb286716e41b080690d4a50caa28c4a7094a19a434686d08c2f180430b544f8b720d8403486a5029e4b3c3fc544d8c0e048c0c7544b8a2a5012a24d2830801511e96c8406a88b03ec9a454438aea234aa20c921080950fe41188210c9d50f62fb883e927f26e449f543ba6be0522a1cc64f25ca1f4440354318e0a50c2a1bc5b7029d50d638782b6a81f503c2435433a81a053aa18c7010c9d50be09881ab011605729dbc605276d4c9e430881f264d50b640f83f327c94ede40c93b6a8571fe44d989c7939218144e38846a64f183499349039362240aa14d2df0ff1509e9ae8148a84b21bc40f860d0fa64c9a99bc7d70f624cdaa11c8190c0a0f1c3e78846a5df4bbca10c5750ae60592a0fc7d706ee203aa0ec60903624e0aa0dc7df0c1a1c3c1f7885ca6871d5c27b86f726855066306872d10aa1674064936ea82f16c440c83c925dd50561ab94138f8e1fe2a08c6f710794fee2e093faa81f252c49d455d8a921572312c60f0b8e06b431253b58c0e4ed2469c607080e248449189c91372234c4db818f281b160c3fc540b8dc64e62a04c35d080d501e2199236a80b117424653e98b7e4fa2a01c34f28030b2420353ff83a20c429fec85f0fa6202a9f8c433090d4f4e18893f106254f0e1e187c306ba181c09185b927a64f0a44ac00912da22529fac82527e94da63039368a7f71eec99d53f9824605329fbc76d107d4fd61f493e4a49f181c1e5924ea7e70f849dd53f1807e07929f1c7f90e324f8c4dd53ef8dae434a4a5c9c91295054641287b1107505260a88575029114fe43a853ea7db4c444cd53e58c1a4f929f5c90b12414fa62a7856a8acf153c2b352d58a9e4b529f3c97b125210229f2c8610e5e21629f1c75d1343268c4d053e18b1e168440553df8e1220e29eec7d50d62201a9edc7b9107d4f66306885f0fa6215a952c54f0f764a922b5c7af0ad54f5e4908406a677153c99d53d590de4c329e9c9c9124226cc46384070ff208ac0a753d18e1220fa96ec60725b94b6e1dd812308064b6c4ac53c790564f1a9e7c3c902cb18140b253bf8b724efa9d7d3af0fe94bee30292faa79b1e5441d5359823e4d629e5c59f0b3a0d129e4c4bb0bf14f1e0ba9322a78b05d49dd53c391a6271c0c785e3108d4f061b3841aa77f053496787f486870bb41d3828f06830d042d0834282cb05940c753bd8fbe4e229ddc82526454e26306886527114ee63dd856aa6db171c09a836b26d94ede3e183bd25f54ed60c792db080d4ece96c8404a76318244409382a75f1ab44da53ad810201dc01253ab90ee0b7c21053a98a9e4a9248bc9c5122d242e4e4890aa74f1cd49cc53a58616060a9d1c11303114e86089939f82ea060a9ced31113654e6e22e895d939225742c253998fb21f743275397907620f49cac6e3272719bc38653918bc64c02495c54f022a17042b5453f8c1214fc2e18620925324ac494538f918e4c240a6538d939e25464d18950a7171c2429e84e6a713207c42b53878f7620ea9c2c6010f8e20641e388472626185a9c1c5450c4d4e0643c8624a4bb183c1f5925ca6ff218c312537d8b6a4dee34f87f8a6eb18240d4937485ef49e417b5379879e105a98dc16f2635184e2d785210c254bfe2a985f885ef0f841d583ad05ee4bfa9bbc68f0da54dd609e83ed24a14dce1ea841a8d7b1ac435e9371904220ea9b7c5310a114db6089815e8d7b1af43278701104620e29b5c0c924e14cae4908927139225e446989772656063a9b4d2fd024625ec0c788dd925623729b3c2ed0fae0f841a253658a76188a9b1c5f7107524364dc890ca6c305349afc97326bb26e4465535b8faa1f4432752e793924b9a9acc10d00494b7696e818ea6af209441d53559242249c4e4897911a625dc0c785d70c2d4be61e092f926154b6696c89c6a6a718341ef819b0bee215a9a8c127078a4d329a7c60d07be494298ed31d11a54d362d9860102da4ccc0c748279052209c32753178aa6209c3c948db91b64c5c202534b8c1a20ac1f5885ca693153c2b545678886159a9a3c529097613929a2d0a307fe424a9a1c4af09d14d0609e932ea67f153c2b3533d92f2)) (q (ReplayFast.packedGroup 6 0x11424dfc8dd137d558699e8616aabf0df40ad555d8e121c1422a555b90562172aacc59d0955555e3469262aaab11a4281555382660572a42d3490ad21e542189484aaa325ac49f9484aa9f06d4045815aa8b71c14a2d554d8962257aaa5c7d10f2555262fa84e6aa8f19d422b554588ba505aaa1c5fb0b4e146c21994acaa83030c01254afa95e157aa9fd347097654f622b867109cd03360d080cb81960334012553ba87a060aa9cc6a52829244645f8910aa6f1cc44c7533981564ce2084c1f500c102fe044815a817304c405c80bf021154d604494a6aa67217c40f95318fa62152a97c6c30c9d54b63ca9356aa5719e422c552992a225d2a93c511282d54963ca883eaa470f14a90c16d28f104be099812eaa3f0edc387885caa3b1ce439a92e4aa371b8c3865519876e221aa8bc59d0a15545640f83f190c253520cdc3f10335544e2f9883eaa2325444e7884aa75f4ebc2af550f87925132a86c605024e1f3c44c89d11089542e3988502a71b13dc9c68844aa1314aca63550782de04f41f6819aaa0b24fc24455038f2a156aa80c11d030d53fe2c0814ea9fb17cc27454f582ea2094a7a54fb82da5272a7cc7b1101153c63e194f0a65b20ac42b405980b24cb2a7bd43f0bf153d641e883b0bf219bc373870ca9e7160c3fa54f18e322112a77c697095153b63848f71261953ae25e864ea9d30fb4a4854e7a4c212f427154e58fb60bc43c954e38bbe2112a70c5e3108d537e12f83aca9bb4a5c9889391a722493aa6dc5bb277153662c289410919535e431881f29ab1f7c1f78856a7e705d49f954d38b761882a68c7c31089533e980939d24b55336a5f92cf282504e60bc81a081f304e407c54cba7322152a64c819288b1f0c42346eb8f2a5112280c6eb0a021312a09c3592825531e2348504a98b16f49dc53dda7ba530ea1f883aa98312fc27254bf824e0d640a754bd8d4e258c4c354bb897a17e24e0c13f138152e62e288710c4152de0648506a96b03ec0c354b388b219c433a883e8d5f1abc2ad546b811a51aaa58d3130c2d51ae2e486cd28d552be35689710c2d2526219855d09a225244ad54ad8aba1ab44b88614927b17fc219893d0ab925864b089d0913b13dc3ab889d134952ae1f993d8a95302aca53c2cf01c952962d9861aa947172436694a1a6aa12a2177c063029503e617780f8a93f19d422a549d90320f140b2549b8c2a1abc2af54998ade1e7c18b43938726257aa4bc89512c952560648508a92711ec4ae549183e60d22443c1f9110d5216a4287f0891f1a7c247548f89c220faa3ec96b28fa520c21887950add52360f98254a917221445e54898dde098aa40d35d2901521e96f861aa90b15fc24354838d3e1feaa40c9730c3551fe94b896f0c3551f649f896b0d3e121ca36c57f0ff151a640f8854a82f12c427b5385860208dc1a3536f85da0d029aac59d10194d0e0208454a67312ec282532b83e60d02979c4dd0bf14a3e38c84f6a51b19ac228527f83c2077c22c4f29805603f40378889114527261aa9468938b00e401e856893870b5c3c049c1827200924dcc4d109ee252c4a149b78c064d0a4d8c60328d91af643786bc935318049aa49a38c024caa4ccc6611e51265e0b69416838307049d149958bf64bca4c9c5b127090ea61e483a8931f182c9b7498d8c124ce24c0c35d251d25fe108927e876b073c1da497984324a320c8c607032107a60e581e88c37180430d42e9839e0ba2173c1cf05cd0bae0e782ea85cb073c17241ed839607b20f8c1cb03e109760e6825c887b109421e443f884a10fa220c425088113e630184f88abf15242af455b8a92156a30cc6010c31211e3028846832b181c0ca418d8c0e06320c9c607032521263028848908b1814422484d8c0a213227ec60309f913de30184f689f7180c27d496192f2258244cc979113122364d8888c914b26c445249639386258a444c9c3111125f64e189a8925f270c49748bf938622fa4b6c9c3132525264d1894891df268c47748bb937222ea4b5c9b9136d1b864e286e09273271449c4945938a251247bc9c511ed257e4e4895e81e7272407949159392245248fc91f133125a648f898c926f247c49b48b792da22da453c96d114d244e4cb89129183265c4604631938218c2233c9c108cd22164e0888492cf27044ca48b1938222c2370c98f0dc118c64be863092cb2604318496392fe18c22f2c9690bc925864b585e492bf25942f2493992ce17922c2c9610b0922ee4af85849133258c2c244679272119a079c8bb01e5002644c800891232244004488d911a0022a3dc7c3279f20640b693ce83df072c0f746138c02184aa3cc12d031f181c0c754778b66185630086148acf16f42b3547582de068c098819a90971814425525b8f8e496a92cc60724b14ba630692e8a6cb18249b2541f8b9a507aa0ec875283950be2e5942ea7cb207c9f2536d83724db29d8c1c727614d3e0d3934e82ef0ddc0bb52d78a9e4b5a9bfc60d26fd4e0630493809ee700d47b940bf8c1e02fa93dc60f24f549b6306926c92a7182c4a944518856114222bc42b08ad1e4e2a9879281f3155407c41e583a20792101c1d30405189e30486268c47182431146218c1218822b7c54f0add15a62a785688adb153c2b644c5885e1312229c42b08a5115621584548a0b182c282426383aa) (q (ReplayFast.packedGroup 6 0x1c34b4b8a6114ca497a1dad38910ca207c42c86e30022449417093d9277a0ed414a83a7079a485c8cd826d22690f36193969707990ed6892832727124f649de83b507a6240c1e6c3cd186d240e9de938910ca207c42c91250dc6004419383d312060e2c48e8a3f28152476106821321f5240e193863914822994b4c820d04260e5487243cd94c22994652945b0d42328a1dac865103e4e2442c86e300220ed488191af050a3faa1dac865103e10749c488590dc60044892832710860fdc9cb911707160f3448e8903076a20ec1859052a72f4ef41038a3f14824e5ab54c76125995a660ea86ef2d32098ab53c8652d4b207c41e56a383c21ee418856a196661a7c57e512585a64492b4fc01900364e62892d38910ca10641bc881f2d3e21643719125002319cc00881e4a24b21948e0912504f247eab4fc841061243f687e969f22460a04888569f84f209f48fb50fda1fa46f414391a8ad3b19cc0f25151871e0e548a8569bad365a74580851f15e15a76290851b16255a6e5978afd0a2e2c72b4cc0212731526e2d3949a85b7219416d837908315a5e1ca838b231557262d395c886af0d5ca145695a0165a4e137918a838b07149c056919f2609b47c8568fa22a400413d91acad1b0a2487552dfa5be1fe286cc21921b150a62d886a12852185a008c01100264e62b45c5bb25e95a260d3965ead0f16c430b56858ec259fab41c5fd0c295a062fe851f0c2959fe0e981d104a5576e09687c70b620f2caed95b5ab6a185ab3ec175030d522e015944d032617740b58169009222ec082842729151bae4b5935d0dd5521e2d88521290e4deab3dc1cb039e0cbab3cc9a10eb557b6af6897091832304082567788ba22eab3ac5b9029959ce0ba81848dd716e4375925aace3177c27b566f92d64df2375c6eb029959b69888844a72f104c9f29396a73b1fd49ce8844acd7130401256698a12141c2cf85f503414b562de92d4accf1b9c26256658c7a1b3ab31c11b0311598603c80c101c9597e0b78184a56325442c2527784c64a74958413b826e067c0ce813b24ed597605d80c10049596e0b981712cb3020c03c8024acaf14dc07753a7904e215c9d38858acab16cc30b5653811a03b2b28c5192b9958a60d79628ac9f2064ae6564d82f20672b25c58f0b3e12a2b24d5a328f1591e21e892f1165591623880c30a09590e16c963cac230234b0854af8bf652bab1fc1a72c7d59062a180ee826f04dc928563f82de060ab1ec1bb083958ee0dd939ea4bf1b8c92f56398d5201bcb1bc8a7131558d625884faac6720941d556318be62162b17c7191095577609395dca51f1474258845d251d58b6062819cac5714bc313539b825a4e6a9a9c5ab0b6a2e6a436c86d26a558a61ed9250a6a74bd42c6858f26a5559eab387f8ac4f1c3c42a54d98c061174a6c56258d3e434ab11c96b0ff1588637b9452ac3f14ec313561d88664332b0dc45d1a215866322870cac2f13142fc549d8f9e5272b0ac3dd10b5584e1ee841ca66704b499994789053098c156882910b95846365960d8a86129ab05d60b2c1e58348b482851f91583e132827b04f23f3ab06c26d04de3f8ab05d60521f63ea413990e4ac0b58147d3827f21d55826132827d04f24612b03c26d04e246c2b02c26904ce3eba8b8d1b51fde09cc8b855fb8b6257eab01c12326665132b00c04108b157fe38c8b7cabfb175430b484d89ea2132afdc5ab0b722edaafcc5ff0abd57de24e84930b4557d6346868b0b4557ce2fd855eabdf57c4af785b10b7216d45ce55f18b4e16b42d48b9cabdf2eec2d98da48e771cec28354cf9032533aaf6c94509ad56f633495bcabd71f3cae6d5cd0c2925262ff8948abd3049c0a655e788661572af2c7c30f8e336aaf1c7f525bf4b7c30a55e18f861f1c67055df8b7225ac9ae87f90b060532aeec12317d5576e2eb85d502c957662e192f4abaf120486655d5877e04b44d48402aba714dc074557982ea55e2ae8c3410602093aae7c44902364b5aae6c9c712dd572e3588808ab934c74ad355c78e12138aae2d35d12e6494aae1c5c90d8e128aae0c53d01d14e5e40f840b272e4e2441d883d0e0619bc9cc557d90f21714abe55bf813a0092adec667108156ee318892cab731e544b5925aab6f494cadad4dd12dd56ce1e883aaa6434c8442a43d3ab02219440f883d0cde18340ba83d324da0eb49c486e303aa164c95a9398ab631cbc42d55af8e5e49b2ad6d2df24a556ae21884e4ab5321f41b882d52ad5569e2fd8614ab4b1cb428155a3a63a494a9cbc81f08164e5c42c557d903e1f4c9ec885508164ff4407883d0f5a1e94344957cab431ae4a1f559f90e60542acec29b0831566e94b9522ab331a2441355978b420682acac31703be4a9aac9d253078a05b44b7929728f15646487890d25c6563e4e69390a77705e49dd558d82da0f2440c92eeab171f0c3fa558983e60942ac3c6bb0d8a193aac2c175079e4eeaac1c1f5049d502eac0881f10ca20f4337938928162162ac0c865103e20eaabfc2ff075555f6371864eaaf70034953557990560eaaabbc3610d421feaabac73d10b955ce366880eaae309841d6556f859a1062ab6c9310879543e0b6950eaad70f5420c47378d922022399c7370e66193aab4c67108a953ee09694faaacf22644de55658f9e22ec4e655638cea) (ReplayFast.packedGroup 6 0x3784b998e819d0209fc7545733ae523784b998e3704f63a12b99c3ff050a38c2b97cde12e5e390a6f0cde11bb60ffc6f25731848e5cb2b97c5eb2d925c82b96c03b03c95cae2f485eb05560ebab94c8df01560fdc2f585e92e4a5ba6b74972785220eba721ce4305120a14764572581c603742f585e90b2e166430686090b3616240eb81870232042c182883f0eea220c406829700c2199c2f585e70b2e162414882cf014a0094320842b094a1b4ab74c5990c1a166c30796e891bf237c6f48de107f2379246fc8df2dc6237cb91ce871d560ffc7594eaf9c8e09bc73c48df91be3aba45fc8bf11453abe7578ede91c3229c4704e338c7a1c3246fc0e301ba0fdc2f588df1c665c84b648e439c6e0a2c72157218bd220fa719c3f70bce166430686090b121dd441b8883101a5c6cb9082731c660fe471c97251cd1398eb91968c9c67179c7318e332e4b5a341209723a53e1392b90c60b0bce165c2c48dc31d7638dc766824109de4a7c75b84a509ca132c23f8d5e91bf02542cc860d0c121624018828505123aa46e18ebb1d9208840248775106e220c767880d0cc65c6c0e48ecd11be13bc45880b2ae3f0c2441d571d8bd60612757ceaf07f23b4ab8dd6d70ed25b92b8cc3ff044e370a100c64104020092b8ac68f04055bdeb7b8ed2adf3183430796f92e2a5bbcb8bd6eb18115c56b7c860d0c1e2f7465b97138792325ab88c88f03e1104620784111c4d5c3e17d83aaae1b3b7c20a8e18a64717ac2f49322ae175c2cb868e29043e395ab86c213040e38fab85ce311d26083472657098bd65402a7dc7cf29f55c1e180830326915c1623a84c70a8d5c0e23a8546ae034b04b6f56e3adc63a141fc8e80adff0fe470a4ee385fa061a710c7190a3238840718ee287270e441c956fd8b5e34b2b7cc60f2df25bee1e183c1077a2f6ab7cc60d0c1e5be465383bb17d95be6306860f07720efc5fc56f79d5e0ffc7504e999d9a3a641ff8eacade717ecac656dd8c1a183cb6e860d0c1e5bcc5e796f5879231a2b79c60d0c1e0eecb78c3bd17b10abe2cc860d0b36183c1fa82af068d5bbe1e583c717dd5bb602596d4add70f1467b56e987ea0a5c1a356e7809607bab72c5e90c1a182444187b1107d5b8e1fd83fd1d515b863a5867d0d515b7e02796d4adbb312c5e696db87863162b6cc04f03d95b5e344860b0c1a1b8c3b0873eadab1a1c0f656d386d25622b68c04f0d0607b2b67c307030d5b362f58186ad9756345a756c9861a061ab63c96f2b4d5b161ea8348ab4f169cad348fb914a23eab61c6a9224325a44764f178b8e4bd2195c32b044608847b2432ba24208b478b43298656160c19456c18b92173404856bf806610f4951d2a301515af603796bb926e22a2b5cc5c703864d92b5bc45d0a2a13e2b58cb0f161a00926c6d6b11aca14546c656b38a3e5acab5ac5130a2e358ab59c5190a42357ab58c5110a3635bab57c5bf0f5e4cfab56c49b0cd600f422b54a18b92528207ac5af0a2a185204dc0f501360092b55c5af0c3515ee2b885810c2a4c740c745778aee15ec40d816d12bd067e09e83d7035e067ab53c5190e325a7c42285730afe1854a9484f6ad3f273c4e88951267a13dc2b88614aa231c6494787cf2a215a667f190fb051246c2361c6c310195a5e3c692b6ad1b1ba4b1ec6730e1955be350869f18e1502e06f84e4a73b1f0c9ce5397822a15a29c4c7670e193eae32386390e19004640f8865272e502c9c4863910b200441e996988023207c4329397281620ec009863900220794184956e80234e5ca059389004600443ec93bd2c7a3eaaacec5b12b3a186ab3cc9a112e958f61e982f8ab3b59e44ba539783aa075c0e880111f55497e16f963ca33711d436751758e1a20f28a8c59d0b1a3c9286cc6710cea2102792c4a901be128a788cf25043e084c1158f109e4b4364112820d1e4944f689e9151236d436686c8f12a2a344241428ff0a283441c1428feea27b44f488f827b201544f613c827f1f7d442e8859117200609ec8d7510ba2163fac13c8fb6a2170a1413f9102a1cf1c2c41e4fcb807202427d5cfab21ce45d41428fcaa1cf09b41378ff29f57439c88582731f5543de89e90f71fbe0a148c5513da26a09cc1368fbea26b5a5488f5125a24a44541379000a24b09cc1368fb4a1df46047ea828521dd414e18b8ab781ee0be248ec28520f5240e481891d1f9e09c47d7491d84ee5a32481d005223209bc8c243cd879a09cc14290f2879b3f641368fb885b709dc9054011a7121f749de89030022074c101801b28150046432881f10b25a9c371801103aa0f4c1318021281500469ec8865103e21649c487dd2d4e240cb5486e300220f3416d82e1074e247489a9125156e2ae4829513592060f345248a452815449639786e3103e21943508ab51562414e9cc87b9107524768ab90df04da4502481c8652c850f36432881f10b25a9c37182db27121f749de8389123a5a7cb4c83cd1206080a48ec6390c76502a481c3792b390f368a8913d071644ea16dc865103e0b6c41e43b594c229949cc42dba7121f74432881f10b24f6416d96432d510b6e432881f10b21b8c892832705c24e243ee87d9277a0ed41bc82db08325a8c14a83cc876b219440f88590dc6449419382e127121f743ec93bd00220ed420c83110ece0a543dc83cd874e)))) (q (q (ReplayFast.packedGroup 6 0x39b46f782731d7536e66e68e1297ff057c2cb85990b36162414e82931cd23acc1c6c2731bcd057e1c682af05a6057c306860b1a9218246ab85eb059e0b5c6ad8519030a2d162f380e31bde3aec14582851dc2398c71e438d855e0e34169815f168a0edc2f585e90b32166c1d68dd12df12d16306860b1a920a6c14c828f1bfa39d42778e1301c639b20afc2d3071a0edc157860b0bd617a4307815f05360a6414783ad1bfa39d470b93e7079239e45ff877f09de39b20afc2d3076e0abc30585eb0bd2183c6dc8bff1c025be45ee83ab075a0a54710815f168a0b3c16b8bcf180a0d5438c8eac82bf044c2cd858902c203740af4e2185fa5b32700c3b70bd616642cd8dd19dc60d226dcc2d3076e0abc2cc86090b3616241e48dd126460d241a58cf1069a38041b6836b05f60bf417f8cf516ee4d243e1812319de17ec468942900c636e46794dd187960edc2f585e92df20eb414a8dd105ae32ca6e8c609079632c43058e2119590e3616985eb0bd20edc12c83ad0b32166cb7c838d06920d2c17d8dd11c6e09bc6f24dd184da372e1398dd0871b0abc2f585e9076e09641d6829b0532372c70b838d1d9a182c30682d727ce4adc6a453e78c16183c1e48bff0e32301270bc60b0c1a182467b8cf119da0b5c7108cf29b97381c1398dca9b9b37341398e16a58309040f252b789de385c0718eba9d6f37a475b8eb29ddb0c041d54ec18d2a193a75bc28b1db5390e441883a9be7390c6f28dd1050e37ca701ce031c2d3abe41b83169ce7075c0ea83ae9cb3396473382711d91396613682871ce525e60e589789caf165c2cd81089c7f03c4015878d112d38a60e5802d0cb225e46e4d2c10391371e3068609100a220a6ddc5eb0bd20becb9383aa9b7336e43bd8e591c8e082c6e44db99b7638a471f82191b7136ee72b8dbb041a371a72bc20b044a395a753c9a9080d3a4e0ea82630c8e0092708ce171c2609b47084e87906e5b92726c5990c1a18242c487632e69383e339883e9c17079433986772e41380eb7f8e189c035be41b496dc9bf75b8cb9148e191c207226f0d3e724a525261e183bb1709237e7078ea71dda39647058eeb01e21e34027868705d24abc0f842af91be25246fd8e011bc237ec4a488df07ee0abcb718eb31bf309fc74342af8bd617a46fc82af2d9937866fd89491bc137eeb8e894911be0fdc06b8dcb1c06381c1fc82851c123a646fd42af86023abc1574e019c06381c1ff8e009293237c75b89491bf6372c1428e0692930fdc7268eb712920da476093232dba17ac2cc859b05863a4c771cee306953b3e6e68e11050a385a749c2a505323a4a760c5970b32166c2c48e191bce38e406b827b1d0d252672685eb0bd2252477183aa92933adc72683f70b2e16642cd85892df2252275bc5eb2d9d39362f596cf1c993abe15483ae9c9b237c6fc8e4d053a37ea726c8df1bf239346e5826f052237f2726c8df053a37e2718c78d05d537e66fc8e4d1bf638c413482a91c59393613d826f1c020aa472e4df99b96376c6e882650552375a52aca551bb6379413c8dd094ab3934718827f1c6d237e6fc88df2e3a02ac1fb85eb0bd2166430686090b3605240c3830b05fa0c1c3c9883f07562954b7c836d069607fc44181d30eea1c043b187050c9e3a8e15d8b418042098a52ac5970b32166c2c489499bce3acc1428e3882930edc1a685eb0bd2179c2cb85990c1a182430785892772061c0da80fb06160bf4183811902161e4c41f86f71d460fd41d781d505220a8c155825f04c229541bf88830eda4e2c3b987050d2a094cb0084a30c9e018caf78949168205249ae89731903185c92985fd161d2d06306860f13da284c4f295db14352526305860916222bf458e8b250962143c4a44a55869a182c2cb85990c1a18242cd8387100a21bcb85869514aa18e4385802500c201ec0318b411922320c6478c4318f654446384b418c1a183c6408b4117b232345b0812d11a1320661e8c412a8630ea5a0c60b168232246408c6f2a2231e25a0c6090c1e17ecaf892532b6a25cca138b4094ab179c2cb860d0c12183c2c4870d0c9e10ac52e8a59143a2954520940b095217ecaf895b49d4717a42f58187061620fc18385892772179c2cb85990c1a182419b836d06d2220c3ba876d27161c043b187730e0a1a54b0080e909463f2cb0580150032006c17b82629c9b09ec1428e849bf3237c6fc85eb1da6061c18382851c8d237e72696f72e3a393446f83f71d320a4474eceaf1bf13a662f585e92d9a0c04b744e939bb638c41378e5c9d0305b4a264e7d8a2a5aaa728c66d2e613936b8e972911be02ac1fb85990c1a166c3078de1012a5cbcb9981d10ce63a047288e932e363a6441b96cd1d3a0c0473e93d30f1a081411b93851c9a0fd495b96de9d2719cc2f58e931d46037c01d8e8f03ca02340c39709061a115c74e97191d15394674080ab2e525cbc3398de1012a0fdc2f583ff1ca23b0475180df00763aec0f2808d030e5c2418684571d9e3adcb8cc655099611f4b5f4ea38b321834304858901d25b343b9830d101a220a728ce8107fe237cb94972f0ce607441fb85990c1a166c307971b1d3220dc76797311b865c6402496cd06024f4c7518237270a1e3472883f52daa4ade1c488e5255a4ada740d7291d023782b9ac883106e2032b99d71d2e52) (q (ReplayFast.packedGroup 6 0x1ec23684a7095214b42c39616ac0b032439e8508abdf04749a455c98a86594aae3c52f0c46162c2c785050bea0662ae1c5ff2bcd56de350869f16a556961dc83bd17d946a616383b32351560e1679660876b1f7c1da5303836a4c0a1abc7c706ad20a604e88288173069405c55778b7255da9bdc5af26f553362dc94cc927b16a449e54838b5e520a3fbc5b90fed08060e98200aafb0f04b774d8dad663632a98c5192d69239e33488e6a93717eca4d426584ca581aa5fd60f2c09504e2dc94128a9b16e4a5f40f38a9a03ca233c42708cd451630691448e4f19d439353c78d125aa29a9c5b926a54eee1f293c6833704f40cd43e387c64eeaa56c5a70bf652b278bc1b91e2d07162e381c490db06cc436552f90320ef4a225511904a4e1aa13c2f5262d502eabe92f69cf31c64b38884892330e6c48c891725c6272c73c53e78a12141c238966aa75705bc0d18182a72f184c290897513421d7a280c51508ba13da04fc5f9013e14029b4c1bd250126e625889b88fef1f1c1ac87f6a68b10ac991c11d0ad145d625896b6a28b154421685cd0fa6168a84cc8192d4d3d069a283f907f6423a640c1a502de58b246fc1c103764eac7a08189030a5a240b385f7023a45d4991887310ca3204991886510e606ec0c285f722ea062408e81672d123d049d581c1085610bc9a384e50a1a14dc84c8a31147228f451a8a23147628bc2fd88df10321f0c38c966d12dd4266af793ab21322ad45938b2f2de62cf284cc6390c821b3c28682d3082e0edc84c8eab228a3a7284cd099216609fc7ce532383763d04323802104c63e8c85c8273211945d69d586470c7221e4b0f9174a56f0f740085145a8fe5132892c8731db71ec44204c8199023ade169841699030edc76d8eb7289a4a5c877896f07aa32045569103967253ec54050ef8b6616b45924edb945a28e451d8a3d146a288c4f285fd0a3e16e476d4f4183760b4c7a050df85a610827a0c3d1082d3cae32086390daa37f43684f11885610bc29e84e482ef044c0bb4ee381921412770c42b085a190431c85c30a82128c252808d0da1382629b8e089dbf10ac70b4eb7943627d440c8eb69dbb10ac21784e89db71f0cb274ed98a6e1392767c23f03c93ade5098a0d142227d45008a1b0b6217f428f87c307925732759c5f710793aae509869f13f9166e2cd85f89d3b5a845974dfd8a8638224bfcf111bfa25fc86f821d1e553a66215842d0b9612a2743d12521dd39e60b68e75879239a64238e638b06063a72cc6c904a9395e0dd93ab0312061418593629ca70764481828707993936412883c9c7318342a8842d1b971f7c6e54e2d885e1544714c175104a17e270cc50d1bf23864710ce210a22146c57a4e21961614545784e19885610bcae34e178b824e5a709c81f0c1a3846217855102de17e2705c5fd0a2212c4af695a69c1310ac216808b0b961292700c42f085a56926fecf111e82440c10591449bf310ac21695c29bd3173499b4de784824f4a6e8c5bf0ad137362e68551085a1f5c6e5c1350b45371eae4818e9b8b1ec42e6838127f936ee568843315b136e658b8b0908662caa62fc35f2ce9300605e84c10a092ffe4339530968b14bc0de862691bf169c30a47278aca115a2f4c6b92a5d16662ea85e326d1103e0a48a5482bf05240af8a54868b01e4ac1415f8bd65b3c0af96cc84731cac393864e82bf057c0f0814906020c341a2823903a2103c2f485eb07565cac21585990f265c84374864f0dd210ac0e885970b320a8c15486951ca2561c074841589c21e7a1a2c5eb0bd216642cd83af11be0d14b7c841491bf1664306859b0c1e0fd4208c1f3068d08e6186830102be07840e881490472103e20782630dd25c82207c5990bd21e4c306859b0c1e0084b9086e90c9e07dc1a383f52df23acc6fc8de884730c34b90825f060217a42f583ab2e56166418687932e3a057c0f081d102920abc2cb860d0c121ba415182a907c208e4536864f0d2a1ad435c8e4284731624186933f01f6077c0f081d1055e179c304810b081e1394074870d1ca2023403c878510de009411c8ae115a2550c564440f8c1a182430780df1cae00945778ae1144e56dc56c424983e60fd211cc60d0c12183c6a88d4b180232bcaed8d4e82bf382c01f96cc82931834304860f02be0a5c14e829f02920b5c16982391b760bec183830907ea0c641b6888311bd08e616981491d32057a0a4c15f052205242078e1082933b3c11c815f05223a74743829d02925c94188423982be0a4411c8e590eea3a7211cce3702be0a446e58e2c82bf057c2088eab168a081411c823d049609247298e391db238a46e24b4585ae0abc3058bff18be057c20a82951dba10447558d471dbe371c76c87491689317e62f815f082a0a4c70482951dba13bc76a87771689317e0af8eb688230b5c5ff841102be373476e8dd10e320b3c1578bff02be182c20a8db918bd37465ff815f055e0b3c20a8c651b730a3c6dc8e529b9b0d3475982951cd209d476d96d71c9a3b7a5ffc15f2e1910567598e6904e637a2208c15f17fe10446e684151dbd37360af8e19082310445ff4db9842e082410a8ed91c7239446e24bff82be0abc305860d1a922ffc6dc8291052a382476e84ef059e0b5c5a2cb451c3136e6157860d0c1635243048d5705ae356c28c8db901c6) (ReplayFast.packedGroup 6 0x98aab7c1bf0b764e02924c11d2491553e31b961889b71ba413144d589aa174c26d5249aa9e0fdcba187410fca0de43dd94c52ade1b5c924977788260622bbad25b2ee726fca91554f898e553abb8c58d0b1e0d1abb7c257049e1a3c931574b8d421fe4ba589bcaedb05d441583aca6f31f0c091944e86870f3c1a19378a77f048c9df576b83a20c52bb4c63504c55d9e07c87df13820094bb2c1fd06910cf619e833b0b455d8e1849732aec32e041ac8ca08b1316242fc575f8b5616d46ba575d8f2a57e2badc06301d95d663ca949aaeaf1444b415755825a5ce41ac935f2ce95d4e1ac812d277d5d4643b9748aa8301ec07640bd817a5502ba7c36719c15d3625794c6a4bf21dc92f574b919e4fe2b99d3a92e655d261e8925eab1f235cac7574786b21f1c4b5890d24b60cb43ca82e106255d163e19720ae87029c72bc8771cad5d0623880c30bea1412b9bc1bb031158feb1d883aaa9f1eeca4c52ab8b1a4aaa07cc17101f153261ee95b0a85f1e54357519787925322460c8c11121382e908919704ea490a4e2c3b7132f0b5420e492b834605bc98240b9817250ba053c0a70c0305bc231c1a5030911862888d46872f05bc1b9c1a5030503ce08e963e814f11846a98c05014e0dcc23180f30f2a0e5c2308d53014e118c698954301f606d40c445778af6121a079c5b10bfa34c428d861512e604d426386af1a9a03cc70b446388c2354c60280a706e6044c1b5954e872f24ac6a64373996616c408985fd0c2e25bc94b952319e606d49cf40f38b82045499d8431138a55440b086a506e63192053c4611aa630145c8973719665ce44b7931112964a5c4b885fd0aee356c40f87df277633cc74083b710ba1c3c39e8d470962029c2808d4d298a34c2053c81f0fbe4a5c9dd8cf31d020edc42e873d1a8e1444258816d128a048c2d885fd0c0201d41cb89970f2a1e6441f86f71c161344053855901e6118a4cbc6ad0bfa57e42ad80fd01fe10e423145778f86265cb9d8cf3076e4f12231c94b252e048c2fe860115c62b9c40f87df277633cc0b68e81031a0edc42e870f0e7a351c2588511015a02bca0b80750aee0024231881d12355cde2308b91180a354cb9c897326ba25bc94b85b106b2548c9fc8cf32e6b03ecb3e56018ce25802357c51b08661abc30a52878c1a20ac94383acaba307ccae85499a69216f4a4c57338f3e15ba230c1c108c156ce0e8830e9d6f0f5475b559ba4ea0612230c461169630b42fe85b90c2e25cc9ae959b17ea56cc5f493bd186a1f0c4b793111032211c1db83671d6d5cc6b469729907e58ee2fb8186ab73077c12755b38b72185c4b9896b24b6264c3ca95811869566eacd958517d1566e09383592c751186adc8461177e17f45df85b116e25ccc30b83d312de566c5c14461ab72048c23083d32b6636bc672973906b225cc9ae963bae6a59d2ad9c461104a05d409187c32c7633741ac959107960cb417095b2ac771f0cb9c896f26225cec1db8175104a0eacb1d82fd1d6d56e6ac295b902464ef4b9893bd2e7225bc94b931106ce5cdc3e197292e755cfe2dc814f0ff2018c34b8254ae6f0d9c6938e812e530edc75bc1bb1d6d56e6ac293bd2e5111862308d1f19ba53eca918daf11ae56e4ac044618bfa5ce44b7929708c25cfcac080110f2a0edcb9b573f9a4e548c6724461932e576c651445f8aba03fc07e80751176156c25984b508c2117c3cc8797292d5cf608e87bb29315cee2cc8846ae7317f4b2a573792de25cc94b896b1d02496c651573581f658eab99cbbf178e576c5b857319b5e51ec68f564f8792593ab97d35f2ca95cae37b9524ae532efc5e38b830bfa265ab92c3bf2e470b1c203572182464f3a84acbbd17462d8421982cf21620ffc84a571dadba114ab7dc3bf0776329a5fcd6fb27c62fe2b8dc83f2d1a0c42a21c16d0776510cb8453eb85c2101c9f5832cadff4a5c98896feae330f0c96e85e325f55c369948854a603049c0a69333118e178c9889300ae170ecc96d570982da0eec9da532d87d253d42c9932c938f1f0c1e18407276a24842f189c6adff0f0cb7cd4450bc65132a23c3bd288e54bab7bd21d0c3e482a933c3bb02463a0493392d2addf4a5c98881910bc65112b74c3e126dd585e258845d2c2d5b9639783ef05795b8e882826522dd47668f29179071e4762b6ec11903115b5e21685510b455b3e0b98184ad9b1bf43ad567f8c76190c367967ead6b49fc12b56a9a59a199c71956a1ad42473c3b791d4ad431de43b991cca677385c2e0949f267504be2c7812eacdb03040fe93ec9fdf3fbc2ac8f8aacd73f8426591a4821303042368108a46f10cc3529236acc3075c0e98346ab4b17dc0c25491a35646d42ac9058a7db11b40304f2b81163cac74c53e387765692510c4ab094a2266335845880eb15242ff893880e71f0c9f1400180e6000403a47f38fe615cc3fd46f9826a02241b981628dc30fbc3ef813506e65242213c37d017d057618b830f0f1e0be2099ca1f1442009203ec13300fa05721ccc2c710964fb43ad40538f8616ac3fa87972cf60cc419687c30c0a15242d585ff11321fe43fa84270d02014c32a88190c0a1a840f688e512c61be438884b30dc20e6449c565382ea04740c1562d895e12c45d880c9298f14b4a6356178f86206438c938cac1f0ecc1638400ac0f))) (q (ReplayFast.packedGroup 6 0x1449f981232afe207c1f795150fbe2174387873d133e53661af970a933f0d7c2dc8d1f1a260b1c37e84b10a265b34a6c899b134a267c350894b119e25ac62a84f706d207cc167857f2e7d55fe1af812325625c2c69187c32786271cb168c55058226cc463836903e65cfa9f7c2eb255e25e259ac11d0f792b7e161840895b7084420342e382460144171834d06c20d646318cb1059e01449f98cf103e62b8456e84c72afe207c1f795150fbe215c42e83410e6a1ce4178864f0f722cd441f4699ac260092171c12300a20b8c0ba93f319621a646ab882502ea0fa41d6825f04c255e417993f502be2b8456e85b9098e59f407d811d02320c14b3a8d4b004a49ac46485ff0e1a1ab4af386710cce581c697469987965902171c05115c22b7c56d8add024616e426387e519e25cc4a3d8e811aae235c46c881f2ec225ac9ae890d12a2029c0a6814f01f64fbc65887c72eea504c198832d2e8e1e5434c86a10d3a012c0f682e105c60e1c41f88e5062a07844b186db0e194fbe56e8ae12ec2029c40f83ef0fbe4fbc42e87f90e1e1cf42bf8d450a26505abb0c81f28bb2184a2e9326ae9f17d40c35743818611c42d194c70b9d4c8640f886128b24c8441d573180a233c45708add076e4ac41e293e5103e32c405387df10ba1c3c39e8d450962144c9f794d90dee20fcb8dc7b92df31eac99453ef903e1f7c42e873d1a8a1c3c9f280a715c22b743508c6303e60da41a082f1265207849f747bd8f7a4d229f5c3ab058e4faab69c3e10579590609185b92c5a231ca5a814cac5b4a5c98896f88f6f1edc382883eac4707cc16782b4ac3714b4937496190322584a9751a9977e0fbc16791a8aaff0144abf5613938207e403c80c308e20182af2c1730bf155fea3d8d56aa57023425553ef859e144c25886fd27de53663ab889d133e15fcb11495b92a2256a9f7c6970d3e094c0468d2ea5634ac467883c31a454ac61dd83c91aad49261df8ca0a46f2e3c1dd8b8098df18e432086d08fc7190432587e32dad190e31c86410d9d01460e080508c77044c213445f89521dbc25243798c76190c0e981d10d9e094216cc08b2c810146924805108be31bc43c81bf2702170c3a087e500a656dc9f7405386f20b640294ee98d3e102a646d3111095321e021952a98df0b4c9b4845f0e8206fc26387e5270221e4029971d0b1a189c20e8b45069a0de41ee850d076e1b5ca6c8c6f0a9217fc91b8c870d420b148e74c878c0e31346368c8718ed31be3f287410dae16e46468d7b19fa31bc350840a991b048c34f8ee925623232a6cd581103e1ee4a03c83d275f546c42a52b1824616e430387c30816586cab34c8d8d3e16e46468d9d00d253641ea95e4a46f1a7ca0351d9886643226b7d28f08ba4ac222fc2d308be35ba7bcc43316fd35be26387e527624da45dc8b9f10f2014c209837916ba1b5c91b4c8782da20642588961288917960348f7888bf014c1bc834d024616e40df8607098e1f949d893690dae21e41ee8b450826584c22f87c306ce179464392371a0233046b7816d1032508c2588075139517963038c5719123214639816d103215242ff84b108ba22ec2f24c879a3635dc352840a88bf1f9436b8c951b0a48dc6d54413a1b21142206c819079251144e589cd0d5a117a029c1bf10f21082028d24907ee5d0cafd8051069a0de40298b5b07ba1a845c0840b256e2f0a205c7c310320f24a15405385a6014a1eec175104a59cc209840b2afe4d5a029c1bb2ce649240288379069a57ec1fb974307ba1f0c0298c550d421fe41b3896b2b1e3282029c7c302460de41a68819079251144e589cd13a225ac48687f90d42321c029836718850f7602892492bf60fdcba183dd00224ebc69143dd86f21f9420683dd19221a846488741098e1bf416291d8a75f4ebc0b681bb02460de41a6801119221a841b395e119c21fe44d992971216065419880ab03ce0ad415e86ef2ef54ebe1db83c500225d3a8ecd1cf2d5247528cfc6350c7a1b428bdc6fd0ebd01461698050976f53ec5b740518376105c1e88051249206ec21088651786105c1db8bb70bfe57ec3038b8102da2064a2289cb0d5a01d4b168b9d1b4f533caf34d19ab220f2c1964b378fea26cc94b931129c2513259ac1f3068220dc59a83012e6219cca8d82b6966b5b4c333870d0dd2582a028c1bb082e0f4492483f72e8606ec2108865082e0edc68c87951d6e0144ad2883e871f1bf48ec40518f2a1d04afd84c71066553c324977f01f62adcb8d83110ce61c349e986db0dc60814028976119424c046914051abc2048cafd8da70a921e643cb93cf02da578459a8b3719c20d6402893af23460e3c8cf405186b2048c303917b0e96504cab389b30d0a4a5c485891b032a0cc4476805103d945ee8bd826723cd5dfe0c183132efb05c417c4da7abc2369c66a8819288a0d644e6896b121a504c9be83310d2e1a846ba81e7190e0e7e0468254839f07340e7839ea75f5df48b34d19a49206ec21088652bf63adcaf08d190bfe5dfcbb093aeaeff17fcaf08123279e57846708359275f4ebca67c0fb031134666d38d19299e3352bbec6e92ef75b3c1315053a0a60c42ab7c2632c154926bbc92490f2a55bc209883b0bee5402bbcc11d0311192631d86490e1955be26392490f2a526608e9498a49355bc924561982e6) (q (ReplayFast.packedGroup 6 0x1a7c4a684b108ba504444e494d898e2ebc219971d2199250e5d98bb9096211742ff843309ee26e44a686f70d5a540c41c4073a6d210344a1807317462e643e183c30a261c6442589cf13a6254449494170b0251ec5bc94952e4501ce2068943037a4da434f851d29b601cc28e869f0b6a32441ae9095212e2df45bf845d251e10cca0750978a3a1a7c2da96172a5e51ec5d789cd0b0210ccbc15095898e5c7484a4da7858e5b32039d39f01f601cc1a993f316d62db422e893c80e7147434f85b51b4e26d45d782c700e5324634f85b51922369e28e85b5177a533c4da4c918f86102c9be92dd16f9250e9468bb3178e250c94b93112a5e4e445c193f316e1250e9469369173e143c25885b5037a250c4ab94db177217fc21995e709a2156c07d86f70f2a54ea4b0c1f304a5251e3ca87f08a5f431c2068da7037a14bc311858b168a218c4a3936919220eec4b090bd0192142414f82c7212d25864b08c91898e2de45bf869f0a3a3242a4ac3531dc74fcc5b3496182da181c28e8b9b174615242ff8961095e3b8a6d3c1bd0a5e188c2c58b4510c64da44a39353251a2e7c5dc8bc70bfe10cc3e183c31b4e2e0c9cf80fb0aba255c988884b0e1e52526d3d28d26d22e7c4a38bb90bfe2d144318bc7037a4d4ca9789cb0d5a369ab13c05105c610342639369037a4a345c38b910d3e1474b138b8b128e14bc6488b8cac4f4da45c3928d1722147434f81bd09621174bc48b95103e218c9bf86fd0b1a589c44e5789a6d22e1c22e84b10a3a1a7c38c86fd11395e1e07d8316a50b4a143fa528790564a1c1d697858de61312bc1c93f090d32462198c90928f06f44a357818d3e504abbfc86b2b5f0fa4ad752bd885a4af2bbdd6ff037a4e3ab51d25b2b1d590623d88baac2720941d682610e1926d62ff869f2bce24f4356857f136a4df2206d0c7081957869f98ca8ab634fcc657548b98c24fae1b481f32dd1431e0ba90a5837a0612573c369110d103620690c726d24fac8528863103e20ec41e866f15cd51c6a6b8c9895cf1d042638ae6a14b4fac1af8123098e06f4a6d971d214a0b1c4e350a58e82062c3f28d051a3a1a7c21990c9214a1b5c1b483f52df642ea9f5d36927d54fbe38083b5264d4fae1af818b098e06f49468d0129b65c7468d8433219a42944318d2707864f0c85d8c5706d20fd2863d4d9081935be3ca9774881b048c303840d251a33cca6d8cef0a9216e42639369037a431c6748cf70d3e147421987c3192214bc6b78ceca5bb26cc4a5928e881b431c2064ad3903e351c5698ad528b9431e431881f10761ee441e84c725b91036a6d8123098e4da40de928d2e3a1034a3d8d511a6a10cc34f851d218e14bc6a4845d299e24f29d7cac9158a584c69852dd87362b9e4c6858d275d2b8e94b9470881b2b8c5738d5b1a9a103469852cf915a228a946c875270548de92d8923080d46a63ef83ef10b933563ef83ef2b611fee3fd92cf25a52cde1af85b90f860f0c59b4c91a18e4a34867440d886617fc2a4816d024616e430387c308192aae3ef8854954f14bcb22499f8d961e024a3c52f25350e6e435938285c70b8c0288b8f07364fcc5b7812d077e0d4c3e3882502ea282c5068947178651741f493eb177d251e1718051171e0e6c9f98b6f025a0d4c3e3882502ea282c5068d192b1e271c170896b05820b0c16383ab075e2d6c5df825f0552061c08e8119021657ec01287f500f21e549e680e90ee649aa492c7c706a61fd2467c6670d9d232616486a128850e6e1718b8102da014491b8b8f07660e6c5b78353025a4b721cdc2e300a22e3c5c0923707362834505881f28ba23241ae91a916b523261cd87df00a20b8c5c78b81246e2834505881f28ba2efc163960f124a26841f7885d0e1e1cf4b66851317610e6e02882e3171e2e045e1952f13a624a44e892e3139a24344e5891710321f0c0b6923703160ecc1ce825907362dbc1fa8353025a0cc4200819503ce0b0405582b487370b8c5c08051171e2f0ca9789cb02da245c40c923707660e7412c839b05c2274c49489d125c61f0c5058a0d12b24edc1d4840502420d341ae80ab05820b1c5ad8bbf03e65a8c1a382b90fb71f6c11c44d98ec60ae2171c2e3055e2a9c41281750712267c1af812309b20fa41d582e111921f1c1df832d121e233ca5a8c5e9193131c1f4882502ea0eb412f826107560bcc9fa8e731c5a16e4b3e80fb023a0464182967519aa009493588c90bfe1c3435686670ce2579cb038cbe89b3048caf08aab128e522c26c925b2b1e0b1c6d74947955657841af8123138e101c670925b1245136655595e106be048ca45925b11ae248c4a3958f289a100c2eb85e104fe0a0416184d909ae324421893ef2c2236029f7c47d08fe533292dc35f12d64d74486941324b6317c969832d06621e3407893eea9172aac1af964119c12aae1e183bf19c12a9e171899f24920d7c02893012e6249241af81230b72181ca6c8ca115562a9c68f87c7058e4ed4203816b1242248c94b890b12d64d740c983310ff24df462f92d300920864794948aae7f25e402592d0ae63207c2dc8861264e20ec3df87950fea26cc94b8e81155a2aa4bb0524987764922980c35f024616e495895e12e163284691962d1a32564498089b3118e03c419887f50ff24b4c3c693eeac27516c990499f85c6) (ReplayFast.packedGroup 6 0x59cc9408b79250227ec4fe861100a24a34a6d959b172e2e7c9a9961f2b06218c5a995b708162e8aa38d67315ee4a04a38835f0b720614c058188a8e30eec1df83c328e23412abfc6cb11052bdeb398af6a94f0844b765301858e0b0c6474af7a94e2bdc9808a0b141a0144acd8ba900f6030429b80e6a6030d7c09198032fda5cc4abf9300ae630d7cb989806afdb5fb49da580b81f660260b39602b00f0b1cc02d70b1a3d600e1dd9249155a2aa4c00d7eb2b35529eb3994a6afff0fe41fe9090affb1464aa057fb924e26a499e812d24a62db2badd79d12de048494b8958a94f2bdcbad94a6aff34a5c46e896f13a6494ca978bbcab930b74ae4559badba566abfbc18f2fdb059c0c2572583f24fb2b2bc1f30e6a0d0412a82f12b0d550635082c90eb9529e2d897792fda55041ae94a712de494c30b8b590bfa02341679657174d529e4a4929726225c940b6952f0322529c5b05725970a2d3cb7794a78156529aaa0d7ed2ef216c4aa092530c362ef45bf850d0f860ea4a2380ab058203aaaa0c94912f624a420183b3129225ec4948407058225bc4fa8b8513e20624b9296ef2d9e042c08c85430156550401257f1a6224a5c4ac8b85078651142f1818eafdb5de4bf6834d06a60d74bf8929712de494c5bf8b6d16b20eec1f782cf2feb3d0485757f186ba0d4c1a6881f2fe205b41dd89590322048405597f32522529e04694a6afe71f7c1f791a9215e0d2414d8f40afe327d44f8818916c62d3cb67811913825e72bf7c81f07e214babf6d7790b624e94bf692530c362ee42868519175e58162349604afdb4e944bd89292e4a0eecbd8572592f624a44fa8b8313e25b3c0c4810b0232009403d966d2e4a2d8abf5c07b2cdb04fcb3656358a3217ec2d8812312e64d740a793f912de252ca9396350afe013405694291e510e9e0eb81d5074d5d6e57b96732eb55fa664f978b1a215f963dd883ead9b46a416396ccaeb75e3c1af85b12ef25364bad97eb1a395d6ebbc975b0b625f94929861b1a36143428c81851a2217d439e9554afcb0d7c2d897e8ad9b1c3cb66575b8a865e3c1af85b1274a5c2cb07d7791a3a494c4b78973252e4d749fc80fb0306059c16b975aa74b218440f883b215a42e441e8309274a1c0483d817304c609b48464af795ee2e741af970b2ce633fa6bac3b70776217439e97ce95ef2bdc6ba97e5173e59cc5bc816d07765de45cd85fb24a656344d1896f17464a5c4ac952302422d9cb07834d2f3a2d4ab13d62727f15f96b39835f2fca5fae92997e992e64d74a6793f8afcb0d7cbbc970b19f92bde6ba8af72fca01446b197e7af9a4e2abf2d25312de4a5c2fd97e52fce5f9441289fb13fa51745d195db1dc55f9e5bc95232b1a2d9ca8a8ba2afcb494c4b9935d12de4a5c091835f2f1e4fe44ac80fb273e5f8e54c8a952ec234129efc861103e4f7abadc1232eb535d62d885b917392bdebbc8b9b1aea2be457b978f2ec235ea5a9c35d06be2d4abf0c29d10b954de0649536afbf59140be57dd88ba143c24457db8156149abecc0491e515f5e0288d3cafab16742c686cb2a555f4e29e814d029e03ec031818101de17d43ba84e6af0332acbc08d3cafa31f9436b90d30d3e1a9463257cfaf9e148428a8d14af9f33ec28c8d00af9b17d40c257cbacba0392be4c5f524ea113c27256b5811a1b2cb0882dd2d6952a60a5818d00c652a2be3c07b27d95f16654952319d15f0e0918ceb28f63502be0c3692f3926d628e89b4aa7316d4a9c57bf8b725bfc9c757bdabfa5112299c53326ca14ec0c285bb01de17d4041953daa7a1392bddc631134d5ee63d092a10d515ede2948c00af6b25aca068958adcb07ccb7257b3ab8a4fe2ad1d5a31d015ec61d98402af5f14f427552af85d64abc0f6469b8d36525abadc18d029e02acbad57ad993e4b54bd38c98af570b1c20257a9858e4e5abd3c52128f95e9607d95de8ff70d7c03486a50ff55e8e0558190aecf0fbcbb357a192465c8a4adc43312b6551246dc8db031d55162879544af3f4ca48d4579d83e61f7c1f78348af1f16c41e187c302465bfc2cc955392de5e3c0b253ada606170408a8e1702e605c42278025275a554abcdc4430b7a4af403d84a4af335e646b286a518f95e66350869f18d55e5e1f49578af2b0d7cb01579386be4b6abc8c1750bf15416a828972921f1f1c096890e8deb12f413086f4921f0cb4487933d25c65e424dec925136626f494b933d2f234964bc7c5d70c2d578e2d895e2af1b092c36b54f38aea53cabc5c73d23511e1e2a18786af130edc20357838b620d4caea571387965c4a4adc95b0bfd5be60dc93a2ac4f03ec9cf55e790c63c5aa9dc1b92741540e37b883e8bff16ac2ff855aa92b553c17c5443903e46a2943d2870bf150461f081f305a20af2a07c96b2b1d0f963ef83e52ab54b7616486a106ba510a648c67108a101f62e581b5022a573c03e8e170856324296cc2c3080102fe08980bea12f0b24a045095aa5e4b64b074c91a4ea4c0a028c051137306d49d1494d826a0dac0b049438f721eac327452f903e27ac4f6945c85c71bdc93540738b6a17fc219855b0fde121a028c05105c6589c2978072913b223c4574073881a4da40de928d00e6207c431937f2d16189c2c685a50a1a2154387889d13f627f440f883b107a19bcb7c489d9286))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc030490981da02fc11789fb0fca2424441861108ea5de4b6e8051136a2bdc5abc53b030a17d4a9e4af78b6a2eb45bd8ee9175526d63088f0d136a0b3c29949b580a25c2c6874909831642b41b497ec91df14842da947c884f249c99e96aa875311d464a93f907764d74be789732d5503b611782cf01d90c2e290861a81db02fc07697ff069a5fd41f483a92ffe0d34bfa88530fca27ec23a822f06f20d7c1a9830b084e27b4b67959b018207d415c928b0c7a098a185d7ff069a0fbcbfa405f830a05cc2f896dd00be566a076c0bf045e27ec18596730b6a03b40c480fb12121f1c1df89b50a6606140b3933324b223bc5df49b58f8e01442da89b517562decbb9937c936b014440f9603277e05b43ca8d0b1367218c41d4909921214cc0c28b6f24926022484c05107f72da4b858c9a861727ec2da830b077e243c170979713f616d418583bf0f8e521cbbc83fb299e32521fdcb832b262ee2185d6732dba08bc4fd85b508ea1f9407684272cfe062418580fb211e42841fd8185192a03944f695830135109e0318079084e566c4f6926714c9109e4f5926714c10c2e4fd822f01da207c0c480fb06160c1c41f8427030a1c0c0b9956e884f5de42da8427192a2dc45b689b516d1109ebbc83bb193e328c64d85fb0d3e0b1c37e939681db0da485083ef1e8102fe1178427069a02fc313822f05ba109c1a9835f2fde0d34bff83a901da283450581f9ab06566a076d673045e0b74bfa977903160fd4076807903f22424acd89f52de62822484ca072de627c20fcca171436566a076c1f90f8603b21d4d09d07fe42e2076c2dd03e60954127877903a203b405580c1075227d4acd41f9aef20b745c28a17143605b4bfc959b032207e4055825501da0ecc3bc90b8884f24249d0822f1212022416e818b06fa109c856908f10c22bdc85183f5026a1be40f9858d04aa4e141274909ace62d5c484862713f616d40c596fb07ea43144d98c591702048cb7f947b118e0144be98d0a97032edc5c04f0d824647640b397be98b3348cb858bc293672d5c4d9978f2bb62d8cbbc958d0bf62db24d9cb571212062c1fa822f13f65bec85782dd2126428c86289b318b242f43b98281218126ce86286270b6a583c85f877913653c2e4b796aa992b580c9fc85d72e5d2d5e11782dd16ad316616e909308ea11f424190bb1e16020c121955d20ea09f48604b5786d2423c850827f1f2d2bde1fd90a093675c2c83b4909845e0b744fd8475103e2184856909d261a4e94a888413217243344d990d309023c3c121890893670914484c27920f523be4df937c91a70eecb6d40738a3601ca466c795107e17cc9c547fb88ba5aac4b7894b2a4d1f064b78973252e25aca06818e8a4f5584493448b8f8650aa117d3a3045d0fc62908af72d550b9e1db9574845f27ec64a83f1045e0b9c5b087c308ea189c5ae95b70fca1b5c308805116aa4d9429d858b2ce6433c5a7851707524ce45ab42e78fca27ec23a8c950c4e1b5c1ae86a5214e0e1c11783f127e60d7435285b5129206140b388d2845f08bc64a862707e227ecb39835f024631643e196ff28f626cc9be8c56845f0d7c09189fb08ea1f9464a86270dae0fc42da86a5278601a4a2787fb214e499c0a794cd0afe1f143e08387119a23bc4a0848d0916198478684750a4e0bb484f82e71212224c40888e90f4215641619051045e3f2c02381f08a4f1434311858b0c4e349c55e8ac10a3a145cacd8d0f1a2e030429351d986be048c2da86070f865bfc1e181651366231ca2685db0ff24b4cb2088d6992b0fc44fd84750fca476444186d721a61a7c3528c95191e5e3c5ae51d987e247641ae835f25222d845ad97792fe62d628ecc3f113f64764bda8b6116b65de4aed8b59169a5fce2fd958d27e62d3abdac5b50d4a59ccb07d7792b5a2f0c2058b80ab5b583c3e1840b0ff256b45bf560f977a2e1492997f92f6a25ca8ecc3f113f64764b39812318b25e3ca3d8c5498b35c2c62c51d9824616d435293c300d2513c933814f0afe23344a0848d0a1a59cc83bd60f1a450fc64fd83f10c4e218cb0f886308ea1f9436b90d308ea1a7c3529799081a2d7202fc81f0c1a1f7c4e085a300be11cc7bc830506160d1a7bcd4e513cf498441f43f1ace6207c1f8834d06ba0d7c94889e713d22d3cacd83bb027e5fca1f8c9fb07e211d43f286d71ef241dc5ad970b18a941de35290769ef35b74bbc84750fca1b5c40f98132a7e114c7bc98112e162d745ac8b552b6e4762c08c4750fca1b5c62b98110d3e4322c08cc530866313a7bcc4750fca1b5c3528f7900d25334c08553f8a5254fa7bcc6a508ea114c8648f7911922ee42198baa9ef33de45bd581388ea1f9436b90770d3e1a946448b5d18ae3214091816d077614546e35077a14e42cc0c48f9d060e0a1483b5811919601a42fd92672e610fc63f283f1301f0d741af929113ce27a43ef932087e3218440f90ad07e20e1ac06c8612159602e0349266b00f42e41ff82cf21395ef62d88921124e4c4499e97bc86af17ec1ab434b83ae074c1a5580381ca03bc055850d09f15fb61fa90c52df70f0cb7d57318b62314cbf48d1b193e14648d4861b0e1e2bde57b8974a8e30eec1e18d0493f74e8c4fd4af793425502469c2c311a5189e43a85450c4d27eea3889fb15ed4d4e0288b9693f7) (q (ReplayFast.packedGroup 6 0x4da429d93651ab633cc698929b0b161f0c0b683c910323534a228549139a274445d92e308ba0654bed8d4693071f94bf3891c818707e402f90a7017e3ba484097792dba57ec4c189f913ee2e545c48b8d2b3617f42a480c316ee20949cf94b301f65844aa18b86a14f02fc8534983adba5de405f908105ba45ec04696112b921b2c2a1927f1e1a260c129517b817e3ba42dc81232ef245ec924939f01f603b49f983592b62550c65552499dd2048cbe190c123b3533caa1517b817e34d485f95db2bc143066a8947b19dd42fe69a947b19d142f637b8ae7a8361d5a3f5cf1115d1184e28a8d4683f3017c05f87eb217a184c05f97792dba24e45738ae115ba07e2573c1230c26062407d97792dba24e4afd818502e205cc2fa8167017e2b9c29b808d09ca039c21580ab031a235c94b935d12de4fe430d925306b2146456b8caf0d32350a573c1230c26062407d97792dba24e4afd81850bea059ca9e850d0c3625bc4b9929726ba52a2309c81f017e184c308886326fe014441d858d15a22b343dc87ab2e19184ebbc80bf1dd2184c1a68ae717122b445668d3902460d64acd9253195625bc94b90be95cf184c05f8ee92ef257ec28f968312de25c494b86ad15ce42f64fc89f703f12b9e1a6860d06b22b9c83d9583217942fe3ef95192fed42f609196dd2b3600840118e2d152229b40b68e81031a0edc05590ad859e07cc74982b4a0f7075c0e8830f062203ecbae4ae7aef22b6456b8caf2b3604fcbce4613aef2207cb6e94b30c262b9c34b80bf1dd25de4afd8b8113f227dcacd8fa3811a592c0844f0d8ce211625c0d77920f52b9e05f8ee92ef257ec7868b8915a22b3469c959b24a625bc4b9929712d62e043fc9413076e1efc5738caa9e1b184c04680bf1dd25de4afd881f0a3e5a0c4b7897312ea4a5c4b589a10fe61fe43ca87bf0f8e20fc37b87570e1e21741db8b8113f227dc5b2966d2b352e06a2680ed02ce4c22309cb810d3e184a5c0c0bf1dd25de4afd8b81170d184e05f8ee92ef257ec7868b891a7234a42fd85210c26521c07689730afe25ac49f94550fe53c36bbc881f017e147cb41897312ea25ac49f89a10fe61fe43ca87bf0afe1f1c41f86f70eae1c3c42e83ef19524fc465747eb80be02fc3f597e715ca2ba40fc47ebaef23c34afd881f00be02fc3038ee921020b744308f971f4620f4569834d2d6a4ebc22e85151cfa25bc4b889730d5a24fc85687eb215e1524039895d02462e22857c81f15b22b5ca2e50ad927e25ac40f886110761e5441e848d2aa21fc40318dbb0f7e4c84b428854a103029c69e4fa3817e3c3477497792bf65b7440f805f10c2516441d883d08b21e54b0893af1f2e2b4c28a8e7d12e625ac3fa87bf10aa1d948684f9790c2207ca0c4b5782ea39ca02fcb572dba5de43a080bf00be18449b48051127234a47cb88632fa13e5e6a08d2918ba4de45c4405faef202fc3f295fb00be0e1c7e5818901f63e5c77480ed06ad3e5e8509673030a3e5c0b9827305164204854870304c50d5e5a88b6506ae2e3202fc7410fca017c48ec883217206140c48fa30bee20ec186891c80bf02fc856805f171e0d84631405fa15a1f7c9dd97792bf602fc3f290af13f227dc5a88b8d0d4217ec929897112ea1ab44d090bd171206140c485f501f6017c2ae85cf08623b6285ec51f21770b148bd50af869a5b74bbc80bf06c231845268a4b1896494cb67959b138225bc94b8e81076e5d92856d779017e1f948568ae115ba3ba4acd818900be5fac2e750ad8fbe4eec40f97792bf602fc85689f913ee2d445c68b770d4217ec929816d0f8250a44b78973076e15fc4a5896b10ba1fcc387873d0e721e545c58f790a32505c5c450adaef257ec05f8123215a06140c4816701f64fe4463935d252e25cc0c6861b0616494c05585191a5a49c46a150adaef257ec83dc0bf1703533c0764b57817e2d5c7e587e5070e2e0405f967320f5429e30886272fad427eafd8ee901da424e5ca95db16c903b69fc935d12e603b49298d38a0f7062c1fa90a320ef5c4cb758cb696af2e0405f8b571722356c09187c3279e59cc6794b57aef202fc31397e72bf63ba45ab8b95171217f4ac693f316ed2d5e05f8ee92ef22d5c1b0905118c231a49e29253076e58b44b74b57817e3ba45ab939f20eb4f1407d83b719292d5e09180bf1dd25f0c2fe973912e64d740a7806316ae51ec5768aef18d2566c465966d1a692d5e05f8a91151e312cacd88cb2cda33a249cd36916ad030e3e1860702da0f2440c95cd288a146c5c3851113962e2c49c80c32e994146091836118d251ec6254b81817e2e047e587e5070e3c34c0680bf1722354c659967319e6062407d93509f9726045a8835918713ba60288d3a97031f7c78680bf18b23ba40918b812a2a3194bbc806906c223446a64b81817e54545c04f0d817e184431388632c3e5f5a774cae115ba4c846a94c5993f227dc9908b90976f14448684b8195ca2ba4c008d3095ef10cc58849fb83e65b4a41cd2e9119e498c41c490986a60d7c5b7422faf6e1a6205fc22f0c7602fa299c7c32c5d0926020872681db5ce402840bface603b405f824912110de61d997aa84930d7c4a48353069a08bc4fd84750fca062cc0388830c220144b6e82cf0a660de4bfa8a0116d20924b67959b138201e4060928b136b) (ReplayFast.packedGroup 6 0x548c92c819306621fe40b4804f05861a0c957469d836a0804aed87c7025a23340dd85b10c0e1a7407d811d194e3ba41ab8b8d13ee27e45ca85490bf6494c4b78971252e257435695230abe15745bb87950862509c93593470e062e2c22e8b870a6e0234ac384a69dd3576c3e385b106b24fe4a43935d12e6494c30d8d511a5a143428c96051a85329e2d88b911a9a0d64bd9469dacfa329c34e8ee9171a564c5bb4ee98f8e16c41ac94871dd2494c30d8ad915ae34b428685191a86061c9a384bb08d230040b884472c8a0092774c7c706b2521cb3e812d0b62181c4b78973252e25ac9ae95232f8a3c3ca09854d18962a445478cef0a6e1a5c0318549094e2574223845b254e12ac2c781088d3b16c496a869d16ee2e1ca918e3fa63a0c2a34ec5570f8e04b41ac947d19d25f14bba83c526a2235c4b5935d121a504c2a6832d0d3a38fa653c7c7025a16c47748b9119e6235c94b83592eea0f144b5935d121a25bc9a887f90caa153419689eba4a638fa1dac4eb09ce1594a894201836a23340dd83b501f60464085811d194e4f7c98689732a6e4d7462f89eb16c627b4100530d8b62494c30d830b16da143428c8cbd2f1e3344b028cda8403329c9ef85b10fca18444b8897312ea1ab49ae89a118be2db416385fb0abe15743ca843124d64d5c9a386f70e161c0c4418b6b261a4e64a13851916ce49843ad875f0a6e11ac38786972982080434a4c5f8246317a9efcb7119ae048cae28c5e994f131c2d88cb316ca32bc2fd925312de25c44b986ad26ba157c2ae8477086214649a38cac876b06d446685b12cfa54449ef83b524a60c2c65394c516da536464f4ca7993253645b343b5919a06d4b3e951127be061c2fb81670b6225bc4b88973252e1ab4a9b8b6314ca5494bc7944d058e155c65394af107e1bdc3858703076a1c3c39e959d0a323272a9bc97b125235baa92c5b116c60d7cbd653dfa7be2dc4bc98ca2aa2306ec46685b119665444929830b195e53146545511837659f464b81b516ca048ca3d8cb714d229b44668cb3030e05cc2fb81670b6225bc4b88975252e1ab44d0944d031a0edc0559511195e17ec9a6883f0dee1c2c381939904c62174387873d195a14643ad82c1058a52fc15a8c3903be07d49535511a98a4ee43dd8ca90b1a20fc34f85212c422172a82c5f32a49532e1bc85fb13450ed61db83bb076a21722adc5fb0ab552be1dd8a61193e17ec9a653df8766328a9a6c81f0f2a1eac3dc855b265210c4a158703106e532a6b7c3bb06f123362d887091ade4d3446689bca69b35bc0da938b0be617d439387092a02260c41f81872df61e5407d93df194e2dd41af934ca7bf5e3c4ca8b6c8e4f4e2c25f85f50be61c2429e84eb1e2259f441f80410e4e39cc0858305004a0ebc1d5807b05520b5c0744d6f83764f7caed81b5271617cca578709130620fc5ca8d6f19ed52be3e387092cfa260c41f80fb172a1e54ba953df8e1206ec2d88a6d14d206d429e938b16ca13ac2f984bd024652bc64b947b196e4f7c9938675273152beb3e883f01f615943ca94af195d539e99e861aa9bf16f425153c98c164f22a66ca9d15365172a3ec5b10d3e0c2c29089732f4a51f2a54cb6d2bb62ef2a4cc7bb29310bbe07d82ef2ba151565bf919717792d86b658b60a89f4a5cb168e81194d50ae2fa84e883f710aca1581fb287d50ae2158f7903f707ec94f541b8b3a0182a0cc0fb2b56157223bc7990a92048c2d8860727f2052ca5683610fd200bc4ae8477009a5af421e540f83fe0af24b2c92f130d1f164e0834889e30d84a1444b7815e02b43cb87990a924d74091860709e212dc45d87c50fd225949fc80fd01fe225207cc10b01f1503625d85252aa90ade3ef81f3057a20a415b53bf869a4fe297fc64f24f24bfa1ecc7df07b2216a9d7c11d2cf94e9641d87952737156c2af843101f64e16ba784e4a6fb0474b1d9386a6f311a4a9b53658d66129a99cc5b106c25d2a85dc6a121754cce28a950501e9184e29086129edb3db4895820b22c14c8616797caa61b1a7c9cb49b78b6a35346a1869f08ba121c21889b70e1e1c64a218d50a5d31464695529baaea34aa93fc70f057149263038cb727363522230c51f08c1122e40c848aa2f71a5c3ab50a782fa537c0124f0f8d425052774ccb32a4633ca713c7bf0b0615fc3e3818f19560edc42e870f0e7a549c6564e25a746005a5c0c81f15922b14a2e4947928e20ea4c1c81f10c24c3249cccef078a32ba48ec85d03f31ce47bc41959a9251ec67640c3811a0da416783ef2cae46a202fc537011a159c22187a9094e1aeca739586802f017c0fc80c3002e0654205c53b25365b7449c41958e821f9448e4017817e005c5ca8b890f8601442fe851f0b62593cb398b76802f02fc0ca9369081a34a46a080bf0d3e005c675874127e65e04a078caa802f1f0c05f8acd15a216e4091860708160f2440c8359288a5de4b6e96cf2b3632ac4e68d39002e1a642a496771a6d06563a087e51106389471394f5017e3ba4be1851f0fca1d0444185b902465de48bd8b8121820234787814729361e543f7883b1082434c41181dc818707e402f80bf018659cc0ca8b9517222ddc31382dd0a7a4e2c1e48819171e03bc07584af0976511404680ab1716273c5c389512d6d0656b3980bf0c0e048c2dc89830c4e))) (q (ReplayFast.packedGroup 6 0x1e54af98bbd0f860f0c42587f10e1e1a5c4e1456382ea061c08d810d076a153c41293571ce61ea42b2856309ca53042f3842f004a270493087e108e6168a0cacb8b02460652572cb87024642fa4dec69f0ead26de5769197151d2476625919718d1138e384853509c51d666a8919719dd1bbe29e870909d6092441f418f836a063a0fcc81f269a07e48d44477907e1e542ad422f83fa5ba20fdc1d72b65063e10080f9037616c4117818f03f6494c30d830b15ae2b64696850d0a32350c9a384bb08d259146008447004907ee0dd8201045e063c2d8896f12e225cc4ba93110d5a25ac49f935d134207ec8cb87590d3e148423b8b95171a17ec40f86ef01f6157c3ca891c8ddf06ec4b7931103f6465c100822f031e25c4356897312d624fc9ae897513421d6423b8b95103e2e342fd85210d3e05b42d881870dde15ec2438431217a50aa377c81f0fbe27e44fb83b715ca217223bc52108ea4c448cb816d12964a5c3a084c7024650cc740818d076e02ac37780fb023254fc4db85b10bf611da377c5210d3e0e243a085b10dde1f7c40f818710ba17d438787570dee139c274883f0a5210c43ca855b136d1bbe63481f32c460b3c0c382bd0dde58623acc96f262207ec8cb8975134225c435681bb040208bc0c780f90b621d644fb89f9172a2e1c5c6881f0a6e17ec9cd8795107e1bdc4de8119283212fc25d84df004a2e2c03d8519094e1a5c57349bd8a6e27e44fb81870bea1394223890fafd64a9a3acc96f03f605b41c48975134225cc9ae89710d5a4a5c0dd8201045e063c2d881231d0206341db80ab121e03ec9fc814b069a0d8403189bd0fbe207c42e870f194e574c16090c10bf6157c3ca87ef107e1bdc3ac50c195ae2b640618c60994f0edc0918c5b059e0bba4dec123217e414416795d2921f1f940dd8201045e1d044b7931103f6465c94b8e81076e0e244b886ad031e16c40c385f50bee243c3ef885d10ae26f42fd8ca70a6e4e6c272879508561ef46a6c1d72ed5329e2fb83b70fbe21745648ac515cb1ce49a68f78937b2b5c56c8d2d0a6e1ce427388371ef1243e09185b10fca430485f8aed15de1ef20fdc97326ba25ac4b886ad12de06ec100822f031e131c2d8890f08ea1a7c29081fb19de2ddc2fd9433189626f407d847788ee157a4dec369151e2a444ba89a112e625ac4b792970e8216c43f28611030e059c2fb965b289a0edc4a38cf70fbe2174443870f254e56543ae81df05825dba4a3c7e510861f0c4418946921f25cc9ae89710d5a25bc0dd8201045e063c3a084c70b621f940fd8cef19d22a445478b770bf614dc9cd87bd01f6506423b84bb0a3233b23dec9710d5a17ec29b939b0f2a048c4b792970c22061c0b385f50bee05cca26818d09ca4e947bc83b70156111c44187dd10ba4a9c4e086912f8d07ee4b886ad031e1d042d887e50c224eecb3e888301f6243c2fd952d0abd063e2d8811d25aa063c30d830b0a1a14645648ac52a025f24ba08d2a831f04742d8896f12e625d494b931112d624fc4d0818f232e1ef434f85212f4e52141a6858d0b1e07ec5ca881f0f76247685e883e83f7598408e8e81076e0d243dd856f062e11340fd47bd823a4b5469a8ac9170e2b143ef8e81076e1eec40f891c831f25cc9ae893f12d625bc94b811d25aa4ebc2d88ce915222a3c5bb869f0a425e9ca198123290a0d34625858d0f7654042b785f7291e063a34ec0c90a521a0625d8506845f06ec10085b1045e1a0430b92530bae17546a68b8d024642bc8608d51278a1f0c1db81648d0306ec100822f0fca25bc4b99297262225ac9ae869d08ea1ef41c4816d232e1a045c88d5b02463a04a19818d076e3194055836903e6588c16782bd0dde098c94e8739001a54f406f928a8d0314f434047bd92e64d744b5822f0f7a2e44679943327d631923dec9710d5a1ef234ec9710d5a25bc98881bb040208bc3f585b1137a0e248cb869d0a6e1a045728d4d1ab617ec40f91a927361ce43ca8f788d0325bc988919712e21ab42d886810bf61c249c5950527351a060b6897326ba25bc94b8b8d1aa2048c0c680ab05ae5b94074868118c126f64b886ad03760804308822f0b621f944de8cf31a6235349dd967d0a6e17eca0c88830be64e924dec9710d5a06ec10087bd8b6214f43de80fb121e17ec2ae84310e1213aa487c97326ba16c45c68cef27f20d84a4547bdae9e4e2a117c7eb0b6208bc30d850d0f7a233457286132a0212ecb2297c88f7b047496a88cd1a6108be08e92d5275e1fac2d8896f12e64a5c988896b26ba1a74117816d232e23345728d5b1722048ca198e81031a31941db80ab06d20b3c0f9979d06820af42c782f10f7a4ca2466d38b0bea5402117c5b1275e047496a869d12e64d7449f896b12de252c94b87eb01f233cc5bb853d024650cc62582dd0f762a3c9a4856f0b1610c4227822f19da117428a84891362018c05580e8831f059cbe49519031d1a764b9935d12de4a5c6988ce9170e14f40b6950f0246063469a80ab05ae5b940748c5b0d03018c1b0814e8403080434e847988f20d4c2d8812d077e17464d4972288f316c44de8353077e243c3c6812d1352101c3e38607119a185c929861b0bae174492c88d712d6243445d87f9066211e432a868104265ee2466c353077e101c3e3812d12de25cc94b890b12d6) (q (ReplayFast.packedGroup 6 0x18440dd804d00be1f943f4813f128e021430887e50fd2251c08c85b106ae17f430b896f26221d644b9896b12e21ab40fc86c52102220c41d87950ab610c402281df091d1b163628431008617fc3ca883b107e0c5c18a87750eda0da419a897f1239251e2d883570bfa185c4b793110eb225c44a287e515ca1abc5338795192220fa09fc1bb0b62184402f804d06ae17f430b896f26221f943f4875914d626dc4b886ad128a07e407c94b314ce2b9409f80df00f6037404692a7004a03ecafc8795107620fca7288830e021c143b681e50c9e582c2359289094504fe0dd804d0fca16c4308805f06ae17f430b8971128a25bc98887e90eb252cc5338ae514d626dc4b9896b03f21b1484088830a3e20ec3ca949b01f6251c95380d9027e5c94247c91d0d42123a535ca91232e2bba4a3c7e51106129c7ba8697128e1fcc0a38b948d8b150c36284a694cf17f4308851b0d5e10cc3ca883b107e220c37b84d58eea1dcc26a91c304fe47f23f4d37d023a1eeca808883107e5ccc0b987010eea55ba23bc6bf08ed1b1634b9611091e1e549fb883a891f1fc43f987c320a22e521abd7c3171107e60fc90932e7225bc94b83572e2658b21abccf72a4632da026c1b50099063e219848e809b05d44128e730376057c716805f0c2259f407d811d031e4eeca2e9081009a281c5c483572a86147c5c3949b0f2a49ac100c08d02ea0fa416795792c260bf418086c504ad01362d88607024603b4774898114d6299c6578cab0a92494caa1851f12de25cc4ba94ad29364d744d0843b08721e543cb87e90fde052c935895d0dee01343ab806f0d0a228423387130c61063e08e80fb104a4fcc100925312e21ab40fc85b10fca184484f95432be60d347e5818f0f2a5ad47214a4580c60b3cae84a07822604745c649bd858650223edc70f13791ef667595231955179e4d1840688ef1acc3274201995e576c6a841f99a82576c655418f9952576c69a405f8402063c02f847703f206d41dd816d103e1f7c2d883ef23521cd439e88570e72179c929861b0a1a1ef407d811d2f2a2ebc28c8bb88f7b061c2fa84e509ce10ac41b8d4d0751179e1dd896f12f64a5c4948e8112b204841a583a906f228421d4cf790f56193c3dc8f7883f306d402f881f08ee08049dd818f0b6246a439c81f901f604741d4925312e225cc356935d2be6317c3ca89f113ea3de21d4d1a90e7a0c642d88aa516fe2a8cb98835f0752030c67e41f9903e46a439c83ef27761f7c18c85b10bce07e4929861b1a361464bf441f98fbe207c1f791a90e72179c0c3870f0e7a4eec18c85b112e225d435689a10fb62bb43de83692e6217ec0fc8ab1153e5ff452247bda776207c8d4873d0e1e25d44d089710d5a1f6c57687df07de1ce42f381870b62281c3de4aed956a3b7455086f70a321d6a3ded3bb06325cc416787bc8fb71f7c40f83ef23521ce42f3818727760c642d887db15da0da4b9885fb03f22ac41648a4495db4eec3ed82c10fbe207c1f791a90e72179c0c385b10f7a281e2fd81fb03f11f6e1638ab48f7b46a439c93bb06321f945528aa32e62596c0f980c32515179e9dc87bb0ade163c41f94e508560d2c93045658aa24ad224cc27322e51246091835f2e1111de4c1805f836a017a237d4e713a1017e0c781bb0b621f9430884771106017c2378499178e2ef4929897112f61ab44948563092112662d884990aca494c1858bb88acb0f0c3e1896f12e225cc98886ad12d65114a97884b10261c3c2b28b830e321a745be45658b6218442b189470d3e2ee224cc3c30f8616c424c861724a6186c2eb85d517722e6c28c8847175e274425d94c725c65e8a24cc3c30f8616c44b7897126225bbc356952f109602ac24c856316f22e0c93895fe8ac759f49ab80fb0f2a57ca24ccbb917361c649388bae88df063c0dd847700be08042d8978f093211bc929830b1b5511be0dd8201031e184423b805f0fca220c24c846f2f1e0d7c091896f12e64a5c4b5935d12b2270c69385f7279a520a24cd78f0b621264929861b1b5635ec28c936b1b3912663f2846f2f1e048c2d8896f12e64a5c9ae895918be34745608d05157a03ec3de446f86be16c424c444d991a25ba02fc1bb0fca184423b8883031e16c4226846f178e286c50b805f17460c2c4bd8929275e12465c2894906f1017e29b85bd08864b542b3805f2982514403d935888df11dc0dd87e50c22220c226818f04020d7c237856308ea5c2c24845638402063c30881bb0fca11dc441846f089a53141af970b1a0911be2d8967d01f6158c62f850d290111362a7818f0b625e3c3e183c30aca185c30d85d70baa143442389d125c6064405585e7061614545088a0f1766182c9a384bb2c8a1134227850524ea11bca7b45e7831e0f0cbde978f275e53145cf837916f115961e1896f2622511440993868923349ca3e8d0488ef063c10085b108ee494c466938b0e1217b42f384bb09222ef41af84992e16347224cd0752cf9124629e84eb0b62185c2ea85d724a63c44bc787c30786281c5d78165288a39f409089d117364b8c222819101560b5cae984992d5a12443c087db0b4511de29e818f0b6225bc4b8897326221ab44b5935d119a4e2c38485f30bea13ac218856508ee270ea5a8c5e8fc316c4bc7847788ee51522b2d3110b6259f407d883f18be) (ReplayFast.packedGroup 6 0x6540f185f70b62063c2fe861712e64d744e1894883c716c40c785fd0c2e25c44a2896f26224a5c3f2861103c607e410082ef0a3610cc3578795107620fc44186f719221352177cba31d023412100c5b10bfa185c4b79297262207e44b886ad128a5e3cac6944516f2177c28d843309a21bdc3f041f9a8aa5e3c7408d1c83c716c40c785fd0c2e25c435687e50c220eec1e1894928e2347428d84330d5e232c3ca88d3107620fc1b4888319221dcc3b681f8831f063c2fd925312de4a5c0f182011a1e3a045d64201af1e56345bd41e387760f0c6874195a6fa0474a6293b90f765cf4441858b0b1a5ccc2b783150856075c17883352c7620fc3db87010ec61db476040ed827e013402f81b52df616c423c80ed0bfa185c4b79311289e2d8ca978b74827f06d402f93af02ea209473981bb02be38b402685b108f204fc9dd945d2cfa03ec9ef930d12e225cc4ba86ad26ba268462f8b6d16d2550caf9851f16ce1e5493593bb16d2080485d8b4c827f4fcc09f418f974e5e3c6ca413f809a18440dd8479104a017c2d887e501da17f430b897112e61ab49ae967d01f6047408c8c5f027e52cc2b195f90aba550c4418795031e150cb08926b070e4a445a68775058659aa0c7ccc52f1e2d9a09fccdb2f1e52a2076cccf2f1e2da2026c1b5009901ce40f971b2351013609f881f009a06ec0af805f0b62184417785fd0c2e25c44b986ad26ba01cca62818f0a92065407d817f2bf215742b28795087620ec41f8861210203b44fb93bf20f503b623a80fb0dee078c28f85b10bfa185c4ba89a101862b9c2d886a10fde03b45a841e38a3e16c42fe861712ea26844b9935d12de252c94b860703c605b4a918e2716ca4ce409193f9029606344ae87ef009201bc3ab88a109ea1a1423341e396ee5d5464b419580e6063c2d885fd0c2e25cc4b5896f252e207c308818702ce05cc0b881950fbe0d5c840836103c6075c0e889f703f60c541b487952aee292a1b0c7df08ea25bc94b801b0026108c4ef89f9024651340c683b70156217439e870f15aa58d41b090ad1499078e28f818702e6059c2d885fd0c2e25d44d089710d5a25bc94b890f010a123c0f1944d21762d420f1c51f0fbe207c1db885d0e1e207c39a971b107e539437b93292b3a098c0f194be891f0da40ef8045062e10c43ca85fe86af207c3a0886118b251bc42b4195830e05c40b38073031e16c42fe861712e21ab44b7894b252e207c3088e27032a42041ab808d096e15ec2478a8f2a4629a22bdca912a4629b225bc81f03be011421885ff0f2a20fca4a8314891f16c42fe861712de4a5c0c381670af60d5c28f8171298a25d44d0897312d652cc953848f2e5612da2bdd44d28f22d9225bc08d076e597408482cf03ea592c15e869728a5123e2d887f10d2e3e8a1abcfcb2852312ca918c38832b17f440f874110c23e5c2a1932710762b4cbea87950a223f2caf1418fa98a16c42fe861712ea26844b79297103e18446778b8d215e3a048408939032a4302039c5b10bfa185c4b9935d12de4a5c1ab807301f6063caa197c5170e33a49fc8e81069a0d84653418f81f616c430b897326ba25bc94b8cef140e34b4740812311964fe40a583b7127231841a68a4480e718442d88357091e42042fe881f030e059c03984b703ae074456b8ac5285e0c52039c51f0b6217f430b8973127e1f943208ad913f22b2403988cb031e293403183690d8912de0c381670c2216c41ab848f2102147c2fe861712ea26844b9893f103e12dc35f80730fbe1d6434f84330d5e121c3ca857b107e0edc37b87db10b91d663ef816712de4a5c3f28b87158e2b0ca2683b710ba1c3c39c873d1a5658d41a6836118b6596c362c2cf03e64a2a35fc5b10c2e25bc94b8cef171a34b474088cb127231840f983692cb60b3cadc44b7830e05cc2fa85f102ce147c3f286110b9e16c42fe861712e624fc4b7894b252e057c95384b700e61f7c4e097430b46116c35f869f27e11afe5c38d2b289a547ca9340738a3e16c42fe861712e624fc4b886ad12de252c94b8e272f8a521c0c7954300e6051c2bd8b77078a2d9225bc5b10c2e25bc94b8cef171a34b474088cb127231841b49766891f17f440f8861215e2e04a17883a86af16c42fe861712e225144b7929712e6207c308937d023a4ee43dd973d10c2163441f97330ade0d3484086f7062a10c4477851f09a25f14258833325350bbe30881bb027e207c026805f0b622b2c6758acf15a22b345c4816d28ba048c84082ef298a34e4929896f12e64a5c4a5896b0f7a3a040c687df076e2174061870f0e7a317469b957706c21a8428c84b728da13da177c6112102048c5668ad119d616c43f28d29061625bc4b9929712d64d743de8e8128661f7c1db8c5d10ba0b3c1b481f30e72221c177928b01064a9a09fc1b5027d07e62ff91ef0fde48ca0cac51f217504fe026805f037616c430383570bfa185c4b7897326224d7409f88130be617dcb1d950101f61d64aa1854915ca07e4068808d298e0654258895f02da2ddc82893f883f318441ab85b10bfa185c4b793110bee54043ac89710d5a58ec07d855d086257e43ca954315ca15244108823102629ac4db87e50c0e07e484088831082123c296819509625a9c4af816d19ed123e21884a72b0e5aa20fcc543094e1afc359943e827f)))) (q (q (ReplayFast.packedGroup 6 0x31e2061c3bb02da531423c881f0b62063c2fe8617134625bc94b8e8106f2030a0e7c119030d030e5b88a0f1422030a0c7c3bb08f206340c79253261a2c3458780c2831f0eec4b792971d022da44ff8a01018506366c895a3175504ae0398479103e16c4430883b0f2a04acc07818d0bfa185c4b78973252e25aca798958831b54541fd412b8a865f5499341298376017c026813f01da06d403994c5103e16c4094812b0bfa185c4bd8929031a063c0e78361212e2d3a0e7cb8318ae0d7c0cac2c3080d063e23c94c5103e04ac0e785b10bfa185c4bd892912e64d744b7929708ea08140ca8361031d06562d88b8315662abc68d812306be4fe4969944d032605acbec418d81da013409f81b508f206ec02f8073298a04a440f812b039e1f7c2d885fd0c2e25d44d08475076e2174387818d03c6147caa08b4f148e290c629835f2c6a065462841e3903e0edc42e870f0b6217f430b897326ba25ac4b886ad128a25bc4a58b831a360b9c1af93f90a2212c4a0b82010afe15643fa418d809a04fc07681b508f206ec02f8073298a04a440f812b039e16c42fe861712e64d744b79297031a063e4fa89f1018506361db836902460d7c9fc80fb03f6063c0c680ab0fbe217406187351682588a0e7c5b10bfa185c4bd892912e64d744b589710d5a251423a881f193e2d8c52f8a6319460d7c9fc851f032a3274258963504021c3c2ac87f50fe61efc3a5978910b906562969604831f059c0c3412b832a2a6c54e8d0d1a12494c4ba89a12352030c387873d189e5ff4683412988f2207c430883d28b24fba039c479103e16c40fc807302da0eec0f182ef0bfa185c4b7897112e64a5c48a89450d5a24fc4ac8e81024216042c1812b02520d5c0c797c1039e2d7419a8b5886af16c423c81f905de17f430b896f252e256409083bb1d0205b45cf835716a656dc3e0435788f25f040fc42ef877605b42d882ef06ae5e641f887c106162eacc058c7c87e30d7c1ae8b5486af0bbc2d883692e7a5d6c929830b1b210bbe5cb8d65058e12420f1c073077611e40fc87df103e057c2d887e50c2221847cb937d10aa173c38781e30bfa185c4b792971296256474081210b025b5ca938a0328b9078ea6c881f13fe2804a2e407388f207e43ef85b100e60bbc1ab85fd0c2e25ec49483f103c60d341b48407058e2e0c4658c5683c7146c2d885fd0c2e25cc49f89710d5a25144b79297103e1844b9e84290d3e10ec21981e3040110ee5bf835f07de46a439e854723d910a628d85fd1706346ca2684330bc208021f8cb791a020d861af972286af16c45bd8d0d02460d7c2e842ef903e210c4308f972fc64df441d88550f2a1c3c17785fd0a361fec3578d1085df207ca66407388f207e43ef881f0b620edc42e88570e1e218403982ef0bfa185c4b78975129626841ab851b2a8a0b9caa0873d18a10b9e1738d1486af0edc42e870f189a34046ba954085df33e462783f11a1901ce23c81f90fbe207c1db885710c2217438785b106d25cf403985fd0c2e25bc4a582ef2a8a5fa435795430f2a20fc371963d2f0d0bbe3878b7915262a5c67e8d0106be58d439e8cfa80e7207c3f2861116f633e454d8a9d1a1a0d7c039873d0e72148434f883f0a8e233c8f841f9903e16c40fc816d07760bbc2fe861712de25c44b99297122a2514356893f12b23a042c08583025604a42978b67031e2dc45b68335a90e0d34b9e42ef903e32e453b8a7916d251747408e3f199507e640f85b116c6326464d8a6114ca0d7cb9c851b28ba25cc651893f0d3e521ca3e857f27e2327a0e7c35d0d4a1f020c7c51b0bfa16c421986af04021e5c2ef8429096612d40e7818e83c717842bb419588f2326a076c1b501d9063e2fd85b10ab6157424484870f3200ac34d40ed81da04fc026805f037616c43f286110c0e06540c785fd0c2e25bc4b9897b252e4c449ae892903c611d417781f90a920cd4409944506ae05b4740819112be02ac1b04335809a04fc30887e50376017c07681950b62063c2fe861712de4a5c98881e305de07e423a897b125225cc9ae89710d5a25140af833506ae05b4740819101560d8421d855d040203ec28f8511030e2f1c5da85f52a1110ee2d8818f0bfa185c4b7929712e64d744bd892908ea0bbc98881f9066a0d5c303854902da3a040c880ab06c2257c40d881d1436285c4ac8129025616044b886ad01f21f94218843b0872119c5da84690a5a531cb0d8c010bea1bb40c380fb023257cc01286990f2a581c9e3883e88cf285450c85b10bfa185c4b7894b015a549ca4b867d0e2e56b45e3835d2c222d821b0c4af0962531c5da4357970a2afc55d812306be317ca2688d10326101c0b5804905863ca219ac5b10bfa185c4b886ad128a25bc988978f0f865634a22884b2dde205440b97f113de27cc2ef870f015604ac094961b16fa1444100843b087202b438e949685df16c42fe861712e64d744b589710d5a25144b7929707760f0c4a48ac1157a3474091835f18be234407d80632cda061c95381670bea123c0c688d30156531c68b851109620bbcb1d820085df10c42ac95770fe6349c34b960c840317fcb9584d083c716c402f804d027e18443f281bb01da06540c785fd0c2e25bc988929703c6204c10081f9288a0bbcaa180fb2c7508060dd805f009a04fc07686110fca) (q (ReplayFast.packedGroup 6 0x1b4a4d9c2772105266634789039136080c02e85a283935c040e443cd92060f3414582751f4d040e078810285d31e3417448f5816622dc47a495f801a079240ec31d1039252691690c30c3e48c24a3d71b0f2d24e61a895e8923b06c4aec44438a82170c310409b81de03ac0c28189010a01ec04d410d8a6e573c96a844329820434bcd935887bf0f7c00848158d5a205248ac1a524f5243e3e78d1891ff1dc436b48fb8f1a2662080c0f1020123be105821d2291239e7af8481240d233e28f8c18919323ec00048878b624b7a413c1b12501207678188ff2dce18b631682e890375aec21e481787b6107a40ad3090b5120460de968a8feb06d49d647f380921fc6014806e8b03195c4bc83f1887a24bc472427d84fa0fc22bac3eb02f220ac3069286891b15d42c0848c8fd305e4415926926951f8637882628fb7183c70847d9a3ca0c748ed47c18f7a4c4ca9747bd8b62186a27dc94b262213ea1ebc3d727811cb6396881f17fd1ede2e6880a8f33015c11a8090833b05bc0ce427d84fa1e6413c827b20091e6613e8fed050a5a6213ec287051209f47f143f18f320fc47d4828b2d310fc614083f08f3344147dc827f22311e5e40f89b286631f3c1984571ac7620f227bc99b134a252c99e86190c36174c2b884f68eeb180c2fe954c89fb0fdc71244fb89fa13ec2bf94e28c0f031c30341998b3e06623acc96f262254bc4b987c3024e0f0492d4735837e4bd2393c1a924a11c5e41588548e27120421e46eb87860642362c1350fae0ddcb3046bf8d821adc413469b82da2064a10861a83234c4494b81908d331a641e483bb1a911a6667683c31a2d1a16a3f8e80821302340844613adf62fe2303c1b12b8d156e2d3855a8bff06ecb3945d18b625d7a2d4c5a92b8515ee3b488e68aef0d6437545638fa621a4a64452faa2e216a282c16d26224a5c40c8e74801306d400444d587861c6421d44b78c1a38b40ba88251ce60fa425b83ab0e722094b8d82f513cd12de3068e2d02ea209473983e9075a217413087d90fba4e6493093da896b0fa49ec4115822a4fa2259c7d308cd12be089967c873353741cc449187864b9a0c8c1910326178c2be448f8ef21db4275446f8b5e169c6b5446b8d6e11ac251446787d2556a21dd2972622212442585e31cc510a61e18921124e26a4988933d2bfa15f21fdc6a3272d0fc61418fae873325bc30c4357a6be052a173c5910a09063e39e869c80131c9c0c7804d001205d41fb815f10561594b3e93af06ae05d44158e732776046408583e92af20eb417e830104be00941738399077e0fc42d397fb27b22d7ca018bc487e34f645dd4399a7b22dca1abc17507ee057c41585652cfa4ebc07d83570b6605d44158e732776046408583e92af20eb417e830104be0094173839924a625cc9ae93f906b64f64623439987d24f641fd4009831e1c9c026800886c319b411b9376801359f408c80fb275e181c1f8800927e60d845e38bc9143228545de8bb516ea1ec493585490b4e494c28c812d077e1bdc4b78975295a526c94b89a10cc20b1c0c9875b0e2e13d4389895d0f965eec3ce436187860d842d385fb24a656d44b7894b26222dc45b587190a32212c2bf8e7886c32ee45dd8baf0f624fcc93587190a322db437b87cf07310026b3e80fb275e048c2d9800906ae0d842fd925312e225cc356935d0aba57cc9fc814b08621e541a6835b00c64fcc6248ce719ca528c9358cc50dee0b1c240939686c34fcc66d43578b660d441df8c94801316cc09193af2cfa04641f880fb078605942cc81f902964fcc1ab85fb24a62654977896f12e205ac0b4929726221ab40c988471092157402487cd0f921094330802f06c21e7453d881100110d5e66b835719a2212428c846e87f74fcc66c43f189760324a63953e86c31c6438d8a83292d0d5e66b871919a10d2e364948c868b16cc1a895d483f3231c9ae929712e607e219ac06329450bbe93882a12819063e0c781bb009a0bba192c3250c2634c2192c52125d10bde2e4880c85df0fa417793d917250bbeb3e83e92af20c0417e8175105639cc3068565021604641d6825f004a0b9c07d93af2776048c9ec85b31a9e32d4633925306aa4d82173c2cf0689080699e92e303f359542eb944c82cb16cc09183cb0f9e56d42cc85d702c9063e02693af037659f407d818f1aba2e546a881230b6617ec929896f12e225cc356935d0aba4fe40a58431268e018c1a687b124d61c0c38593af1aa21524b3e81190216057c7168175104a39cc9f9965d196e0d5463482cf294603a469a84dd090249242fc92ff064a1ae40fb8e54831f59f40c78a070b4e17ecada93f316c9063e9f9818e83c719840179496831f048cb3e80fb275e20940f187b127aa49ac37b81f90bae17542fd818f195d07e62d981232caa56d44b8897312ea32bc65986ad26ba26842ae93f9029610c41a68063268e32b428c87190eae1a5c24094a11951078e2d98123196a56d42eb85d50bf633640c7c3cb0f9e05920c6c5bf269104fe36384a6825701a44e441299d1217e2076c7df07de0d2cbcf40c387c2503c17b407382ea584a02fc599024616c43e1962d2aa5013602f81bb0b62013409f80ed036a01cca62812902da0eec09580c3031a17f430b89a312de4a5c7408379137a2d720c6c3bb031a0fc44648b552b46) (ReplayFast.packedGroup 6 0xd0e1b383429a1f1c649ce4cf7afba018c5c54cef836249f2676c13d0fae53a2128c1d303a20942675d5bd0da510860dd8420902f0b5440b4ab7956e0be418b800f258133966f3831090b719a442d4713805e1c4a671c01b00460504b6b4cdd95463c9a42dc7d310b6566442b4cd780d250da668c16d2c05332eb5787af21b24f72660c1c72c5532ce45b88ea923f1b8c9c448f5813213bc47a825c80e3051c015807091731d1434384ef01661c7c48f88b8995b073404c80491109329e10c8683090200bc32e858112f21bf4b614903806a240a651c03525752076078881c993f012c341821903dd327637b89b283db37240f646a78d06013c353423b84764dda64dc0f11c6126ce4d98f991f2609d47cf4c958c1218344414c8d8ee2077262ec03b1d9d316e01e956898b300a4265871298a7314c83682852105314e139826f20e531460a384cf0ab22e9a627c11d2e6531168438273216526ce4d9908904e642d24d9c28b13653086134908292cb3e641338f9291f7259431448978ab200d444b41638ab200d447d40898112058a600c1bd25ed2ffe3e3925a97f3180461083f717f238920e1c1c31c492fe602681bd1b3110ee1e1843a949706e45254be99396235440c857d12b12f262e487d706ea55ca5dec3c308764f5a5ddc573029d2ed69ac93e8975b06d405f4b958fa64ff440f953310be1e94407883d0dc617a20b1c5cd02c52e2e22e84b13005291652295a682c70e140b14b898b6214545c496b7129625444b789cf0c2a1754a224b898b621f0c2ef85d32b99109e2138406970b183ca8387e297032084a724b7da9c61402092c049024a052a297d6310a5d2d863668b6096e306cc9c04b37abea1b4a480d51d2a651fd60ba89011c99045604d81150b1a18045f487f519ba06f49bf47f5822a026c3e987f519c5026e67281150f7e026c659860117d20f0c59b8b7d19c615ac66b85fb24a656344b78ca326225cec2578b7096fb1fd459bccdd013632cc0de84fd25ee338a543c0c51229045608a860117d12a1621991c2938f068c523455f8f62210441d89df2b42202219ac7b1103e217c41d4115822a271c66b833519ca207c9c343358abe33744e38cd727f62dc404d8cb32f1e0cd467149c7822a157c66e87f519c617ec0a887b1194620ec40f958d19c904562af8cdd01360454672885f19c6251e0268e248feb013404d8e24822b157c66e809b1086220c19a8b71022a335c2fd958d095e328a19ac09b19660f0c2af8cdd03f215ac66b92530bf625c4ac686ad19461fd41ad8c452cfa0cd46658811801259ca3faccdd03f216ccb9a93f88abf026c659855f0f62338c3fa8b710372044c9d580bf17d11fd640887f52cbe2fa23fac55f0f62338c3ca809b19662a1454387f49023157c3d88ce30f2a026c6598a85150e06a45f487f5966e339440f8863128e2152376c12306be271a2afc79719ca026c659855f194642942fb816f10762fa44388ce32a5e2744971950f2df22dc22afc79719ca05d49ab953b10e22dc467186ed0abe2fa2376c1a91505157e04d8cb306be16e4091977a866b0dfc07d811316e2048c2d9855f2a8615740a58795198210c419a44c58dda1312209c1b50c75026e0dd809b19c621cc1bd90de813706ecbbc841307ee1fd4660809b014e332a04dc1bb150a2a1c29b82d301351fd666b968917d207045b8841319ba06ec09184750fea332c2ff8185194606242fa947b2dba03ec672953d2b021434bac47f5882633740dd91d8882706ec43f928119c6330443c961f1022332c2098cd700a610cc62286d70d4a432203ec7f500fa4cea5bbc59d09492da62fa8537088e13925b0c5c909552d76be684e896b3075c0e983408e27195c3894b5582f220ac1f583ac96a72d4c86e82191ed92d4e0ec82251ed92d3e0d1927a8d4f07b489086a6969b46342408f36968300bc9254aed87d64f62573c04d00a106861f980cf10ba17cc2fb850b0b3e0682572d14515dd2b5ea1d861695a721e49b94acfa53a1ba4964826284af095c12a81df03ea429a566c3bf077632920cdc16f03352b2e2688743090d2b1e09889149587044caaf4abf89025afa55ec60d1b9528960b78a27144a49d255dc1d303aa0ae2559cab324ae48243a1920a9567483490a874f24310996559960904ca45a2559d0fb223209ac8754ab1801e0be2557d2230fde485a551c221042a436a54fc64f0da249e454dc7a705ea552a04fc81f02de183c0d4937f10c6161c2c6858f10aa027c93d4a8f92964c44a0b857f1089188e0de8622950705e40c24a7b8a3e18624cbc3db132d246640c816d0792246253bd45b0ece51a2535c527080929a6438815094cf52ec3274a639342369a530c5c510e206a497a4a5f80124e82525c5c70c45291e098811307024c7a522c4fb12dd290e1b686bc934716c4a58952e8853248421489a3262228662b994e0942f21bc0a84a158b8a281e43893369407049c1ac814c93ff0d4497c49f78f860d7c97d469b8d3614144b749f3a73251a24f8d59710b927be1af93b693cf16bc22e933293bf1ecc33388088eeb1444b41877512dd2726bfa8f412ffe428242dc7d310b5240e33089028d7f1afc42e49c38cd6115a4dec4c908fe10f2481c55925763c1c3d145238e8a13bc29148978f1a03c444b43398b1e0ce448149b78c7a))) (q (ReplayFast.packedGroup 6 0x3cc21b842b0aca18c43e991450242256446c929712a225bc92987cd0c325abc9938af48f9b10ac2e985fd1c2e2c3ca998e090e1e140457c4565877603cc34d958d0a3238642fd85648c6305b41dd861108565abc5698a04886f026c1f689e502da0eec21589d72d5e1a6c5048a1b1b8e4f6409683ef13d90fb6a55809b01e610ac21196af138e275450d8a0910320ef42d385fb13ae569caf595cd12de27b43e687c92622372c52388490b92284438d89fd10de0fb49148433086e2804318870913221bfc91749d781e6146470c8a108afb04c48a2456588565abc593414d8a8637e204dcaa1077a20640a680f30fca10ac21180130046008400d96af0136275c51885ad0aca28d4929896f12e64c4449f935d1092211ca118a470afa1c7438d87c9026628e456a8a2b0e42018c0348a1d06970dd4168834a8acb206400980230042006c50a813306a20ecc97c409b88565abc55083bd01e62984877809b13a625eca118a470aca227c5408afd0b92372a44fc42b2d5e29f22b2c42b2d5e298487780f30aca145430d456594c22c7204dc89f08565abc5508b0b0aca026c57c925312de4c44a11932f14e9026e0798335265e026a390c45d0a2a1c8204dc3bd103210acb578a6121de145430d896f2622211c3e488490e361c742be8a47284625cc49f845d0fca108c04d89db10de2904390c721029e122432b835b29792906215806914821b240d295d721a515965508b0b08565abc0798a6121de180c2b28afd0a92117458c8b1da65e2a0258cc1272aca508a585c89f125210acb578a6121de0ef42e48dcb16162a041a897b0961710acb5783bd103203cc19a8ad50136274499e92530c362bd628c8b268137508c523809a95ab1724215842d10de3864363861b095225bc0319311108e15f43df814f069a4c52550c14d066a10ac2168a3d13265abc2d68a611672494c4b9897b26ba24a45508b3d10de2b5436385c90952372c0318a8d024e0d440a74ad5885606947888db921992a861bc83b719010536079833507764cc494b88dd12de274c2b58c01029a291c59c92531655291e40c87191091053619a83bb26624a5c4b7856b180205348778a4714fb494c30d8e19164d291e59787b106da21bc39b8a59145f0d6cb85414d82da2814a7d814d14fd281659c8b2b2c922a324c9c42b2d5e2caa2b2c42b2d5e2c920dcc16d2c9105369298a8081e7053459180f3066a2c82079c14d164603cc0dc43738c1206b60ba856481e706b450280f315aa0d7c585970b154105360a68609035a28141b98a2f0246264c590947b148d264e0a68609148e053443885c506e628bca7d933714f90dce0a6837314c22c821b9c1ad140a03cc56a814d132629f41a8812706e616e40d4816f271d264e9ba814c86e705340798ad526220dcc5178179154220641de952f2846211c5908a7d0f7e17143914179904a05e21b9c14d0c121414523414d81e62b545858aa1035a281458e8af516462c7c58c85fb13462c84ac68a2f10320ef4929896f2622508c53e857d12e64d741b6814d06b6264a0a6c16f035a28142d9814d01f60dca58fc0f315aa2bd45918b0b15420ef440c81ad140a10acb578b2113ef0ecc4fb4b0b81e62b54157c2af1c592bd6709833516422c7451781ad01e6294e0268016948f38b4550499399da294a0dcce13145d06b64c98b1d0372291c53e81ad145e2c2c59194fb15e9291e4c9936d163906b65858993163a171c30481ad02625b5c5238a7d0fae2e12523cb0b13262c740d685c70262182418c8a470fc52c2e4c995e71639264e0798ad513262c845858b231c262eb45174b0b93262c842158e17163217ec4958a2f009a563457ad3a115412b4e1578dcc932717342158e17163217ec2d38af52b4e25bc94b899316462b4c517860f28ea1f6c6e683b7102657ac53e4ad38b9a10ac70b8b1915ea569c4b7929713262c8c98880f315aa4e4428283c314fa2a841bb8dcd07c237ec70180e31da9264e0798ad50aa210b43068e13157a207c2b28a2f14fa059c92c41798c1e05e42b247278c1238b2079c1c1140a1c9c53e8de716420d640798e2d07ba06ec70a4727ab0a03ce07992b7164503ce5698a7d154203cc58e88790e6a163c39394fb145d03ce5698a7d1542379c5908b0b1646576c4c98a2f0bf603cc58c4b0b95a629f455083df0022207c4328a2f076e4e1c0b6964916312b4e5698a051542379c590931b145e048ca3d93bd16452b4e5698b1d15424fec9de8b19164617ec98d958d145d2b4e1b381bf15a52bd670c8b1f0a3e14845858e0915e9379e1bd88de9b971f5c391c60f027a5b5a390c5af289518ae390862b0e45349e1dd8d2699ef1f5c3ef888291731b7445c4ccb807e0792622cc451f3924ee665842b2d5d161622e8549086625742c2893b12a233da6e4c71921ad332e2df8cca9b574ffc9e94d9d83961a1c48d4a8f8e322a3a6bac58f0e4f0f6c393453990ea14e4a764d518f8e0efc0968d5097ff2ffc4914d51a9f65a8a6a7c359024e1f1c1e09447246d20e640f88389a9b117428b87192ce253425c0c7ab1701203e3eb86c906ea203a6a4c1bd1c49350609387c72826524c2a64d3187e63202695c43b260d22062e388810e6904e63f481389a3b031c48a4d1b878253741a893d69a331414a204d1786e23ada688d3b31091) (q (ReplayFast.packedGroup 6 0x384c584458585f2005c0d8838b0ba203cc2bb85fb0a2a18544b793112a5e17042c28e131679170600b81b105f20e2c2bb80bf1472161634f8edd0dee5ea22bbc2f9013606c432180171d3a15dc7098a35175a536450645778c8e190459780f316721cfc44184f98e32491a1c5c09b01e62ccc59d8b290a32569c4b7897b262224a43e6838b167d122e28c95a712e624fc4b889450bf616bc22e84b108662b2c3fd438b9c2635bc51d42f98c020be430881b1002e026c1c58a3916762cf4a97805113a22c4c971950f2d7228421c5c2f9002e026c079838b160a2cfc51d87cd139e27444a892e3251e543c58a96b914250e2e32381b10c820be439f809b0c8603cc6a48a2b147a145c34f87192c2e48f429d8a2c85f306c40de8639103e218c97a961f0b1a501a0d8d28d0361070e7888a008363005c04d80f303622c1457e85b1017e28ac7098b092a5e274499e97571e222bc205fc04d017d06c60d881c301e616bcbab896f129645d40559311252e17f400b809b05f20e2c54583b928462cfc709952114750e2e1c58a3b027a24521c5d58d2a2a2cfa17cc5af2eae25bc988952f129645d4055897312e20be40d28915158e163c090813d02de384c40a8b2b151a15dc50d42f98b5e5d5c4b793112a5e252caa2870f12f624a44b88945096214542fe83890c8e008417c80bf147a207c430885904c60edc64e908d0766101413484d685f306d45738a3d13ca0d7c40f886110b20edcbd841c381e606c400b809b03850b460558b88838714547888b150f7a1f044b78bf9252e384c9f29515145a0edca908a78836306c47888b108363026c07980170c8218e40e186d514b22ccc352850f0b6a11742a8842d0362253c4a8896b127e4d744e79415090e50cca978a810866283459c82d1164906c659986a50a1e12c422e84f90156014451a81a5122a434c867877f03610b462e08abc83870b745998051146a069454381b1966616d4301858f024204f454087c70b0a4d145924017802e026c1688ae1038606c45138d4915d506c65268aeb01e606c417c886b15d23b84a8386a1159229b42da845d0a2e54e44dd8941280a121c03489f92d723b7c6dd42f983622934575842b0026190431c801b1e2e2474b0f968b13f22b2436a80911b761a940348f688387026c57582d115c22bbc0e1860905f204c42e393750fc50be6079809b15d60b445708aef0386005c52680130c8e190431c801b13f250745748ee10da21cfc3508719159202440348f7683871f0c51381c32e4227e2168c09b15d6180442241ab8b7a4d1200bc09b15d6005c4fc82d1144e06ac31d42d1836a389200bc09b01e610ac00b8ae92c222b241688ae105f22bac263850f07165074513438b8a8a10ac091947b15de21aca698dbb24690b465748aeb02861fac56882d114a6289a168c5fd15d616e421596111592145457583890c8e00847098aef04c61f0c16842f98fd62b4200bc09b15d6227c00b8a6d05f2289cbb9941285f3026c575801714da0d6409387c70712008c32582f9113e1d042dc80f30c0626443218ac908ba122cab38ed71d4a0e2c75e448b876e0fcc2458aee9323384c4c8401781362bac9978a270286005c513804d037a2b824c8c0f301361d047708ae10a32191c575864115de1cfc44188190e32534492289d10a6e4cf4b418ad0913f1d0404d8aeb01e610ac21686970d3e2b24770808d15c212a425385bd0a6e2b6456885fb096242645778e13108b251c51343c78b764d12168c8192b9a03d41db83c712de29b498882d103e650d442244638b4e1aba20fcb27029a2be204dcde7083e026c19a8aee886f10ac2178ed8883f026c20f8437144e004c00d8a2508c521a64b79756886f10dc04d841f13f230044348ae0883f004c01180210036227c20f9689026623661b888de883f227c20f88d9078e1f3c2d9881901e62644b448a392ca217ec2b24991878e1f3c40c8f112d1228b44a4c5110bfa573246cc89f18025a2451a489f883e05b40918d17293a30045408869879205b42d9944d252e23744b789d301e6291c44f441f908610dc323864105a6107c39f887d2d12279443489ed06e255aa20fc437083e27b4434968913c921a61e38437180228340b6812d0856275cb578dc71411107e169843701e60dc41ea88690e32284443e81bb083d21a621b931b13ca0f241ea8873246118c63e988692c290f3672983cc811f023c3668e98886f300404d80f3038210da2b2c42b2d5e28c221bc42b15c25abc56c85fb086e2b247048dfd15a22ba425890991b8a2bba21bcae108565abc56c85fb0aca4a5c9888631086e289a318c5cd1b9604c4536942315c9159657085152d8e2b6221bd5232b1a29b409a8ae487db12c40b686032a1e235446c807512a22c9c9478af88137026c1f685c5086e159450389ec8acb4b841f6443787da159421b809b25c20c642e2860919c61f4ca7d8a1a87db0fb404d8a0d0aca10dc5698dc5220515961f6809b138e29845064401869e0b24200443781e60fb451a809b13ca10dc51c801b0042004c01186091b9a04cc1dc83f70712191c3208a4b2bce143451e873f07ea1c644a4443790f63c5a1f6c0f307da10dc21585652d5e28c4929896f262218c451c87cd1b8a28f23e6c3bd148d18c600980230042006c4379425147a508c6f481328acb) (ReplayFast.packedGroup 6 0x14c00b804d10ee42e41c486470042098c846826705aa4272008c1b900a6005c00881c31422048ca3d88651679070e07981c30a32014c00880170f7a25bc94b95230a0a0d9c4328a8c86cf0d9c46f41c38386004402981b9141a048c00b947b10ca2ce2008c1c30372014c00b809b01e60dbc1be8011141a048ca3d8b392b024ef43ca977515010046026801121a60814637437d9422048ca3d8b3d2b024ef43ca81152a4626fc3fb436f8716070c0dc8053002e03cc1c986a1002201441be401182da013428c87bd12de4a5c282952300220edca2689ed277a286a008c011083629741b78a8c8717070c0dc8053002e026c0798e9d07160e4c28c8eab0f7a25bc571964287272844091947b256e2cf21c5c38b0d3e1a9452d438b96021a8452741c3802e21e495b801700a606fc04d95d90c86434c0dc80f30c8e190439f90d703862cf434f8b0883871f0c38c9721142106e60e0801680a7005c07980530372070c4408a35035628f41c8887707150e462888f1114590e2e2158e171462220451a85fb0b5606dc40c87c3138a57320e1c017256e06e44f285b900a6005c0798a3d10321f0c788928d24be28b451a83b7129106e602980bf802e21dc0d3899680a7005c05f81bf00a635d49c040539472026c00b80bf037e21e4aec864300a606fc43c95d914561a7c0e289e50026006c50e80910bc902fe07980bf146a28e428c85b1035628f440c871929a2273c4e88951267a5d5c30a8a2d0ba610dc2808a2a83574adc00b40bfad12005e00b81ab038606e405f809b01e6191c320838b07223b8451a9341034a1cfc59c88831b91005e0d581c3037202fc04d801707230144770837d886e2c4200bc1ab038602fc04d80171dc22a0200bc09b002e02fc0dc81c303560e2c1be8ee114690df61be8921262254bc7708e1316710e2e7708b2e86fb0ee41bc41ab86fa06e42d88017038602fc04d80f3128e10dc1c881ab0f7a5d5c28c8b12835711d44b793112a5e0e2c0d5853e871725bc988952f0846004c011802100360e2c1c981331c262a321c9c35f0bf615244bd892912e64d744b5896f121616c430187c70772504c093854d1272257498c84072cf60cb41158465072612e4794453f9462384c5954391811606d45618f2a86fb06e42d88017038602fc0798947086e0e441be81a5147228f45168519103e5a044ba89a12d990df60798017017e06e421b8391128e16c40e1837d0a32186c4ba89a10a7e4d04516881f2d9914fea838a3c86fb28e40cd8b3c85f3172c37c8f2a838706e405f801701e60df417c8f111bfa0e44a8a8f110b62070c5fc975712de4a5c998932f14790e463e089a30a2217eca628b0e8387070c50d85110f810be61be81b9017e0be49b48a0d1e222c441c88b392682014451a43918f865c849978a3486fb06e405f801701e60df46fe839089f3183c098947507e61f8a1c8d369150228344848603085610bc2718b110962049c1dc87c700a228d470987db1672204ca9793b71396273448694c5065a2c941c8807486fb06e405f801701e6004c0118021003616c417c837d13da13e430d87c112de2a3494b93311c2604ca27cc5111e2229e21c5c9e51c26286a1bec3530f8e16c42158013004610b4010801b1e22150c1be8923124e25ac99e87f924a65d5c34b94df2d610df61dc83532f610be66fe80be8373026c00b82f9166603cc05f81b9142606ac594925312de4a5c9988a3b26220df459f881926164cbc545437d8136005c17c8b3301e602fc0dc8a1303562ca4929896f252e4cc41be41b983562ca42e581b91bfa2cea0dccb330a32569c4b793110f9a2cfc71c8a8b03720df67098a3a83730ee40dc42f9813602fc29f8ee0836320641de87191a2102fe00b809b01e606c417c80bf06fa0e2c5998b050b5e3b7c509830b12de4a5c98893310f9a28ec7098b3e871702fc76f801703620be405f857701e6026c1be85b10a32186c079809b06fa25bc4b99297262225aca97838b13fa286c27c81210b064dec1a6835306ba27b4bce89e889f3256470989e487170d7c998947d0b8228aa1becb0116762cbc2da85151dbe28443e0861b167a25bc94b93311c2628e205fc2f9036213e4b4d8547002e0e2c2e8809b0c8603cc301842b017e2c045978b27162611742a495a70bf6550c21986af12de25cc91987e70fde24fc352895d23de122452d814506fa284205fc2f9036213e4b4d8547002e0e2c2e8809b0c86161440f85c70e1e192c57e80bf1c2628aa325c42b0d3e48cc36a86e12d0210cc4b9896b2352192c53f46e18026008c010801b2d62569c8d4897314f225ac325c7c706a64dea2e3c09b0b8e5a6c2a385d10c8603cc21580130046008400d864b0d3e48cc91e885310a248ac1dd83b90daa1fac51696b114f2569c39189750b9e2684370954114a11faeb4095292a891b5657b8b248c975a6c57e8af915e218eead38a6312e9171eb4d85470c8648fc74e869f15f22bc4ad389751342369c91f86470c721d0c38692428b0b5a6c2a380f30856191c320873f1106491491a87191b7113e600b81b105f20e2c04d864301e6191c320858515f22c9c34f85c70e7e220c27c8b2a8b8f005c17c81b1071616147098b25017e28c22c2c01703620be41c580f30b0a2bf458085190b8e02fc51545c7ab4e25bc988952f0b83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc6d340fd8a220f9451e87190c761592057ceeb1c5902463238641147203cc288801114460dc41e792eb0e7e28f438c8873083203f420d406781ea005c079814d1c42019c5168a2b096216bcbab8971128a0b5c0a68a2b0bfa10ac2b2886f012102b656881c11401019e0798011002e03d40a68e21035a048430181b9037e067c03380ad15922b445778a6d08ba16bc09683cb0f9e5d5c4b7929712ba1774a3c40ad81ea005c0a68e21002203cc301842301fe2c5c4f18b09151a17f422e85af025a0efc30a896f12e64a5c485894b26ba26c4a3c80af015a17740b482d712ba1f2c0c88a1b02560d4449c814f0056222444888e511265b54175832883232c242d78b170bfa18544b7894b085606d470b8db91716018c4f340ff81ea005c0a68e2101fe2bc453a85fd073103fe079814d1c4210acb55896f12e21baca6e894509e629e42fe82d72d5e21bc53f80918866471c269828309a1019e0cf814d0e8206442d981230122019c111861b12de03fc3754223962e2c24bab845d12de4a5c4a589b101ff02aca0840678246019c58b8b0914ba17f4034835b2499019e09185b308461c7438d83c30b32186c4d4820103f225bc4b8897313a21bac2488945127e5cec05780ad09ea13cc2eb81690f92070c5288a4f13b203fc3908067292e10d424341c386b60652048c1230b66050c009863900362b24568845d0bfa5d5c4b78973252e252c49f82d7136202aca088a4d012207940349405249a08a41118f128323064497689f88323067c0a680130c72006c56989fd14365aac1e1896f03220b5c1f080ab13f627a404881e50586109c8e091bb0ef20caa0dfc14d153a2a6454885fd0b5e5d5c4b78973262224fc9ae82d7284a2b0438e871b2b6a29940df8ad313e906fe1e185af13ba1d0421181232e761f24390806300d229240f983751cb106e62b1887d029a06e4ba48a988373180c22e85af03722a74560975712de4a5c4a59175015607044fa8123037e0edc1ea944d14ca17743e7895c837f0b7c3238ea2824305340d5819f05aa5d440908af116122b242fe81bf0c3104863fd812103862b4216ac14d05a906b60a68e21002203cc38781ab035a0b5651687fb145506b60a681ad15e21c3c71080110242070c0dc8ad083875aac0dfc43b12dd06b60a68e2101e606b40dcc87d2e9106b62b5870f029a1d040d681b9129625bcbab95a70b5e107a0dcc70f029a1d04aa2841f0e5e34ac58441ad95922b64aa295292b4d06ae54e8a990b5e55144a58868833f1f4c433871682432a7497e8b1681ff52f432b865309a103d600b8f1101fe004407a8437153103d6079801101fe2ad428c812101ea27d421592b71582067c4a5896f2b4e5abc552419f88ba067c2d985010bbe1764a8688d914c9067e38787190c622b02090c0ff0022048454841458e322df2090c14501fe0044788843715325f3cb55896f12ea2684988894b002203cc0cf84371532117476e86f71e222ad409087191cf20ff43ad419f80223c4455a80f30c8e19041b6833515821cfc26a871914460694855414581fe00440798a651e2210dc55a8a992f9e1174b55896f12964c440a28121866a2b0207ac0ff002203cc07a81c1152103d67888ab51c122a6428a842b1c2e2a94ad3897b125225bc988894b252e06d422e80f514ca0514560857d228a288c09083bf1362500c0559535149105161e08e7881eb3c4455a8e09153214542158e17154a569c4b785fb036a17342a8842d1b962af407a84d5158103fe0bc807501fd03d6215842f0b9a382493286f91456018c50e85af0a2a03d427289730a7a24fc51c86a3280903fe079842b085e17fc7888edd2ce61bdc27280090a1a28f45138a390e3213dc163875a80a71f3c5138a390aca0f0438c844d2b4d005e0088ab900a6005a07ec0e32489014e0088ab92ce6014c0088ab9037a00245994075905618340d6405380222ae402981c10135014e58a80f300222ae43938b330a22284c2d98053160a01d40dd81a52eae2bac51d896f1c5a183459f8165078613545458b3b07c2150c76a40bf8ab2419203aca1300222ae403a809b82be38b203ac0f30b665d5c4b9935d00222ae45418a3b05a60f4420b834d2c4d014e02993af1651014e22e8b150e4e2ccc28885fd142616cc25889e10c06108c2a4843300a60694a56975713ce28ec07f80fd12de25c44b98065028a4a5c4a589450d5a24fc45d89b12a8a13442ad84870f1219fc05686dd0cb6525a029cb15086610ac70e8e2c802f05e451d401181e6026c0088053167602fc5998519002e01d451d83df167e1c640dc8a130b66186c4b7931109f6508c055819f151502fe079809b0022014c59d801700ea28ec1ef8b3f0e32191c320873f10f22dc40d985c3160a5a2c594842b219610cc05f407581360044029801701e601d459981bf078e071443c95d914264adc59f881907da02feb0f8b1480eb026c008816d00a62cec079851903562cfc40c83c925de14142fe896f162a5aac21b8b0480a7004404d80f3002e01d40e08a1300a62ccc05f92b7167d02fe2d9950f252e25bcbab8f11162901d6008809b017e28ea029d3b1002d00460e180110372014c00b887700a24e0c5068b111306014c00b8011038603cc59c88192a1e23540b686031e2206ec58884b100ea5de459241c38022) (ReplayFast.packedGroup 6 0x13c27782f985d65b7a16fc77b0ef20b7a175c8eb116e02ca16fce5101d10b5615482d185a20b5416f828104d63f3a16fcfd904ce401216ac2d1050609a413f918485a30b4416a8fc904ea3f8a16ac28b04ee45a2168cfed22de09cc8d842af8a9e17e2111cae71a75070e2ce8346837f013c04a88b88373220c3ff883e835f3fbc7f341ad890210fa0d5c3c30851068e4308a7683430fac3f4419f805e16020cec3bb0d35066e2dc8a02832721bc49d41918cc2225a0bcc65d1379043621b810c829b17f4231401f8042007a0a2c063168104c63308ca2825700ec3cc412181465e1207fce010021030e55d80c281fb049cba340f5825a243a00fc01f2af503ce2d7830a815f16cc9fc40ad87865c4a04dc11d2ec5022e31a800d04c501ce31b946080a749742d0934a802f0fcc39e80cf0a5e068442789f08023022c04d80730022014c00b9751128e2b8204dc3f701360042039c0732ce60042045c727002101d62c6946880e7004403a8073002220940458373165d022e32386410e7e01cc0dd8011002e03cc04587190e4e2ce2045c0af0fca3254716407380a6013400b4011811606ec00b8011015a2b043e1808b00e6014c3f280f30c8e190407a8a6510f221dc5568ab50e7e16c428c87190c3625bc4a5931109f60f5416994f1028a02ac2ea8a99057a0be40f989f509e2292207acac12bb621e455640ad81162194039408b80a6005c0088e25037a38940268aac80e70044045807300a6005c6a48aac811701cc0298947002d01ce0dd8073002202b455680f301162a642a18f11176e2a72045c073002e00440568aad00a603cc04589f50a2a10ac86890cd0a7a2a742198e171549022e28a808b153a14f4868408b8246145422e85b10c0610acbab87fb12de25cc387896b26ba388c04588bb14ca1f0c1ec8ac0815b4ec4039c017002202b40dd8072815b004455a801701e602b455685b1037610dc54e975712de4c4416992b7083a2b041db8532815b170c39a4073956a1f9454c86432c49014e029816f002201cc0568aad018b06a40c240ad82f2014a048c94f139a3532039c0532d1201ca047d33f061a15a2039c05300e605e40088a9113ea03cc00b808f0b620d7c04886171c262b043ac932f14c902462d8842b085e17542fe85fb153a2a942b384e31c261e5455a8d0f1581023e4fa8a99034a1454b55897326ba25ac4b785b10c0610ac0458a65027a066c928927b15820edc168408b8a9a504c6a084811c3501ce008805302f2005c079813128ea2d3c1db80ab01162a645c480728117014c2e581a3002e1f94a8384f880a7014c07980170022288c0458a350722023c43b809a811f28d42d88e2d1c9a4c3c7698ee70dee1ddc5168ea1096217f4bab827f2bd9022e04580f31472191c0088a230c8201d451e873f0e3202ba045c053002e0044511808b00ea1f940e088828117004451180f300a628e400b87e5011601d451e88830e32561471689e50026008c010801b02660d641ee8eac8117191c0088a230c8201d439f405380221c9c5114017802e300402940678b8a1514311405380a6019c570801700a621cc00881511559019e0298011055e2ab2029c05300ce519c00880739a622b02033c0f3002e03d40298067002210ac045808f00e61c6455a814d15320694b57886f2c3a2a92039c5110bfa12c4b4f807310960f045328dcb0b921fec54c408f81e6004428885fd096210ac54881af011e5a7c039884b076e5abc5528a4501560672047c1af0c1e1544320870f0e322ad41ed82df10fa0314b148817057a16841c183388117519c02940738a2217f42b9857f0c2a54a4a0b40678022519c54e405381ea005c079806700a601cc589851901162c5c0478ad1012225bca6e8d1714f1024630d85b30159023e38c842b1a565abc587408b802212d454e4073802e03d4033801101e601cc04580910a2217f430c897b12521f4c30692b72a664f64548870f076e0fbc0d58a650b92500c671808f1491024600b80f500ce12d4039408b80e603cc0298011156a4bac57485110bfa18644bd89290fa618341f4846712ee1c3c3fd8b010b92022c9dd8ce2811717242158551085a190400d8abd0116023c08a84a914b6080c1df8805069e453456d8f4c80e703cc02980110c8e190439f8073156a2cf40488ae901fa070450840fd81222ba428885fd0c0616cc091947712de4a5c9888d17022a0f2c92787cf032617742f1884d12b9024628885fd07861864214896f0dd65374055811515a628440e18a5b059e27ea039c6470c821cfc079807301223eac28884f71b4e14443fd842b085a2b242e486fd01f90246079871915de03cc28885fd0c3225d44d080110e322b04215842d1326122c58485c90dfa0b1c3af8697094612a406f967280e7191c320873f0022024456080730dfa03fa039c3d10c7201ca07fc0f30a2217f430c8971128a12c426b82d3037642d413f909a81fb490427b90d50eae037ca77409181e61c6430880f30a2210ac216887309ee435c91c924501be151c81485c9099e45ec2544053802203cc3238641144628e402992eb0e7e28f438c8873015d014e01180130036008404881330022288c51680f301fa014c2598a3c80a7144402940fd8c8e19040088a23096a1cfa048ca3901e628b428880111446024451380fd0e1e)) (q (ReplayFast.packedGroup 6 0x17cc2fa83aa836717cc41d41a186ee1f5c3db4199855a03a209ec7c309e103ce33686771019031e2858010817314d44cf409f84aa5c3c1294091878216cc201819913fd017e04f8d090172017c60d81a700be597c60d405f838206ec5d380911b1e03cc6ca809f1a120f2402f8d9310e6059486283d5198d027e063813d013e2a0c60d409f838203cc0488d8f027a36545d38165013d04f609e81bb1a7104f61c28c1b07c604f20ccc5d50a4d04f609e80c7818e34e209eccc7027a03cc6ca80911b1e05940db8ba6827b069c60d40f381e6306c30a92b71a7103ce0798d0907be02e669c83b3017103ce1f580f3269e069c2d081a12c9903ce0798d38813f0d0c6634091827a306c3078d390122395c6c84091827a306c3078d3910f207145d38123013e36543028cc1038e21fc2218d8925ea364c6b087190a2e11742d287c3012222ec2ed85d2827b17740d9813d033106ce0e28ba706be0d6469c8cc710f206cc1eb413d813e36543e1813c838b027c6ca81c51a72177c6638385183618944388d9306a621d46c887cf027b181c4138d891ac259bc048409f90c6027c78b8ba6813f2c3c586809f10da502c9de83d31836364c6638d092eea1e543cb409f9a720e1404f8c1a81e70e143008c1a81730e1460d80b91a62365205cc0b91a12031e1c29467183502e640c83851836069405c8d6101e610146c785e51b12031c68e8ac7027a2e9c4ff8cc68bcb20641c28c1b0a2a5aac4b7931126161792202c38518360b1c0ccd41d1b2103ce05c8d61070a306c0d280f31b1e0e1460d86071b1220641de84051a22248438c93111b2254bc6778d9281e720641de8385183616bc2028d11124e1c3c99e80f30c36364428a819881730e1460d81a510322c3c58680b9174e27fc2f2d507198d0e161fb860f1b1e18546ca83c30bca364431183851a1214140ce89210a4214642028d611b12251c1648d9328d631e2311c3b31a120e161c293f3198d17961c28cc70c1e363c5878b0d148617946c943858c1e363c30a8d95161e2c340b295db174e364c2e694650c1e363c30a8d9529ba25bc49095db1b2605945d383c31b22500c0798c791ac20e1492a87b1258918563078d8f0bca0cd46c9460f9802364c2ffc3f71a9117961fb89468bbf4db45d385df1802364a2efc5df26ea306a2efd3c3024631e4a3d93eb1a1117765308d92833306646c445d98bb2177488b828b1f6d177614382892005176680f9133050a484a2e9c5d9271917461e48a468b8f515c78a45c19f1a419413b90568b6f3d7c88f8225242d16d613b918a87cf0f9c39896688b1316cc56b4199818e14c4283898f0bea06622c2c5850b1209e413d90088b1345048da4585a23a441c13f8fbc8b07084c2bf458180961a0cb1c457f91865b422bec58b0b1a1a522bbcf8b1de6051c7f043af904a0eba24cc4f3236e12647f84569a3563f9c139916a8acf2624165456589021072279c4f3231609fc7ef4563885a10bc281801084cb09942b1856504ce0a048794565a20a09d4872456384ca582414396e28a9315242b18fe105023fe22b1c28b04fe469a2a4d1a31fee0a0c8f2454585e64ae229fc42d085e0044298950a8a671cac359878489f713ec3c2452f84721e12280c37b29f113ee0ea823889f31b7c47a42398e62004411c44f78f62572a27ad17109ea4024134918889eb09fc1338fdc89e709a4133900a827704ec7428ddb04e6397209dc13b1cce09fc6eb413b84d2099c6f240cb819604ea1d6c1750759138e33686d089a71ce43ee846680eb01d497a44b985ea1e4a259c37f011a528a1d8c81f10be20f20cdc82b076103f69ae80fd01f6066a245cacd17d60ee45fb4489886e4a44243c35b069e2dca232c9432985118e2db893f26ba53fc244444d8cba00cc21e4437886e2d449488b5e886f10dc61c835918cd10de1a89291188d109e3398c5d09c2109a21ac06b11c65bb2214c2df1145109e1d2929f048212aa211c26f04e638d220fc6331c65107610c841888371e943c9441980525cfa20bc66d04821b4a1f9c66d04821b421f6c5c909490f6600893a70e7d0e567a88f33072a3d1a1e3c3c71e4d0f4603488d0879f19ac334933e878f455c11290da8117114c045845087330dfc36141dd8dd207721b8c2831d890dbe0ea85530aa21ba4339864e83df084cb6841eb841e0c7434381ea81a7034c72d8e6504fe37520c8cf03294d034e1b78e2b0be25b24069836f1c56153c2c885871cee0df40c88205046208f41208e491cc239bc32a87ef03de321c1d284ab09c23994738828b1ba907be73786831b7a012c1b78e2b1cd6120435589851e0607bc18e83011cbd06461b78e2b007e39dc6de85910b26161c94f830703ca39ac730866d1cde203425487ef045a0dc2069c36f1c5617bc069830d1c1e3172069ce0d032239841b78e2b007608fc2a785930b0e3174728929f0cee39bc7358e77101a15643f78c8b042e034c724419186de38ac11f83091cee0c1c706929f05f639ac0c88e5e872700f478643918cb2083434186a88717199c3b786d281a715442aa81d300ae00942f885ed01a602921c1c3891935067e240819e86fb17c40c34373809201ba1b8c48118e90dbe6ea82851cc90d9e2c38588867303a4195ce5104f90b7e45680a885ab1dec3b682d505be09f2194c0950617) (q (ReplayFast.packedGroup 6 0x194e26586238cae5afa267c653099e2afa266c4cd0c46484407186930d4b0624186936303091a4e8058ed11da6447c137918b29ea06142fb8ace8c47402c26685dd0c46485c7af80570a1a363435284cb0d26481c33895692686061cb3185f501ae546c28346a5890600a46b280a90e9222bc910893118b2481c338951a8bbb025c04a85dc8c47199c445918b04de107c20b911e899b3d7c80584cd0c464842266d21d099a1a9490b874f09063592352c0571b1a143490e8e4d051209dc88f918b082e0a4c94e873a8c67037485c462381c642e22eec5dd209516ae144911e8a5f13342679211092e481a208c147020d015e3e5805684a31a3c9b3422384a22d1a02bc41100ae14bc3d5815105ae46dcad786a504460f848fd85ab27d60b0c5e942238d4a088c8f590b9036a24245e0835119bd088e35282232b5e0d3431187210c661b12311d5af071230c461784130c462d22352c6c318051a4e26684cb0f81088e3e682228c6704b43e797188b571b0c1e187208a5f015c7688ed329e9015e20880568a3b239c90b442daa6235b428e8d8a8823069485c40578b561eac9c1805684a34d4c5d0422389120e1c8f54057a17206d4111842d0d4a1a4c16b91b700ae086c128863318a909463eb82d70d920dd4407873703e60944ac4858f04aa19dc20880df0f1e14ba319cb5b14ae296496d834d0d79086e3eb836d23d64c54113820f04361eca02bc05717920dd4319873680af33c46ab891905c21f5c631836d23d64c54113820f0c663d7c8af880b0626015c01c96c08d4b5094111442d98062d24a12869305ae1f5c2168bd30d920dd4407873703e656242c78303068d10b61ad836d23d5088e85c81b50d4a1f74361879902da088c3ed83bb02464cc42e888d5122e33546d8842d20151a9685c81b51692300c5f98c2f06be4edc3528c308e4336640288db08d8b33240288cde8d8734ec0288d548d4b28cc51a97608d271b0c60183f520ee47ea2e8c16d0d8916ae3e687ab0f9616ac39087e3256247ec1fa83190fce17443498d23155a2aa468f86a5236e0b243e94693824605b496d88db06b60b1c5968b2f0abe323a2e8d2b123f6354c56e8ae119e2355c0b68e8110321a9446a88dd236e245c4e987b1073a17444248841107609646a2870f0e9617cc41088230192586c90b850b0bd20ae434987b68c6734bc69d87af2ac618cc6a547e78fc64ac48fd83f506322e3c5068a0b177e2f0c35291b70592157c5ad46a5853e0a4414e82972442462c825915f0e2a1c6402780990d4a02ca3f1cc03146a28cc5f98c2d18620ef48fd83f506321f8c8db82c90abe2f4a3f1c29f05220a7414b92212316412c8af87150e32013c04c86a501691c862d5881f2a660ec441d86e30f5a1c322d5c5ab0fc64ac43cc87dd21723a0439092971aaa36b449083788fc72d246018bf3186227bc61745ab903e20ec2d5879921721f7411187db16622cccb8d8aaa8fbb342c0288d208fb7088c6aa8cdf06a24b6a111d79304451e663cc8ba88b57207ca6a8c0317e6207c41d879517ce0ee42d547d38abe31523e8c29b22bd1c865738d991a165d145d445ab980630b46178be7058e4df439085ab18511f360da90b88f9706f485c47c1a43a324490343c98f820f246938d5a8f83301461a83bd17e90f261e183c919e51ede3a6874b24220e2c90b47b39ebe447c095915e8f5706ec85c479980a22f023c9cf871f3615647d04789993a42d239ed26b107e1f841e6473984f641ca39acff7221a09bc8bb4615a16a185483947318422438a396c52909765f7c9e447298dce5552392d11b200e09bc8c3462397ce188c3924727a34609ec88641398b2a164c09c4725824e0d7c5ff84028e3b1f1c1a987f887cf1694269926124d65c6c1f389428a63003438e40cf8a62033a391c7c706a64a12200cf0f25061002390c3532892249238ec4bf2a791bd60938bfe89ef158c9f343998f660e621f3c82f0de9033e06783e6890f21bc27b435d86ba121a244c3f7091106b632b81ac8e370aa4414407590c601d2226c4cf089912e641684b888371f4420d4179805e05e200fc015003d176ea9987250e521cb400892e484af176c12b455f86fe157a35fc7d30d7d1c5e10a881c8df320bc3fa46e187922fa236ac3f71759180e5a992ca8af315e4301442d903209a41ce41a38a7a4aa207fc1a30eee03fa063c42d085e031a362c3bb11b515e62bc88468d870fd430991fa8d5f0f5c233446988d20fb2352ccb303e11a7e98b83d68d3749e4533456d889215b233fc35b15bd19ae3eb836d1019192e17e83ae8c87010c25346418d621e12235c53708d518ee008965c8c6710cc90346038c065532318c3c31a3118963eb85c510f6202a311c3c107862f9a30ac2891f31183e31496370001181e38d871d123518161de83788bcb209454d409186a20242222c4eb09ce1114a7545df8e32334a2eec2932315176e0e981d1049d174e40f90e7107a20ec381971b13e516963d5942688bb1174287893c8a4f47ec1fe91ea89e319c42534405a09e42c42ac90b687c713cc8db43df903e21721ebc73d00224ca21eac0e109d50686306941f0d8a37341f7885b03410e16be78d1f2f9e33fcbe785171a250dde28a8b9e86872064688425386d6056a0e2c2532e3e095204fc2cf013d05f65b4817c836f) (ReplayFast.packedGroup 6 0x22247b980f10d8a488a0abc03102f60154339824103ca00fc835800b09f63d7c80580290bba1dc401e84c705324b1c11d971520960db423a804923d602a40a38393115d0546018817b00aa19cc12081e5001a402c27d8f5f007a131c149828f09b6412c8af882502a220ec47f830908ea47ac10a83d88063447c0189694806f199401b820b009611fc1f896d4806300f402a911f047a457c91084c70526412c027900b0bba00c405488af1156223c45896df0166082c27781571ebd08f61479694842f0124059417ba442015401e921d02f60bac90e86dd098e08f411f8e5118ba0a3c94f92170ca219dc8af92070cfa0a4c91181cb084a412c02782f3042e47ac18382fb056641aa179c7430dba15fcb6a42718512402a0bdd221243a05ec13882eba31609dc80542719ebe015401e84c7051e457c13892170432402c01482eb0c6509c602a828f22be012c0e5803d098e19b4120900b03ca4a7c014803f240e41ac21282932096025405488af111e24c444696df1ee603c410a922323ba0bfc8f5417b9ebe447c0bd915f2442082c90e8271231600b432f82eb0392412a175c29300a905ee90e911f04e205ec8c542b3a3ba0ac67b9878d2b7505ee1478055a36e0ac42d584292422015489e803b0ce605ec90b875503ca081411a824322be13cc156904b03de3c0c47c82cb0556149a0bdc2b32279015621492110b560ac48db92210ac644f41f186730076079411a915f1ca2485c0e8900b00aa412c27782ea80ab015404e802509b605ec179882505520eaa214c5ab056246dc01e84c709c2481c8058033227a00ec33984f31ca2079490b823522be10a491082ad2096025429781ee88530ac489e85ab0ce600ec0f2823522be081401e900b09c2481c01984c7085218ce82580950b6f5b7c297c89d015110a606a82b0883319dc11c42b39ca20ac68db803d098e3d7c89e85ab0566484480584f30562485c115848307b2412c152841922bd0f66014809508521fca158cf5f007a46dc89e85ab0566484427982b122be0f640cc922087b30844025803d201600a4263874d294e23944758f03115a229c47c80a90fe20b2c04a847f2096481c154929f048a149a158c6e90ce6074434782370562257c94f856309b60a8c32782f5036e1392159c67303a200f426384e1240e402c279802f0dd20acc9108765055a412c0248095015222bc455893111621c4c90b8689016613b415583d8856700f480584e1240e00bc263852f242e1dbc159915f00960844a5388e511d622b445380a900de01ac049847509b6209441d830d20d6051c8f5824510021b5a159c6730d1e08dc966895f02a2136a158c7610d121b8c33981d1056608dc4d7927105620f622d5d1b7243a0a0c805457f91ca25b437f45578482105c1f981e5253e11d43f287b1007e481c911890320d514be3a586c28a571d542bf449f80921136470806e882322d41c9c8a500d907ae3b2951a80ff00bc32b83732c6e5b8202bc0f9004900f602b807f240e00f40f594c5072507ae03f920700ae07ac1a2d4c5190d07ae03f9207007a015c89e900b0ce211d488f8f5f04de247c8c592210dd20a4c4458c8d20961d0490b85b70cb219f43f996370d5100f603f92070856015c0f5803d047a0744643807b068908f690e85ab201507ae90e900b03d60a0c8db41eb80ae01fc903900b0b56321c2de867900863d7c01481e5046208f4af7811d03d6457c8f5830320d622f438b91dc868b047495341eb8aae026c08e91eb082241aa03fc05708ea402c1a2844d03a200ec24f91b705064874339852f0942485c32b83e303ca5a34102807f046a090c295876522be47ac0089221254e5b84180898523ba3c0c0f5452fa01648441f18e512d1a485c3c28633055a0254825449f889a0d1424f921d09f719cc62e449f889a0d1411f8057201614bc27d92110942127c90b827718ba462c33b8b35051e488c02f915f0ab241ac18391eb1012085c5578c7e89f709dc728918b242e0a4c82584cd812a18ca226d13d20160d142d5921d223e1774137918b0dd2323490b863302ad0d16218805720163d7c22691b7227a0a0c90e83e32d1a1d041a286e90ce6074425386b30ec2158c232444da016015c266844d09f6038c35244fb8bba10c423a9211094e086c3b882410cc25aa43d89222889b13347af900b00ae11d490e865d089a24d449b898b115209dc8c5828f22be13ec90b82190d061fcc354904b0e860ab491044fb8cda09040f2803f0ae113367af900b00ae11d488f86650b5648742ee821b24221ddc137918b11160a3c333915f242e16dc20c421b89965afa02bc057099a194c10d86bd03a200ec33983e303ca3944374853f00f21194acd863f01be13ea175c09503de013c17546c58606477235ec4cd2279015e26686bd00ae48447af84cd236e402c141921d04361d041a2c76f0eca485c36192208437402c26691b70506487489e968d09e5015e8058f5f099a015c28680e901de06ec0d281b50d8a1af43a091b708fe132c6948c0b172e01341a28d671972086c90b822b11f6316210dc6c9043631aa362c0c91b191b0e1158269231600a424086572dc216044c5915f114e1fcc152904a8d7b481c349c79f2279194e80584cd236e0a0c90e415781c248420aac15702aa0622319c47d0ca5133631982d70999)))) (q (q (ReplayFast.packedGroup 6 0x1f9c175482fa4120a2c80a47e78fce0a1c1458fb4905b47348d7828b1fd520a661480511b49209e2cf858f28c520761e68815852a09f2192c3251a5e351428b8d528437198410d47f5a1ea0a147ed427184e2447c7df828b227109c63fa827124391fd61438285204d1f9e8968285202d18563f386148c8f38ec71e85f88c7345b47eb827f2305066e0ba81d503ae066a2a8c1d503a2582a2a6c82516ad14fe491935d12424c4494b944d14324fe2217c01103aa56fa215c28521e1031e09683bf0b4e1fd2062d0531b562ac40f24023824e0d642a6402182de0312009c83705a10046008842b0a7e004c3238639059e1c340f280c68037038c0c44011885614fc32386390e1a00443058013085e1544011802100362054168481788fa3d9240ace291d25204e15682d0818f0f34063827c8fbf1cc430c43998c7603921b4c431299e157203ec1b52cc601f2178c3e12649047e1ba83ef03e64aac3ef836907320b3c08f82f1265507fe0ff89b48b9703ec1ab8125132a078e0f1855c87a30d6c1e842078b96081a407c1a71505201eb1688c718bd1fee43787091db51fd64d494028ecf4c94153936e87d70dfc3b3405383520fac02947f197fa013469f47eb84323e923f4c7e91ef60a2c81b47e9850e0a147c147e78fce0a1c1428f9e8fcf3e4414590788fc7099c7c485591fa51f7613f827320aa15648b547db851647523e9cf951f3209e47c8411f87ae047a3e8c66d252515fe62996910afd031e14a8293018d1ece3d98bc48c77032431d47c590062cda215c42b268e00421e5cb5900ae1f1207ec3cb01f91f368a791f104323d3a07ec0fd2b1d1f2e18b80f706211f062fe95e28e6317f42fd805e840f081c3e088ef0e61081e3e08f21040e3cba3e0cf4511de44223dbd72f015d1ece0538baa8f5717eca1443578b66048c1ab9654822f0a0c8d64039822e056c01d8039062d1e6629b86d68f0f20cc56745cb900a25fa1edc1d727fd032e1ed80ca86ef172c28c83768b972ecc2908b9888d311a428f85ca88d32eac28c8ba487cb1b1c3c341398a5a11a209bc3eb0271014e029813716a9047e1f2811e8e6f144c547421b88fe086a389c3590e25143e1ad8736885b10b428746c38aaa1b0a03fc22b00fd11ae2e4846a8a0321cc280441b9042106a222cedd0889030e06380c28b0308642c04427884e321a353c2130d4d1d9e25c85e910191d9641795708ec3582c26d827c8b9714445d9403d8b9600f20d5c3c303551536b3a89eb0a991a46a5894228c2730240268d5c8baf1a443c24181823206022eac35f0db906ae49081ab252e4c442eb85d51cd115b69298bb8856f0324b0d4161a0ba47142ac91d2826b169cb7e411f87de0ada043c11f0b7a15b201ec36b026a045c0438160805700ac01e40ad8c2602b21a1c3bd0685072633181c88e7720641ce4737828626041aa8cb48e4318d4b324717979e5bd462540ad815a5c5c65b40ad815a1c5a09bc2ad2c99032e09b80ca8e2f55f45ee47138f8e517a0cdc3e903351bfea8381148dbb0ef484a45d182461742352c981086d0f8e1f186a48d93073ca9e410f821e4a92362d03b04de40ca32fc65f1de906b601781ac8a1f36346be8d970a1e367a361c1710bf107ee0fd92e48d7b5e4456746a5a4123d5424091fc885b5acc216465f9e6609bc78a465da30609bc88b465384d24002319c3072c7d188e0c296732c31177671a8e8304f6378a2dbcf8d1ffe1564804415782ae1a52211c0d30846378a2dac7a526e116ae88b900304de460a2d0d11122fa09bc7fe457f98a63e620a8c151235e468c1168f3a8203040487d8f3b044a46ba2b8c5a128350b6e8c082db200115be06b90b48ac7038c85a455780961fc2297cfc11fee085477a45278b7e17241d2452581ae26ca279d533053e4f62267c68f07e510a63368f6e88333ccc7ac82771de90fc6420830d0ae108261048cdd22950826104820b15464432104cf1504123d2a1f1c3e323fe120c7a943e388fa11fc7ab43c78b1a2dda179c2f3078d0e4e8238f7f051240ca17fc2891ff90bce179820d04323c52179d1171eae082c8ab42eba41644541449000856702542674159a5ae498c2b7415382b2054c2d1423d83a2106210fc5250d9d087604a823c83fb06f4b0f417b8b2617bc42a409b8136321a0abc58b100d015e0fe805682a305447ab822723c5054611582291e9504060808f150456445a080c21f043a3d5a03fc48100fd01560ea92790fc100f60a381008063015401881570ece054427d86731ebe0acc90b803d04321f4201ec0550062055c3b381510ce60acc90b84fb1ebe00f4263900b0bba00a414d915f009605ec2709211090602a4967806e82f700f426380550062055c0a884fb1ebe1d9c33982b3242e0a6c0bd915e85671a242ab4151a23e402c0a8969285634a7c275417b833e481a0abd21d2016015401882950b69054602a82950063015401e84c7244205ec01884fb1ebe054490b815722be086480585dd005214bcb76423d805216da0abc151242e01540bd803109f600f42638231253e402c90388e70bba188a0a8c05502f600c427d8f5f0ce6488401e84c70482402c0f2929f0bba00a401f920720d610940a8918b039a1b7c0ab915f0d0e012c11e88e52dda08548f5830905f6488c8ee8661056108f60e68425125e) (q (ReplayFast.packedGroup 6 0x69e109852a810300bc0d34077836a020403b87e70309075e0eb878f0c11121e3f385f8823f1ec44378841090e0f6c08f42578a8a095a16cc1b505b105666e8815883a70f6c672405783a6015a446cc91190e09f243ac82111191a9644688551079143eafa92be89130ecc96c44378d4a12242878436888b075431e86450dd21112439d29f2d3a13aa287c50f1725219603080249053139c94e83cc8baf1a3c2eb480f88fa120c79a826d1e31102e0de840a839f1394b4e85f5039d202642684b88fa7046408580248e7320243e9827f0e7120263e99091050a41ba217c10b023210ba3dcd01705023fa21bdc67306f5026636f809904b91ed602592d1294d1ece23f83d88df325e447588a70096120403746f59b6a36dc2fc41299d1604a227fccf519e201345f744c589fe1312342c2ad01d50be602782f88c37120423e8f4e866f146c2888c0c843f1a2410f873e85770cdc15d45b58c760e7a233c84b08cd118605d84611a7916a608a8be70a422f7a1cfc1f3059e0ae219bc3370571068642f81a086eb07cc16783750d9a0e7a2bcc82900bd0f9616b85c90d8e150c1f285330e0a1c04448456d8b661a121d6c8250759156e16781e48a030dfc2f4880888bb37dc13f8e9e88371d7cb3c861a87bb161c2a988b886f719b43c041fd8d2a18220d3c657090216020c0d2f10ab5032e0658601169505ee10a91428197032c5e38181066a2f140bd87b90f2e069a0bdc0cb178e060419a8bc502f61c3c0d380cb178e0cd45e288630f2e536c2218b4503fa1e545dc8b9f1766256c5d5417b81962f1c0c08335178a05ec43181a7928e02ea0bdc0cb178e060419a8bc51722207c3068a0f155651a40bd81150b1a212c37c8b8307665e0c4c680ba8303032c95b8bc681970604065811483034fcc5c18601169653ec282811512de0f7420d9253142a02ea065c601169653744b780cb1722210c0d78479178a15ac2b640cb834e11740c0837b0a0204545e280cb2bb62d2a280c45d03020dec98d841b16950dee50788730b6a44943d8850106f6157c385811f27c21a2c062868f2d890606507857910e6060222ec45d2b3e15e60d3861107ee1eca065ca0f019511764078b4b1022069a210c7b124d5106e1ee8bc508362e440d385fb009a5634b398b8288372f1442183f7128e06ba1eec84313722ee41ee86112ef206ec1e943dda9b602ea1e9d37d0ad6220a053cd3d014e35621c0c5bf0f6a0c4cb83831686631d6492941af817630040d741c7a62215e205ec0bd09ed07060eb81d102260e0418741af817606f405d81a7035e36cc6ac92811b06102c6cd97791b5210ccb8e8601186642c41d98d25273e03ec2d4895729ba4fcc08a41afacbe38940d794db185506be2058c1f2502304c51b88752f9a2a9c61381892b0603ec5eb845c834f071c05d41818abe4494280837b109e107c675411f93be1ec407ec855107502ee05d81c101762cb407e80cb82de069c0c080ca81fb03f468f8bbf017630b4091811f10e621946d6947b1b5d047e07e811f01760cc40d781bb2d9e1d82198c11f084202ea07ecbbf0176567c1e9880f2b0a36b46d78c2d022a0f7407e411f85a602ee6a980bb191e1bd4616841b1a3e28bc4dc8bbe81771bd461683311aa64fac68f83b3017636b4bc986d5177d02ee05d8413177d02ee1988d5327d6347c1d986f5185a05b41dd81f301f22cb42e893310582235446e891713a6047c6d788190e76212412c870f057218ec05d81df0ec11bd6997833088374fcc198c3310c0230b2198c1151372354c5df8351300a354c5df8351025a0efc59681750dea0b0498088bb1b5e3544ac8833101ea36b40f382e1075e106c3d8837f04be09842f4831304aa230e085888891772cb41f493d907ce36b40288d968deb354c1c48351077e346c2038daf0dea0fa49ec8dac917317a4447880c8c630ecc31848ab97f60ecc5f8489f8502407a271c68f09c522767ca82811f3d1e4e3c9816182c209fc1338ef08f27227413f82730f2522762bb82671f9a051c7c447e39dfa404c7e3819f20411e4e8b3814720a9058677982731e6101f603e816104fe0a0480890250ab23e3a0d7c307061206bcb1f4405880a1e4c1399085209a156484547dd89ea1f74a4885b704d2415c2ac917e835f0c1cbbb416182c20a2c0d747dd8fba1f8c0d747cd8f9a08541169160912f00b4226407da92216dc14190652402156490d4011802201f21e5c0110795032e00880ca87d700441f541fb802207ea448c0112871015e008805680ab004402a472d80221cb21f3c01107cd1a6e008869a8ba700442e9417d802205f2232c01108c9223e008935a819b0044066488d802250c2444c0112cb122060088b948abf00442af40bd802202f212bc01104ad21fe008894290fb00445da46bf80221afa43dc011153d11de008847681db004407643a980220ea243cc0112e3521de008932090eb0044acd486d8022596a435c0112ec104be008812e90d300444e045e9802217a242dc0112b0d216600889008e6700443994855802250fa428c01128c9213e0089472909b0044972484b80224e62422c011254d1f9e00892748c9f004493046098022193a012c0110049071e0e3840b276218249c088790b0e53d40c481850bee4d8c759830d159e15fa02dc05b04a903ce0798cca85d7) (ReplayFast.packedGroup 6 0xe0472887e50ef2123c40182d501d2246c15283490b3e140c08389651a5a2e346308069000d041e1fc893907fa05ec0838f3a8de30904168929d0de2154c322826301420c4c3c8973702be17e2378c24105a207442f486f1107d25966a58d430a22017a3aac7550d4d205e2c695588ff3150429d8454898712e43044239898608e231fc27f20410b6e8e3827f202509d616d87f9051609d47ea45458a8a001a31bc6370c7e1b4a121c2431ec64894240922a8487090c7b08483244d090e23f8816816f2d445e78c6918c6059461c40b584865cb2002c0b5000a02da4add1b5050640224acc1b72539255e13f8efa929f0a041458ef28d6346c4909874b243118e631c86b085a70b4c4a7895192a2255c13f827320fd255e610909092a325947ca494f85a622e444e494d9006168a44ec89d216a426c13f8f9e913b2534145889c929b42441418f98929320dc13e46858d0a1e020ccc76b0331250e15280e892833cd413b8ef683fb16442a981fc800324dc4548000927b012c9688c9e92775bc45e640b1812a02c2488c6cd2afd0d1e67b834689c708dc27143658ef62014bc64107a35600bc82c9491028e041c488836487f30ffc1fc91bf1fca46e48de905b18a23cf249cd05f1ea247e48fb91f318a23ff2261c4c3204e0a0480544c3850609fc90e419f833e4522157c17309860aba256c2b9095a0ad247ac2a9055a0f7a2d0c8f50b4124960e881d504c9238e4718fe890af49b442b86e31095248e43196a491f717cc28348f991f623e2321c03b0c85246e33681e5007e2532473c3e92ed9235641287e08fe30e1c21b85ee8fb71fc469d4735a42244c4142901c88cf58ec7a4426183aa0984233464187d205d43b28466875f58cc14883ae841b08941068f2c85ff1f6c17f828b050e3ec217fc2ff2221184e1428df68bdf190439a45c787820efc5ec4587a4d60c34b3e455f8b8e08941068f268aab438489982191e3d122e3098d56878b0f142458277051645da245cfcd04ea23521e2d1791ff209cc8f2438d871a122c60383c519690e362458cf485673cec7f191b1235e40fc15991aa82f73cec0bd91a286fb239c2ee827f050a38ba1b8d06120c6132c7c642cd858e18c2066c7b107b6157a052c37d12361cac118803f09f6074449280a50542074448d84fb007e1cac1188925014a0a742c9891b0e5608c42ca81d1007e248c49280d306e20c041a385ef10ba0e3416685f10aaa165406680ac871b16442c985950b0e0e3475840a58be217b40524925846209042c8859306de0a5434a4923860217c42f797271dd9029605288648d57109401a81ad195a24b2133c267061a0df2251c63b01d1099e1338371860e0df2133c26706020df2133c6ab0582099c1b889230502378a133c4a3253e1aac160854f190e16442c384e104ce034c1b786bb2a55248e16083711be11aae25185ef0a9e16442c386ab084e20fa355c4a312464a7c10284751d3639fc73d8e950f1a099c069836f0cf61aec74887ef0caa1aac950879c924717bca8144a386fa0c0418683070b22161c251891d095213ec48d491d8cda074a48dc37d061a17bc41f44a386fa128c39584a586e2378c6f882811bb1128e2c384a30b2202342544371894a0dc474144a584fe0a2c74a44a384ce034c1be830d094617bc2c885871ca2129441f876f2d191fa613380d2894714dc25142678fd2378c1338dd88fd309cc1348e82894716442c384a51ca2128a0e1d771094a167c0e146418c8209cc3f4490184da373a47ac90121da0a1447a4915959e20cc89e48e791ce1772487d63b2cfa061c2f88ace8c7318e41398269235d24263d28285206124062d0827311e923ee2b4826904fe45fa47cc56904ce3f4a358cfd70d62400a47ac5a11fa209b47d848ef9c8a391c2fc48e79bb209e46e7472791ce1c9c142827f21f1239e7f08ff704f23eb2471d1ad050a44023fac2791f65194e8c0865323591c963fa872491bf237c75d8eb912091fd63fa827304da3eea470cf1d04da3ce246fc8df120a3a3c1338e6c91bf034c1338e8c91b70b4cb0548d98b164d52320c6411fed1f6e891900d050a47da3a7c74f0e921f6a46ad1e504ee3fda30dc4830c3647ba468c1892b4a0c3441f48bb8ce6224245cc1852ce605cc26d489190ea0792062c2630c6a19140624875807e0622432c5950b22155443240618b16163c0304867a0e242a414390a090b3484c7ac822d23c91fe680b827323291b1636287a48e5719cc66545ab8b563f5c14591988b5709d4139901e885716ac21582730e551fa68748fcd050a45da3edd02324320a1489b47ad9d8a37c41428e408f4b3df47bd826d1efd1cae1368fb68e471b9c9c981b28d63099c7f546a584ea409a320cfcd04da3eb22ebc57f159e1852215c42b1fad0e4e3f48392847346dc3ed8ff082af08e419686b10e56175c0ab42398f4a1eb435282390c810cb641d88751081008e09384070e4624844918927121625ac9ae933d065a1fe432a802290130f042038921124e4c4499e95fd26151f56090966704c91f361ad8cd68bb7219c40f85db10751e3e40f885f10b220ea3b3c5fd14f5178e09183c3080e4ed449089230bc64c449ae8bbb108d193632688088a8b018c3e643dd87b60f721e9d4db07a5055e3ea815687cb21bc1f240f3860e03ca295c3e10ecd))) (q (ReplayFast.packedGroup 6 0x476a001c27d0172411c8d880b1015e45640e5804f00060814108820f04263d648f2921306120c1c8028095006a480424d96ad031a1b5a001c0b9208e013c8d8800324325b7c47288eb115a229c45b80eb0e9a482c06a8f59241602e482380b1200a039404a80290fe65bdc059847509da06442a340eb8172411c00192192dbe23ac45b804f01d6401404a80b309de482c0aa819901aa3d620ccc0b9208e000c90c821d098e1bc20aac0b9208e000c90c804f2dbe23ac45b9005012a02cc277920b09da229c0588e511eb203943f9821d2dee5c12075d1b10006486405c9047253e4804b6f80b111d622dc47288ad009e401404a8033016602a427684ef098e482c07592130cda39444488f59037a5c0c3da40eba00a4a7c90080330df21da47ac40af816203ac0aa80af033231cc128921303de3d6409581b5216907be24081a7a53e48020ccc0eb02aa0b4415191f70172411c8d88003243202c47618ec7046608dc11a81f323ca484c7ac80e9022a01fc286832306420664900848508f6010c33c87f912ba3c2c05d40af81d6055416882a3015e08dc0d340af8172000cb0d847523ee401482391b1243202c464284ef241614dc2a080d518fa039405d8f590bfa06ec3f9861918ca228c4b983fd034a06d4497929f26ba47945ea80cb240202bc18481312435055600180b11d8a3b24358921d09c608dc33682510b9220143ff87fd053a2662075c003243246c4058820501d61d34358920b243a138c1288805094247941138f5881d708148d880b101d60944909822b04523d648f28155025503ae00191b1017202c4b0d80eb243a03547ac822b044e484c8f2880509c503ae0019219236202e482380b1241603ac27781bb0586351a0f4cd150776309a0d3c47500061ac490991b10162023411981f31eb2479408a819983320d4c1ac88c905950666307862906a2159a001c0030cd24562001d0b50172411c8d8804f034e037c13e82d11eb2084400188a11e0607a415591f7064e0c7c8ed82fb23c9000e0cc81a705a209f480280df1eb200a48d882110d1202e4823804f01620dcc0358475085209148f2814720ca07bc00141a7833202e419c40038cda084405c9047009e02c418683012436476c18e81e911ca23a447592ad1226229c174836300061f948cd837283330b4485a921303323d648d880b9208e037c905900504fa069c26692010cf202d48f281ef87fa0aac8fb4199a36202e482381ef11d6229c47288ad0426401413e8029012a1fcc2b2847524021e7c0c8c4c7015102e60cc80b8817f08440258434817342d40688f59200a00a42b782d1241646c405f920108fe02e205fd0b501a23d6480280290ade0b448d880bf08ea02e205fc56f05a209f43cf83a509ce1bcc04e93af04c502e615282ad22b2486410887b48163140c16080b9017e064405840b98172480405f8f590d4a4874909877f0ed646c490c807f208e066606c90b48323250c16840bf85ae02fc06ac0df216902fe05f832b0f0102fe33480b18162480405cc2d703224a7c13e40b1a2b202e47ac80bf0346484c05c8f59236202c482380d101aa1a1416840b18426195c34180b91eb21d0402781ef0b061a9c47588ed07ee22dc4b486a908fa482c06f90051c4a02c205fc55722b202e47288f58806b109417d8307017e476c83280f1006a230205fc309060e02fc90d40b98172084410c91b1048e484a05cc19101720b740cc8475072248043cf85812426120c905921d0efe09f22c0c0b90f3e155e90e877b04f90e463a0808108fe484c352920a85bb00bc0169201253e44620ccc04b0e8201bc45489690332484c1c88581127a446432a921b06120c0c3ec41998332091e3bd921c833346c43da86c683230b7413e82dd01721d041238f590322484c0cc82330de245620c8c2471eb20b7416890052362081405c86cb046e1e7c8ac92010d4a482c074847f055a155c90c819111411a963bc921c8333091c7ac82dd05a246c405c869704aa0a9482380e90a8648743cf81990d49091e80280b9011a091c3cf921324021da685a80d101be411c266920a8de3018c909820503ce1a0c040897904aa4804476879f12d211d418486a90caa486a363d2190ed24872352d20100fe486205cc0b90691068e06e90b4817302e494f97ae81730b740d1921d0a7a3b1476482d12f5e55240cc95c100861e0405c809d13864ebc93b41a383a200ec35280790fce061c0d187d28d4b00ec29e88728cd30a9c168463dac3e20ec3139395124518de4ad921a8c4b1894b4746339e260a14779462591c609e413f8fb483fb164c0fe452590de047c3d88632817b02f421643ab8b2e1b0c95e41d78cd201540eb83aa8a070b5c8d844178f5a0a1c1458dce87f301044e1434985ae09f214ec1e5007e0c4c176800682930f3476d88052cfa001a062c031069246741458fde800f001c16b866d0de207940068007018a105c31e8263062618dc55b868d085208ec94f81490b8a200c955829d0312038c70584eb0a1210b21a4c2730d4905260a480a5067a149415f40c58cda074435b80c4820f04541a88460818b215441f40078de219b40f2800d05a203143f094890fae46a400385c90d8e202c8928a150371001e11c866d0de2079400682d1018a098c31e86d30c4a56a43eb831929124a7494f807d0a92) (q (ReplayFast.packedGroup 6 0xedc9ec8ccf0bfa5cd43db432b8d821adc43d42e38f1e2dd211bc11b06b612d45ba422d8236055c0ce810d1372065416183c30356101c1a6835b0ad6108408f834f16da1bdc08a8d2b07f61c643878b67056e08da0cac1bb03162d8c19a80ad06b616cc09189a90329089e1e18338833b26e40dd8157033a15ac657419d8376043464b81570236067450b8114833b06ec4088cab16ca17f40ba851f296a16cc3db8357132a089c116879505c6106a0abc1bb02ae251c65a4157821a046c0ab81bb128e0d746528b7302ea204466685fd296a1eda0abc10d036a1b549d08ca4821b06ec0c5811b033a055c4a3832b196a2a24ac685050bf617f44638cd9199a00440868b73198657743e6432b8376067408d81570712062c056832b035656344dc811b069f17ec2b5873116da1fec1ad940102290cae0dd819d0236055c2b596f3195d067619a811b0376251c65a8a8903160e241c6816d10d60454164819d0022532c66c419d837632d40c58b7306ba57749da41578376055c4a38ce682af06740dd8cb703164f8c0b68156833b06ec1618cb682af06ec65b856b1372336c5ba85fb06b6179a0a6c85f2659046e08d86011795046e0dd832b029a04546218c39147e251c623878f189206ac1e1811b033a30dc4088157187a0b043b3851f080e1bf44b78975069a10ec37584d513421c3c0558c3f0ebe1ec4284869711b106760dd814d022a0cac6218c39147e56340ce85fb0bfa14846208c3d021a30ea0abc1bb147e0cac621814d128e311c3c78c49023630e408a8811187a1d9c28f896f08761bac26a870f015630fc93785090a0e30ec23884c110fa310444682c71509046e0dd832b188605344a38c4718720454286819d186e2044b3e8c3d01f61d9c4b7843b0dd6135438780ab187e586c61d954318821ebcb57811b2ad249aa0a6c1bb0656310c61c8a3f05ae21ac62486011796251c623886f03260f940ab8c411876143429e819d187a30dca96814c867306ac203432b865600845e5432b837630e460081bd09fa311a194c283051609f42a1879f236e1de444e811781be03641594071822e01c4001432781c615fa190c36b1391004e190801309310c860dd832902be0c3419081bb06520c9c94f85510f6220dc274888307ce4a72194c94922790c9e193801303760c9c3dd81df0612057c33b85510f6220dc4188883094a0f9c94e85f909d2139c22b8495092e09540fa87e6864f06ec0af830d06421262191c45d1da10c864878238833f0b6c3f1827f1e8a067c8e740cd86fe033218fc54701b2142a07ed5bd10021adc07e430b9f860a2c8b142e98c6a26da16ed29f060e0c2403e42d3a53e22ec5ae429f89ba4a74168429d8bbe3382132c82b10ad0946145827f23a1091e13f8283000506ee0dd82d2846b253c7a14217854e52241a08015001a0c04422421399ce01345f641ff83be321c08e88448347467c3ff8006822f068c08b900083470a2c3dc4071a39209fc80b402b805622fc0384155834605520d9d6c9107d068e145827f237905567fe8fe505024032076d003050620b2069cff30506468202bc8db01da1ec42b5960b01a60f6c18b8057109e04649b181b3030a038ca9e40d381da0cd41b68601034605d4325967c80af103c06983cd10660844076960b066a1ec438183db062e04643e9805709ba4bcc714816f03460ea443480e101b607fa02bc6011d0e03b43d88317022604641e687030e160f6c44785ef06221f2c438883301a6582c19a8155081e131c3e98047042e18ec11a805703460e24b3985e502ea0eb4396869b01ba3cfc14f829708d61c9419284ef09f208dc1098c6c846f0d6c1a78b6a80af1ec41ed83cb07520cec02b829f08e6253434a42358f4a1b14139890881db43dc300840b079a1c2c0aa88331106085c0c7857f2c16239c06e81b501c61fc47438b8107de46a407685a1278e163c2cf842b09562f5c19283bb0709085e167960a8427084c77f8f2306523bc2109c47f1fa644fc10e903c842312fcaf2420f82fe15fa0fec3d703190556384815483df312c5e78b5118c60c942b641a78e2e234c49d41a3815a0fd42d040d381a6108c13989008323207c0c841998816061c422938516d2113c2e7419190c618f403a405d88e6168c02e8694831b212c1ef415585ae0992081c801100a2102075c1fd0bf103568098273232102e67e08277227502c6b7c80ca815f13bc10b403588fe132c40d87f28007000c05880b9208e00d41e68003051e456414a92192232401404a820b061602ba01ac003015e03547ac8035200a000c05c9047059e4a7c90084cb0f6503560d18002806b000c01a80b183463d6201ac2050172411c8028095000601240148035242619b40589185051e0a5494f81e522b24864900800d007e072c10a8687084a41948f2830905f6486c8ed866101e21e34a4b88950db6241c1c18262816300d4909820504b202c48ac821523ca0c1c83280d50612486c2ac81a681ab00d4909820504b202c48ac821523ca0c1c83281cd200a00a405c90470092025494f830924020bec90d842523b603c444288bd125a040c0348130816319b400180b1099e079401f81490ffe487201ac063040a02e482380030d2e086442c9159051e00d48c240af8ac6482a01ad29f06120c1c900921b20ca156435580f105f6) (ReplayFast.packedGroup 6 0x34d2171ca6904cb06ec2058d2900422fecb7c8265170d0b260dd840b1a5200845fd96f9170e0cd4132c40d1a6509661f4886312461e5c3378264822304440c440cf80a2033c36a81b5125628a40088c0f0bf6268c9d08bf0819f06ec0288947019e08f63008b46819f0144bc780cf0c022fc49f993af17be0cc460740cf837654bc4e8933d108601444d192530bfa033c5cd8b97119a0f4a067c819077a27da061c0c327ea285c07c40c38fca4fd40dd80f900a2030c06782590376014407c80c3019e251c11e8c0b0bfa12bc5a396870eb24fcc5ef40c381f2519c0dd8051018609664a38c16818701440dd87c3042616c40ba8947104a12bc5a3835f047a302c2fe83372eae12c43e0888712e225ec3ca869705ae2514494935724d61bdc3b187730e0a135c312967d04b20614183872b076e030c068825684b3100c13f8406847b2094377967c81870f045ef82d7018503e60288d871606180460a80f9053a00440da87311af2169cada8cc307c20b5c19040f980a230545d08165198608f41ad80f8847b0f0c028859904022744424870f02ca330c113829d1ace5ce44b786eb015650441618c74846f0d445d040f9a7d631d2041c3b3152a176c6814051837634bc11b8c1101f235fc0418cff00a20a746b14237810649cc64040f9837634bc0418cff059208dca338c1081072bec0418d8101f21e3c6bf40f9837608f405d80f918220adc697423d8106360457d886a81f3020c6988d808107020c3008c10810706ec69780831afe54bc36a89d1173a4b8c9984083837605b440c8d2f077a210c57d89b9173a0bb4b8583b3145e18c4a7d86e112320d3463882c7197e245c17082e3017603e41ce8313061e020c12c87a7047a16d2176cb9d01f6360411b8cff2662235c9ae812307864f3c2b98cd102960d6c0318c7105c708dc67f8d8129f632fc99888dd13a654bc6bf929712420f0c1bc834b017508de4dc8b9d1b020b8c05d82c71a3608da117c2ed06da0f84178822f08ce097c3e942e3853a358c0288a171afd0a76171829d06710b8e40880bb056e0b8c6bf4339902205d40c281b5173a061c07d8d81065635fc17187fb01750cae1e18806853b204429e82d707d2239c3978261053a0dec38390fc85c720440ba8185036a2e74171835106b632fc9f58c7085c7204417183c3077e36049dd8cbe85c720440ba8185036a2e740c380fb0592360429f972285932bec3c742b78376251c36a8b9d053a536467f835f02ea061c07d8c5f26ba5e8214ec3bb077e33fc11bd3f3197d08b60da807724c9084e1098d6d081630046af8d7100a200846064213842618046064213845a33ec14e8d732b1a17f41098d5e845b08b45cc829d1ae6059411b429d83760cd44a38d70845b05d414e8d73045a35c40269304853b05d452f93030e6211bcada8237a7e632ea116caf30f1d084e3008c0d040e35c44088cfb2de615ac6b542078376251a0cec351101104b609685b306a23a9a0cac8630c4104ce3b6876f026506468d68f3b08fe46aa0abc481200504f60ba977c8267481c7af847f242104364dc81bb02ae043408d8195026606945a18191070e06ec0de81a517ce2fac09e8bdb033a084c05697bd0911067650f886b022a06745f2947d298a2f7a0cec2c9033904f65f58a1f104a4ebc5f285fb24a625cc4bd896b125204f45f693f50b4a045416486a10f5655dc20395df0f7e1e541db80fb10ba49ac9ab8eaf0ce60f5a09ec8cb17be20942d9813d2b1604543ca82d726f24f442a18be317c20b0c28891a4832306ec0868133034a2d0c0de8be70b66287c0ca81570236064410380fb02fe1ec419a811f0ad604545f282c924a608b42fd897112f61624356892900c615742038431076e02b4a5087650655081e0868133034a4fa45f281bd17ce2d0c50f819502ae046c929822d12f624a41034191826606f408681a517ce2d0c50f819502ae046c2b58be524a625c44bd86ad12520644103822d97ce494c4b9893f17be0f44034822d08c6123421986a317c21fec08a422d97be2f9c2d4851b0ff62f82103c1bb066a0f9408a82c9080e59f405641918bf616cc50f811b01f60c1c2c4855d00c601a42188bdf0b9203f479284a71136038c1034133837606540ab810d02365b3c0c8838718025de4b6e822d01f6042c3008a1f16862f9c5f281330b6617ec929858912e2018c03486ad17be0da42e4846d095203f640280fc845b0e5c9cf8be717ca2f6c161819d876637820c8c195032206220cac157021a046c1ad8601168506460ab811b0586423c0dd96cf021a0b5c08a8191014a0c0494f88bb061a057c3008b5d287a49ac5f08bdb24ee0e3a0c8c5ef2d9e219cb3984da82af06ec086860117b904360dd810d02ae32c460081bd1c4a32d20abc157021a0644650811b145e06520c8c1bb02ae062c0c880ad07ea046cb7c8c01037a0d741c390a28323055c086811b033a06f40c8419d866a328466f805119924b744c1811482af04340ab90c7096a337c02884b71991055e0dd811b02ae5be460093691a920d745b98cc319ce0b0c03485e282af043408d8ce102ae337c36a93c316dd055e086811b0586285c08a8157032b26e45b7415799c20d6c2f18bbd00d21c3c14e82b7197d04360ce8157021a046c4dc81950a9a2044161822d046e0b8c2d981231d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x5dfc6b496f91746361c2068009283a305a008c01100ea01dc0cd8a948023008c495801100ea12bc5f8402380ee0cd403a80b1002201dc044860117e22d1c12c80510022305403b80230ece1ef46058519031e084a011c01100ea2fc403b8021182a16e416380b10f8e008c1db957905c2049c0ba882b0e8225bc4b9890b12d64d74197871d029e079c34b8bd700c6027a044c02106a608da03ac089018e01440de801100ee28a43cb887900e9031e044802101620ee40088077066a30542d883530f8e031c5a382c70045031e01083b30022022403b8335182a16c401080b1077210042098bd0816302c40088bdf011334c403b401180ee02c401080110112014419a85ff198502260dd80b10022251c66180b114e21e3c03b40118042022423c80cf01f22e8458180111af2031c2098c7481f30cd403b40cf804202241df82c70259022603b8051066a579c010818b01120d440678077066a008407c970b1a0503e60dd8d4900a1033e8638050811303ec0284077801202c46628b0700420b1c3008c17077e033c028812d174611e40da96cf0022044403b8d871af604bc04480c718ed033e0048601182e03e401040b1801202c406793f31a09033e0588009019e4cbc60b40cf8042033c02883bb0162002458382b71b0e08b45d18201124e0de2067c0b10012008406780f98bfe30046c340cf801202c49ba8c16819b0eec2b640b1a776535c9a0802100a2207c1f7978b27b2084c28c80cd182a340c1dd856d01622e82066c1bb29ae014440f978b042614649a08021128e1ef4066897b168e24a41af82c711561022058c1b503422c0c05840cd836a28a4058c11300ee094a004c1bb019a002402892f70162033c6818e250c022fc2067c0cd00a2102cb7c80211086002431381af25ee03e406785d50445033e06780f9819a014400492f701f2597c60a40f98012033402880211086189c16681ae819f008406680512df2033c00480f90dba0d4ca838b6681f3033c2ea8020819f03340288843251a06ba066c1bb019e1d0442183d30c0203349298125181d03360dd8021019e1d0442183d30c0203e406780cd0b660084058800915262a5c67e8bf10bf6494c1e181f90402166469592ef12de25c44e888470e221c540b3816902d61bac35687c90b96060a07cc97b12521812067c6010296008430880cf1b0603e460a414b837604d40588d01019a16cc004884307a635dcb7985fb18261a4437f413585ae047a066c0210c22033c0588009019a26e45bc8ba1019621bc1d990b8819b00249d1823d03761d040588843019a2de4b7983d31735033601087410c22033c0588009019a0494b7985fb0b4e340cada81771931049601081ab078602c41bc8cfc819b06ec42183d2816300249d0965301622e6c0668b47024a0144af885fb2b6a3b8a092c0090c224bdc07dc40b044502c601080b1058e033400480fb25ee4fcc09a40fb804202c416380cd00124e7c07d965300a216cc9f9819d17be32f45398a6f0786048c0fc82010b3217ec92989951a56052c4e892ef12de25c43888715108e05a40b586eb0d5a1f2409281e2816303340588009273e03ec0108c130656360c97b93f300a2059408a40cd80122a0a058c021251a030a004c00901620b04066811f90de149489e40cd819a0024534816c819b0024028816d019a06940c98c1302ca047c08a419380420b1c058416d816200840b682c71a0105b60de80b1004201440d282c70012304cb79856b1aed03360da80b1019a008416380ca819b0024010928d00a215ac06180cd02da2de4b798b9a82db00242e681c110a103360d281b5168d02c600480b1019a047e1f083a7045d02c60668021016200242b5811f02da01442d9819d14de29cc65e92530bf625bc4b88973262225149ae81a517be0a741e18d2b0b3212443758cb92e761c4438a85e102d205ac28f87c908421bdc26b84d1006610e4b3e949701f604920b6c0cd14d2002208fc009019a12bc5b38a69001215ac06684af17360144af885fb2b6a06945a340b18042047c94681a90162304c0b68d1b022905b608f928d15fe03341178008823f0334004802100a212bc2b580c31aee032c57f85ad033a08bc08a40cd834a06d40048021019a4a34028816d044e0d3408f416d83760084066928d00a2002451488ab168e2fc42d983bd14d617ec0c98c0e819b06ec01081bd00a2033460988ab168e2fc40d883430b660ef4109870f14d61a742fe8c0a819b06ec01081bd00a2002442183c30c62089c6808b7906b60d441008599189a32644e883d302be07cc0668849059e33f438787190bf6494c10992ef12de032434e816b0dd60e7c67c82f90dfa451c72587868013008400481bd019d00260de81bb10860084028816d1b06220c16381a5182a18c46818e4d26ae00240af87230cde359ca7a951b0a3e164418f8ee482db03e40d28c1481f3008442180f91a060ecc1de805102da18c4ac686e10bfa245c6b3873b0e1209ac00140b1a51a02c209ac135182a346c661413580421bb46a78bde804318040dd8bfb04ca0b2469a856b037600840288d2d0bf604d4562958d2b6a33a41178ca8859306ec0108051128e34ca132c1bb004201445fd8947066a34ca010c1bb059234d413280210f9e28546544021837600845fd82e319d25be45c382c92e42) (q (ReplayFast.packedGroup 6 0x107c3694059803e005c008960b08ea016439592a5022a5aa401887ff09ea1f7402f810f06e104563b68498821f1f9448191ab02033ffc134917e80b3016400f80112c1619cc3f4813b0aa2584438686e703be121a02cc0c101d1007e00880e92c161544021879f190e043c31d40178aa20044b058017045e321c3cf85bd253e1fa409d80e9102e01640ff4017802e20cc0184017845e0044b0580b101d2582c11780430aa203043f340118dd2007c0088017045e03a4338809d0e1a136c26f832100ce177200bc01f0062005c27084dd0a6e002441981010642014c56741019b823ad42408ebe812320cc35e4017802200c40be801f0dd25a3441985dd14aa2b3c048811307d2097c311967d2af206d417e80f7002e1c9a048c0112d1a00c452a85dd10662b3c12f86e90e1a19bc2c2801f0202442c338865102fa1f943118321036a599c26284ed0272002409982370e9619f495980bb019626144c3896912ce25f447e862b0e3e0b2c048862f022a1e6c4b0820d18f905f6374861f0c45004600f817d03ae150c18f8009227a1e7c00841d781d20ab43c2417d803e1dcc11780e901120a94171401f803e05f43b68f5e82fb199c374870d08161ba400f8dc11b86199c3868f3b1dea09ec78a85510062004c4198acf02fa075c089888f10060faa0ebc6e90cce1544425885f04c223d43e8832b01d105f6395890e803f199c3748551003e002419580e9013a0ab426d80c904c20cbc0be803103ae044c44786b70c9a193a0ebc1bd01dd05f600f80090dd20cac074809d09b603042a880c9065e05f41548089091e14cc23b82b703ae12e2197c1dd02423b44190432b8cce1dbc29b870c803f199c3748475065603a43b7870d098e00c4419801f10be1b6436782050d121a3c269860d159e38146f18ecb043a393a00fc6e90ede20cc333870d0a76004c26e8113100a0cc413180a1003e014c19792f286631ba4333870d002659f4190832f8bba0f74395432d89be0c82195c32d08ea0cac077809d09b6199c1568261018215440de832f01121db4349432f8062044cb3e887d07f10cb633386e9065a0044386432d86560304217938486571ba406c8622864b235441f402ba0b2468401591a28643014c714431f89c21dbc3b985350a3a002211ec23d23661d4490a430f9e1242cc24090b082673cec09991ae81033ffc040900285db3cec1418ef485c703a40dd86710ec6027426d883705c64d0cb3e42e381d206ec04e84db0dd2154440b809f09850b3606b90b885931ccc28541ab869a46dc8a1817b234206ac18e811a856f16342ce845e853b212c47a428781f6414a135c18502ea05cc0c4876110ea1cac0f2976905a1099689e872b04710966089881f107d07763b681dc84af095c3a987452365095e8d687472419094e1058e4e849b3c0481c820b206504ce24091aa802304cc008423d8e8e1d0c8d742379eb6480c2409214845f129c1f18008845b480c2659006844f59f41314223860a0eba109c48100110836b9a954282bb00940ef815c84030c0c41f41f986120c1cb9441f3923e1ca464641ef8ebe02ea0f3c2ad0542582a0f1c24d01f507161f18275038316ac23e848312823daa0ddc8130f0106e60dd81ee820f06ec08341b1837624420d5c1bb068d02de0dd80b6835306ec25641a783761f6a0d0c1bb0915066e0dd84fe832706ec21b418f83760f4a0c5c1bb08c1029e0dd80a6830706ec19240ad837602b20bbc1bb034d05b60dd83c882d706ec0dc4169837633da0b2c1bb1929057e0dd8698829f06ec958414d837634da0a5c1bb1a7504de0dd8d46825f06ec6a2412d83762e32093c1bb18c904960dd8c60823f06ec5c741138376220a088c1bb180903fe0dd8bdc81f706ec1c340f9837632c2044c70905ae02242fb954904fa14d4067c67900865f9422b40898e120222063c1611dea3cec061c2691e6502c60dd806702be3cfa04fc57d257d022629e8f7103660d22041c0dd0c2901de2ec82f300ee0a1c106407785e617642aa828b0fd63bba03ac2711e7e23bc3098ed080cf153c13383a480c717e4029c1bb02bd0146426866a809b129c004402390fe0cb2010d1cb01ba3dd200bc1bb07d220ac00b84370a5646a200bc3a711120b3c12b40118a3a1dcc1f1400980120044a168011002e0024514886a8023004400b8c131a62002200bc011002e008c68080210776002440f804d066a5be43cb88631b06032c3ca883906be499c091933100c6235c4b5890d00a2045438987f703ce086463981c505825c22028c04d29ae0022026c0110046002402683351b0501361038050804706ec004801710c2207c010802300a218344a396a501063b4456790f70932074407f4023873600260dd80110012361402980512df214e45d18d69009a008c2068d8680a706ec00480111b0a0b5c026811f128e361a026c0090c02305a011c009002204d46c240178046005c0618020802f00840118011009a304c14e8011002e360c0048d850c1a0532026c011002e360c0048aed1b09005e00880091b0a2bfc1f38017002200246c2802300a2151c2168053026e304c0268e1e80a7005c00880091b0a014c2ba8c12802f00440048d8502ea014c00b8c1280a706ec011894700a1008e0dd8023002200246c2805318260cd46a48d828047019c0dd85390012) (ReplayFast.packedGroup 6 0x7c00082ef003e018c0b9817509b605c4223800100320a6c02b81d10fce4af421382a100c1006600f8063002200c422380010032184403281d100aa1f9a032c06302e605d426d805680c700440188833000202c426f83670062131c23a805703aa0a4c0318f3f0b22154c6e08e351bc63814255864f01ca0f62031c4750b2e370c6f281651c0e38dc255880507b20884754401980ca004400f80311066137c00080c303aa1ba4205801901620d9c03185910aa6370471a802b0956193c64180e58d1e094a061c0650022007c0188001003202c402b40198bd617c422384df0816006458d848680cb004400f8031088e000420588330032019402b81d10fce02c2032c1d505261f9c0328f3f1d723b2c2778e0480cb3aec76684ef1c0d00664198703088e137c00a801900aa015c149826302ea0a3c432859b27d901562368833088e19c40f28231084e2d842c680612fc2044a015c5910aa6216c255401f802219c4000891f083e1c344459601190e1b9c3928e872aaa00c441b801f0e9210ac01594b9259a092c18b402b858206241cb967d036a035c36284ef005604bc6128d130ba22ec2015c51f08d2053460c85d11a0d007e74380010582007c05d818b0e6206241cb967d036a035c23486c50b6613bc0f48a6a803f18442e18195035d004616b80018022000c176801f0002002402a823900565ebc194877902ae3ffa015c0c3002208e402a80010012007c00182ed04fa0b442a880ef0a8e039403288d1034a00ac33680ed0ffe200c3fe883f2e5203cc35c885481db069c37e80a681cb023c2c585bf0226096446885870cee1ea406c929d0591019600080550186004400f823901de151c004800305da09f4168806503120364b94802b0ffe555c94a87210b0e034e4a982628057000c0768117090200aa032c9b90186004411c827d061a09643f280030c6e196c0008055003e03bc2a3860b094a0b4418080d30f1a23442c3943d076203640d2927701261e744d388b100ca02ec37e82c71752342c2e88c1c80cb000402a80c30022007c077854709da1434004800305da16bc39896ab12f625d449489a101ca032c0b6806514d602cc1418f7e81df53f4009883e81cb0154008889d01b2000c37e850d0002007c176827d058e3f8c159903f08121a5c1b0834d0eba450c0bd821c818700440de889c80ab0004004801f0022000c1768071032211fc015c2831ffd0006008827d003e000411782d101d20324015813f0d960ab43c182d5054a015416c81f900fb15241a0819280ab004413e801f000208bc33682d101d20324015809d26ca0154100402b802209f400080e905a2007c117800309d603bc1568257037a06d406582a5017600c43368071031600ac12286cd0a9209640838303038500ae2d981e52b9e1cc430b897b125219fc63e85111909000600f801100060bb4252827d05a2143429b85430a5a15040908031000222740da81a50056032c24e93b900a601f405381f91c521b343fe87b101e6001a03ec0bb294a25ec494827d0cda19fc03f81e517aa322401f820700fa1ffc649407f817609f412286cd0a9209640a3835f0f2a526c6d4402b800603b416880d9022e0a0c0408fff1efe3f0403f82a7200d0006008889d0a6e004400186fd0186017c2a185410062143423a801f05da09f4168802b05ba1524000807d007e0c040f2866d01da592c11e8751054e06aa000c01104fa0b742a480030dfa1bec01882ed0f2a00040a882c50ffe138c0bd4001800231ea015c05300061bf42a0853705a214b40908475094a09f42a8820503be03941868303061220c43d8802a80030604a4d802f087a051c000402b872e069c24382c7008e00aa072c5410a8612cc12c40c3803e16f4991401f802209f40218679003e030c3fc85370a8600c464387bb002d030e00f801104fa0d14008827d2a923dc40d9401f802209f43cf840b002209f43cf83a5011200c400980178ad60962008c0112c16005c072841501ca0024008801f0c7204cc080848101850396008801f002e582c33987e90276154429b854303d61c3401886e50dce20dc482811501ca313c19086c302fe05cc643964b02720ae41cf81090466057209cc0170a6e0044b0585430a8200c441b8c4f190e0454339870d0dca107c0f5801f03ca002c15c820323520aeca508112822b004408a8016803f005c0088115002e1dbc00f8541006204e4008960b09c606a209cc017003e0044b05813b06561fa44828031106e1b8c322855101fa1b343fe872b2bee0c4c08a813d067e0ae200fc0170022007c08ac0d912a1007e00b876f0022582c1b080e5003e187401888030351007e00880170ede582c1b0801f0fa20ae200fc011002e1dbcb0583610ce6007c7b782b8803f005c3b780112c160d843398551048a1ae444082b90dc61cfc294951a802f0044074801f022a005c060960b074a4fec2a893b90b7e15840cc4017802e0044b058115253e007c26f804301d219cc3f4813b0aa21aec42a80c1090d045600f8011022a002400b80ef006206f402cd60b0ce6154438180590c1220dc09c81b1262e0c049c24139839e582a02cc6bb039d007e00b80112c1619cc2a8801f00b20454372885500121acc3864115822a194a061c0c31de901660088653003e016400481158322031c23f8100821f))) (q (ReplayFast.packedGroup 6 0x400c8005003600f40078033007211d4120872b00e6131cb5487e5018a026426580d7216101ce01e86730002001400d800f006609040f280190072021c23a872b00e6222cb54805f0fca026406b84048133410c8168903209101ce0008005003600f400780b3006500e6120872b0ce6043c9c280db01c640ba019c019000208bc06d9043208a159481c400f800a006c00c80010132003c11780e300e641f420e8c44801f02540028099015600a401e86730036074400c800104821cac00580b9270a4cd4b54810f01fa1ec43f28475018a0f641b884cb00664812005c0010482002c3cc96a880170004071867304820794007800b00a61cac0528039135e0afc3d880310c0220143e28dab02b60cec0a040398002038c339824103ca003c0058053014a1274249832b00621b8c41b87fd100a0afc48e80392bee0cf44828197028102e6000803d04821cac04a8005015600a4339801b03a2006405c93352d52043c3f280fd0f6211d406280f10066086c83040f1a2ba08548f440c5a3fa418c481920e817300f400080b384821cac00c9384813300f4000806d859e1cac029890e807b001400d8019007a0004001822f00da02647ff9153083a47fa04cc0e3013242cc2b2907c8133400c6538fc080e70064117800100db038c187403d807a000c00d8001052a01b43be877b2016457c9109211037e0b34825406d8002006403680990b8a01cc4c6409984821b5c1f985410b864b0a039c66d0482079401f87ff100a431c003406d807a000412082910cda079400681d10062235402787ff287a06ca027c0730226467c0fe403d8006006c0028019000202e4025803d005e013c336824103ca00fc2e080b3018a00c404c827502f211fc49b88a900da050c0a383c5100a044c7b3944301f50316000804f048219b406280e31121031600c8005000600f413a847f26d20022059c77b0189013e00c8003007a006c05c8005194e013a01ecfff04ee45fa00dc001051e006c01e809981c61e22027d18304ee400a01ec01b000208c41478019045e19b434781e505ae002c01f84e32e2a0db40a4803105e2068c0fd401b80020a3c1188005003219cc39581e505360a6401380990606006c7c6906120d240b4833804f0cc200f48318371012f11fcb2380ae807b0004071904e80370004118872b0036001404c809705f63fdc0a3800105323dfc14d900704620c0c39580190b6e19cc0f2800b05ae08bc80084e304765c54277838124de00f45d74099800208c433981e500160a5c16b8019013208bc271823b2e2a0db49e583ec81330004118872b0035025e00082310e56006c000823106060bec1478299009e19cc0f2802705360b5c0028019045e138c11d84750066487c824920f23d201240578147082100ce3f28097115e22d4019890323f900ce019822d0151025e49888a50262410c8ef8049028e01b2027c095012e40ea019c0af0436410a002c01900023bd405984190cbe3ccc0e88673012e00cc79382310e563c1414d8f5b0dbe0b5c14b82991ea23c0402783031eba03c445a88f101320e2478480e3045e3d54271823b09de1afc937815f000903c678280191ea600044988f7309960422027cf511e663d1c078839504ba23cc44982e519360c6c7ae83091e9500ce0598f33039a106432f867300323d4c2128ef5000204547a3804f1eba19843c680331e0a1cac18381d3040a3d2c1178f5701b61a0c780929911ca4ab44b1825b2d2d00ce7ae878d00323d4c3308673084a00cc00080f1020e15642638105123e23147ad86df1b39013e08a8f471dea02cc7998097039a197c00c8f53084a00cc000830d06123c147a580f1063a045c0278f0101ae3c2208bc89511d6241c31681f0822b02cc32f83030166197c1808f051e6600647a98ef50002041c265801b1ea9041e00c8f531eba025c01992a31ee502ce000811505263c0408b86e9051e3c9c02782951eb632342638ef5012a00647a98033020e3d5427780b302670b7c4594107820e000208bc0010032045a08acef5022a000a08bc107045d0456000828f1e4e0a541498f5b1e0206fc084cf55020f038c784401980020b5c00c4055852a0152072c0e30c29015680382892235006600c800100aa00340208043103a0f340c4963b01c6035c0de81a505d600c4b3e8829253a098c2838291059e10b417f80b102d62acc0b640b189e621748cf881680ab006400080550162030c6438459113219d441f926b103e000430083cd0bb20a3c2af8291059e05dc17f40c38a6e55247b88187107e06cc111882881630e9422b84532a8e015c31a83250c46038c954405580320004a62977901c6035c0de80b10f3e0f3402a82ea816355241da818680ab527c216883f052a23ea00cc0010ce2004400c854f0162039420f86490e1a2154083865f00aa241415780c32ad200c441b820f2751030e00584492cc621f400480e30e42030a083c00102030b3c94f40e5816200643388001089e156c02b40c39d0e120c21540b180320044338800103aa1ba41488295031a063a00cc67100320e9422b8451001a010402b86e9044d01961b2803080c744ec1378fc080330044338801909c212547868c87004e018c00080e320e5018e000888b0cbe10ac23a8659044a036c24f86c480ab3794733826f1c6d007e16780008033) (q (ReplayFast.packedGroup 6 0x91c14591c480d703548e387772d1901a67f3901105023ffa033d00f1df24054253821280c70edc056932b02ed016e13f828521fd01364af84da808f213444784c2808703744d94039810617641758001094e0024241847d007100f6121804c80733bdc1458f6a806b37b41428646803f064c1e24017894e071400440118816003c29e801b002e002c94f80ee8017003c270801b0a7a14dc005803502e605d426d8011018e000447c800906c2120431c4011806a05d40b984db003e05fc00784e1002e03640da801b002214f429485370a1a002c2058601007200f40b08f3a807b00f403180ba807b00242d796ab12e624fc9ae8043019600f4161813702225014091822919ad010e00496ab12ea268437b804300ce0ad2021c6a324fe1d5a01cc03502ea05cc26d801f02fe003c27086f7002e03640da801b0022102c29e8537001214a428686010086016c02380632d5625d44d0806724fe00e2033c3b7058e06e2031c1a91ba220dc98082c50fba0492023c00900b60edc37b804700c606e45ad8c5517a60ecc2e8406380d21a8c08f8b49176207bc4cd84d50572214c5e1405b819601a401e40478b5e106c2408568808700d40ba817309b6007c00780d900360ad201ec0bb01962f5409380cd18ad00e6034822b0eae032a01ac0170e56061a00bc00f003e036400d80110a6e002429e800b03a2102c300801300a6078400b8833006a05d4b3e92f3060e1c0c2c9855307ba1abc089403583c220cc27081df00a6004c00082050a1a0744263829f006a05fc180830725e61c0c2ca85530fd20dbc1ee81f702261a7cbce81fd076e00e401e8dff1bb2392c10e8e96807b09fc6ef8deb1bba374c6fa83ff005e0c7405f80f9033615b407f4039800236fc13f86f4806b074442280470069005e00d800f0a7a102c00980110a6e03bc00b83a4806b061c2f88001040a131c270809102c223e427a87dd090200bc33084410c7224dc12288a90f2601aa018c793025a0ecc5bf401f8036002c0e8818504d621d40b888768023004400dc2cf001e038c169400587161a3c00240198fa62112008c00b0816003c29e803103a21804263823900261264191867309c213749b886e911720c84304963f01b2136c33d82650602174c04982050a0207dc183819f043e00447f88f452292475c10e9040802309fc8098f8520563f1c8148ff51ff61094b6c86610f1a072c17c83ff11da181c0d0400f801e4e1401f84eb00160744395810b00220904251401183a2003c9c294c109d61f4c183872b00160b3c02d80e8801f003c008840b1ee255240c384e7097a010c33c81d101120794186825906020c1c4478527101a552c2f44011801e010c33c81e5059e08e2007c00f253e002c0e88053059e03a424c809d121e03043e9400fa53e0b3c02181d109be019c02988330bf205c4251800b83a200ec005886d2d3a0744005886d2a92038406f826a8017061406f818700760744085800b00f60234012929f2981002e0c3811d0216061406f81d10a620e94444872b09d5001621482b880071adc04f40018032001400581450022000c0078039003e444c8198035000208bc743866700361c942658095026602ba000c00b006a003c01e800080ab199c019821d006f11d4263810e806b000400180650006003c00280390016007c81980950032444c0a28001222a11fc26582950062446c41b80af223a22d4330956c803f00e40018011000a0064000803503aa1ba402a8063003e0a3c14882951902019411780e70cce32340de81b5268e131c2728031009e4a74a99803710f64dbc235811b016e171c1a891f506ee2d6a01bd1e123be479c01b914a80c7000c01a800100c6019607188b880c7000c01a86e9003200041178c8d09ca0a449c282fd12b1015600180350dd200e400780050032002c0a280010416076c147829504120bcc126915322b6323404a84c700aa025c8aa40558a6e019201ac00f04de000c0058005000200d41128221041619748bb8063258e20140184035801e001401c800b0d8a09bc00c917f0cca051400080351d0e00f60718c528073000406d800b0006000414981e70e4a0a640078011000a00640a2822f1d0e0b3c89a80392226436c23f80330412201402b96a88067012c019403984de018c8bf84cb006d003e000800f1efe0a64002800b1f5e3f04105804b001e3dfc00c8fff0cca05140f390070d0e07b200dc0572a35003e000801b000a01240058faf0032000c000822f2016003c110820b1fee3f0440292c6801f00647ff8005200211fc0058faf0cca05142264003800a006400580010006003c01e82eb00060f3401c81791262255423f84c90a46015201ec00b01ca000201cc293072500ce96896ec8037038c7cc400f9ffe0a24889400b8032000401e800b0eee1dc4117400b807a006c00280190002002c7ff8fc1001e08bc120872b1f1a402c019852f0612201417d90092d523fcc2638162806709043958fff200211fc025802f00de4e1445d88a1266a035c78190072dbe3dfa007c50d00020b040ec803d0dee002c14688f7133a001400d8fc1009600647ff802f01b63dfc00790030102120410c806f11423c0cb6f875a801f000407182411175002e01e801b000a0064000800f006600e403980db06561ba40054073807a01cc41b803080e7) (ReplayFast.packedGroup 6 0x4a740db85f3001e0c1441f400f801a17d40c38291253a0a4c14782952f9a028c0ea8003002a20dc01c806501ba003c9658fb51f863e0480c901b005a082c0e4400f836e03dc16b82cf01ba000496582850052437481a912f003e01048938565001e199c027801d00a9007e2f9802509ee15c4b33885d098e044c10e801d0c05005600682d700061c8c26e8734801b000c00f800d002a20cc39a8065002b003400f95a50006038c175400d803e235400a829105ae2094147963b2b4a207c0ea8003060201b407184e7005618040de82cf01ba0c1c006803d0a8a018a015c1ff253d007e1678003003e1ba4032862301ba0004036802b1bde0a1471e401f85ae0a441478039000620fc01a80dd036a038c00092cb05d60c2c184929f001a1ec4181834100ce007c0c9861b083900e60de96cf2ce6136c01ac8d10c2900ae00182eb0dd2243c311817f0bf200d475c401d803a43748988215100a443a00ec22104164594402914e801b075433681e5001a235441e801d107d007e417923a803b1ffc02740178002005c03382731699005e00b9208801f003c9044017a02a09cc8c9400fa2560a1480a40038a1a007c149802b01ce005c00f8293001e0b5c32480030a1a06f4216860b121e0a5400e850908e21f4a015c017003e1ba406e8622803f007c00b8003001200ac3338671007203742bf4039800200e401f847f225209b48c7403f91c2000201cc80f000100ae0078017123e007c16b870d0dce000c28694b7085a06f42bf401f859e005c00782d70ce61c34373891f00061434a5b842d037a22ea00bc00f05ae000c0048017079a1e7c01580390086007a01cc66d0dae07943d8803f029100ae120823f003f07040004017852a005c007800305ae143400e88d5107e19dc62e82910526039c1818959296e06f42164017903a00ac00b800f05ae000c286801d00720b5c00f401d83aa1434006801d017a06f4b67402b83aa003c16b80030a1a20fc39e85f3103e003400e8295059e52dc05e8d8d297206bc36b806e802f075400782d70006143400b883f0e7a49ac2f9881f001a007414a808b296e115405e85bb1b1a0f3c03781ae802f003c00187bb2ac5003e001850d001e4aa400b83252a9213ac1248186802f00ac286800f0006015c00b823f00ae00240e28f71019d005e02b929f07aa005a015c50d001e4aa4001802b00ae0904158402b85ae0c9400fc8d5107a1ffc16786d6801f000c286801f001e52e416788fe801f1c2c16b80030e06002428682c10c02003c02b862301ba06d4000802b03060ecc1c28175052a0b3c13093f3075e04341708047035e032c28a85af033a368a023c5210a2e30945d88c831b420d5407a402b85260a54340401f85ae007c41285f70be6000c286840b001e061401580dd03060e141d980008057015c14a94b6803f007c16b80030a1a00ac02380010816003c02b8187052601240c183b3070a4ebc02986c90216046429885ed004a0a5414783af00c215c402e82f50c9d01269e484bb05cd011e06e818480571c0c015801b00ae05d4131402b8bea143405084e50202015a00fc1d103aa015a001c01f0186007c286800f00ae111431180dd03aa0b5c205870b008e024c05094c10146014c02880031066084494485910aa600ac25586090d6e0a4402740038e16003c02b84450c46037400081b505260754263847526ae11949b882cf051e0a5433d8003050e0c6403a804b1f0a3efc7e3902b0092198c105889680970a1401480a921c622bc025971080eb000477e82851e41014641a883700e9011e00f850d001e015c22288d504c60a44b3e8f49008e0c1441d4047803e14340078057088a098c14a870b03aa1904147862301ba102c16b81130006011a022c345094d007e286804500a2161c04482d726d226e4a6281f9190e129c1e382410cda0fc40f2800d007e061cb1d81a3287a05ac131857b0f6221741f7801e80a3014402280a50112000430082d726d21434160841f012a0c8441186e32aaa014c4dc94c50bf2321c0b384a707e654cc03b8087012205b40af88ce80ef01dc1d980970176144c68540978a3214446864091810e11a42d987310c2e25bc94b944d119e309a043cc251a2604bc3188da080a3011404485f30bea06cc04b8186808b02242868045030e025c1e68051010e0482028c089008a061c04b83cd03aa37cc000841726d209c430082d70a1a02447148823103e0a3c40a81130522172400182ff10aa02b43608050812f0b5c286809510461b9c04840958e1a323427840918a1a0d9c02994c5023217e42c88a2080ef062c28c8513029501162f885eb0bee05d42eb82d70a1a022403b954f012217ac9b4817f008a112c487891f21ee20dc18b8315027a05a41b6833307be044a03bc17502e617dc9b4860105ae09c41e6881d05220a3c13182cf05fe02c40bb816b00ed02460ba817102e617dc044860105ae143404880d702fe02541e6881d05223a4c13182cf2fd60bfc05880ac812b05cc2fb85f50bd619244878845075643dc41b93a91e1a28841f684a7258e0182048c1750bee17ac2f885d681130b5c04280dd00f65b3c0c2967302e21f9c74981d10c920f32043c293052a49ba037c74f0bb101a6034806f048e46aa041c82d048e227c8014081800201bc23f8073846a253c4ab406f80d2)))) (q (q (ReplayFast.packedGroup 5 0x11f40128481001a06d4003800b0ce6000c2a880df01a200ec095972d10da01e400c802b004209fc80e402b80a619cc0018551106600a446f84d90e1900a633986e92d1a028c3b180ea804b003400386730006154400080df00765cb475d8eb92422194c03c8833003f2b3c12f801880370034003800b003a06d433980030aa2005c06f80d1007604acb9680b500a621b403c818700320c3400d92052356410c8a991fd23be19543f787548037000c47c80a305b620cc09485f904fe37aa00bc00700160074001800111f25a340088773202609fc0354011800e002cb4686e9000603a40eb809d055220cc13181751dda59f2003c00d0006006c004800704fa020c008801d002e01a2003c01b001200340de8003124a09f416885870472004400e8e51010201c406c87790a8e007c1d887ff10061ff4081816b000e208c41085e901e5007e12c87212aae4a54069401b801a06f40da86010006249423a801b04fa0b442c38239002200743368e5100d200540008073005e007c2868543004a207c1d881b309c605cc0bf948904c6467c0fc8205005200ac1238251051600cc8a3402b800201cc01580ed20463f143da8fec8057000416383b31fda15dc37e8b7a805309f4728800100e608e4065807f014d00960b581130d6e215200fc00304fa004400e801b1ca200340de82390b0e0b440da80e9078e027415282a90e3623540b581b1107e04d4184830300f90076643809b2931006e00681bd0c02000c13e858700360074046801f0762009412a808d00020b441ba82a3015a0552012c00303f209f200fc00305a209f42c3929d0472044c0b28259103e0c340d986c302e65224a2181f9124a09540fa815c803b006c001827d001a06f411c81b5124a4a7c0fc854922a200743d88113032621e4a21401d85ee096200dc00304fa161c168800d036a24942a1813503761e0432180e900f602341558845060e152410b8192802f11f4240807101be01cc00040158b7a023a006c0030aa20034135818510ea05c44368398801f0234b96400d8e72000e001800d001e0c9c743400f801a000c16082d7002a59f40c4818702ce05bc00b86f709f619cc167929f037a06d4071801b001e107c386869705d2467c0ac81f309e60fb422d801d0ebe266c4d2929712964c4499e87df010e007c0a78c1d18622fcc40c8736803f39e45e1944d1861007606580bb02da5294398896f252e513460f8c35184e2fd440c81c6802f00540c4800d0006007200ac00d0006005cad28015003b038c13a4017861a20fc00ac2cf0e55003e25380170011003600685f30bea4a740c382911dda00342fa81870522) (q (ReplayFast.packedGroup 4 0x3cb05910b0dd20044004913d002e037c3b9800100320054240801b0c65006633884e10e19005e0038003001e582c52a837d003244f44198acf00220024885862508fa005400b80e9054a032419682e30859006e000827904fe3bba00bc003001e442c00880090c4a11f400a80072c1629541be913d10662b3c1968c5a802b005402d87f51fcd00567ff911304f646aa008c00f00060df4003960b14aa44f44198acf002214dc12f852d0faa38a2008c0110006003cb05800714aa0df489e8833159e097c25380e901920cb43ea83208023000c0078007227a20cc042807b0aa2582c52a837d003d003e00386730022003c00880070006005424c80170a6e150cb4640158022001c00a87090a86011200ac007106e000400c801104ce19cc0068003002e14dc296968d0e1a04ec31c816109ea24140b3801b002a23e4300817f0fba06b449989ab00be19543d187a10fca2b9c3f6854b0f1615e43ba8c22803714dc00e40178022129c2188016803306f40064011800e19cc0018551001a002c0da801b0c72004401d812b2e5a014c43680790032008441980288043473c31f92168023001c00580030c725a3437b800100225a843b9863e8037001c005800903b2000c00d847d090200940108f1b02c25a343b98f4504fe3bf2010c0090036) (ReplayFast.packedGroup 3 0x1c001800b14aa0df400486670dd21c340088551001a209443d868d0d161a3c34482bd07460f841d092f301d2054c0098a690326078c3934013802644f418888050da2134c0894015813a000c0058007018229542a887d3121d002e00380090cce1ba4005870c8023000c2a88009000e00441be8a552c1644f448781dd106608444618007000600441be8a55001200340de913d2c160774419890f02fe4bcc37485510cce03a4152829d049e20140894011801a06d400380090cce000c72882450016000400e968d0e1a04ec24c87e90dce241441b832102fe313c3ee8030801f1c043b686b500450026003800d0006))) (q (ReplayFast.packedGroup 2 0x143f287a3135a24d421f803708810016001800b000a1264008960b253e002400386d7233e5aa41958058800b0044001800b2c164a7c0048e510fd204ec0038667000a1b5c36896a90b861504413850e800b003400880030016582c004800710e252e422180d90009002e003800300160df452a8915002a) (q (ReplayFast.packedGroup 1 0x3c00480070002000c3b68667227a099424c967d0099000600380090cce000c008800b2c1639440f2929f0e56000401388f9093220dc27a87dd0cc2) (ReplayFast.packedGroup 0 0x6001c00485510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38335 : (runProg 6 (evenMask 217) (s38335,get4 s38335 0) p38335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h64 h70 h72 h78 h87 h90 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3093,(R (R Z7003 u70 70) u94 94),(R u1 Z3 1)⟩,⟨(R u87 Z981 87),Z4092,(R Z7778 u94 94),(R u87 Z981 87)⟩,⟨(R Z1647 u64 64),Z5271,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6124,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3310,(R Z7322 u16 16),(R u72 Z178 72)⟩,⟨(R u22 Z1110 22),Z4496,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1853,Z5397,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6456,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3555,Z7428,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),Z4608,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨(R u126 Z2762 126),(R Z6739 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z3773,(R Z7599 u94 94),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u90 Z1455 90),Z5007,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2223 43),Z5810,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R Z6895 u70 70),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u109 Z3137 109) 126),(R (R Z7030 u64 64) u70 70),(R u65 Z30 65)⟩,⟨Z1003,Z4208,(R (R Z7795 u64 64) u94 94),Z1003⟩,⟨(R Z1677 u94 94),Z5291,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2482 u110 110),(R Z6284 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R u65 Z237 65),Z3351,(R (R Z7353 u16 16) u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1184 87),Z4528,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨Z2646,(R Z6492 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z512,Z3614,Z7463,Z512⟩,⟨Z1366,Z4664,Z1366,Z1366⟩,⟨Z2066,Z5744,Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R Z6792 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z776,Z3829,(R Z7634 u94 94),Z776⟩,⟨Z1503,Z5026,Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z5846,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z6930 u16 16) u70 70),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7117 u64 64),(R u65 Z70 65)⟩,⟨Z1028,Z4268,Z7837,Z1028⟩,⟨Z1756,Z5357,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6334,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3417,(R Z7373 u16 16),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1201,Z4552,Z1201,Z1201⟩,⟨(R u109 Z1931 109),Z5676,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,(R Z6584 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z559,Z3656,Z7496,Z559⟩,⟨Z1407,Z4921,Z1407,Z1407⟩,⟨(R u72 Z2093 72),Z5767,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2840,Z6824,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z820 72),Z3866,(R Z7666 u64 64),(R u72 Z820 72)⟩,⟨Z1579,Z5048,Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R Z5994 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3002 43),(R (R Z6950 u70 70) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z139,(R u126 Z3292 126),(R Z7258 u94 94),Z139⟩,⟨(R u87 Z1083 87),Z4470,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z1793 43),Z5376,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3495,Z7407,(R u72 Z398 72)⟩,⟨Z1254,Z4572,Z1254,Z1254⟩,⟨Z1981,Z5701,Z1981,Z1981⟩,⟨Z2705,Z6660,Z2705,Z2705⟩⟩,⟨⟨Z615,Z3721,Z7552,Z615⟩,⟨Z1433,Z4951,Z1433,Z1433⟩,⟨Z2196,Z5790,Z2196,Z2196⟩,⟨Z2867,Z6856,Z2867,Z2867⟩⟩,⟨⟨(R u90 Z924 90),Z3962,(R Z7735 u94 94),(R u90 Z924 90)⟩,⟨(R u87 Z1609 87),Z5250,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2310 45),(R Z6064 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R Z6972 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3100,(R (R Z7007 u70 70) u94 94),(R u1 Z18 1)⟩,⟨Z991,Z4100,(R Z7782 u94 94),Z991⟩,⟨(R (R Z1651 u16 16) u64 64),Z5276,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6140,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3319,(R Z7328 u16 16),(R u72 Z184 72)⟩,⟨(R u22 Z1114 22),Z4502,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1859,Z5404,Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z6466,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3561,(R Z7433 u64 64),(R u78 Z486 78)⟩,⟨(R u90 Z1348 90),Z4620,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2047,Z5726,Z2047,Z2047⟩,⟨(R u126 Z2774 126),(R (R Z6770 u16 16) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z3795,(R Z7603 u94 94),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1466,Z5013,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z5817,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2895 49),(R Z6904 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3145 109),(R (R Z7035 u64 64) u70 70),(R u1 Z36 1)⟩,⟨Z1007,Z4218,(R Z7802 u64 64),Z1007⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5298,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),Z6296,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3359,(R Z7358 u16 16),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1188 87),Z4534,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1887,Z5663,Z1887,Z1887⟩,⟨Z2651,(R Z6536 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u43 Z525 43),Z3619,Z7469,(R u43 Z525 43)⟩,⟨Z1381,Z4684,Z1381,Z1381⟩,⟨(R u72 Z2079 72),Z5753,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2818,Z6800,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z807 78),Z3843,(R Z7652 u94 94),(R u78 Z807 78)⟩,⟨(R Z1514 u94 94),Z5031,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),Z5857,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z2978 126),(R Z6934 u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3235 u64 64),(R Z7143 u94 94),(R u1 Z89 1)⟩,⟨Z1032,Z4272,(R Z7848 u64 64),Z1032⟩,⟨Z1772,Z5362,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3433,(R Z7378 u16 16),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1219,Z4556,Z1219,Z1219⟩,⟨Z1955,Z5682,Z1955,Z1955⟩,⟨Z2672,(R Z6588 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R Z586 u16 16),Z3675,(R Z7511 u64 64),(R Z586 u16 16)⟩,⟨Z1411,Z4932,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z6833,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3881,Z7674,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,Z5055,Z1588,Z1588⟩,⟨(R u107 Z2276 107),(R Z6028 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),(R Z6959 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z161,Z3297,(R Z7263 u94 94),Z161⟩,⟨(R u22 Z1098 22),Z4474,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u107 Z1815 107),Z5381,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 (R Z402 u70 70) 72),Z3503,Z7413,(R u72 (R Z402 u70 70) 72)⟩,⟨(R Z1278 u26 26),Z4576,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5708,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u113 Z2714 113),(R Z6685 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3737,(R Z7569 u94 94),(R u45 Z631 45)⟩,⟨(R u90 Z1441 90),Z4994,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R Z2203 u110 110),Z5795,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2871,Z6864,Z2871,Z2871⟩⟩,⟨⟨(R Z957 u23 23),Z4060,(R Z7739 u94 94),(R Z957 u23 23)⟩,⟨(R u87 Z1613 87),Z5254,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),(R Z6072 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,(R Z6976 u70 70),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3104,(R Z7018 u70 70),(R u65 Z22 65)⟩,⟨Z995,Z4108,(R (R Z7786 u64 64) u94 94),Z995⟩,⟨Z1660,Z5280,Z1660,Z1660⟩,⟨Z2435,(R Z6236 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3323,(R (R Z7334 u16 16) u94 94),Z191⟩,⟨(R u87 Z1176 87),Z4516,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1867,Z5411,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6474,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3582,(R Z7453 u94 94),(R u78 Z496 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4632,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2051,Z5732,Z2051,Z2051⟩,⟨Z2789,Z6779,Z2789,Z2789⟩⟩,⟨⟨(R Z748 u16 16),Z3810,(R Z7617 u64 64),(R Z748 u16 16)⟩,⟨Z1472,Z5017,Z1472,Z1472⟩,⟨(R u107 Z2232 107),Z5824,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3185 126),Z7069,(R u1 Z41 1)⟩,⟨Z1016,Z4232,(R Z7816 u64 64),Z1016⟩,⟨Z1731,Z5306,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6304,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3382,(R (R Z7363 u16 16) u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1192 87),Z4538,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z1892 45),Z5667,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R Z6570 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u107 Z545 107),Z3635,(R Z7478 u64 64),(R u107 Z545 107)⟩,⟨Z1385,Z4698,Z1385,Z1385⟩,⟨(R u72 Z2085 72),Z5757,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u87 Z2823 87),Z6806,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z812 72),Z3854,(R Z7656 u94 94),(R u72 Z812 72)⟩,⟨Z1518,Z5037,Z1518,Z1518⟩,⟨(R u43 Z2248 43),Z5867,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6938 u70 70),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3242,(R Z7183 u16 16),(R u1 Z101 1)⟩,⟨Z1037,Z4284,Z1037,Z1037⟩,⟨Z1778,Z5366,Z1778,Z1778⟩,⟨Z2522,(R Z6368 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z384 72),Z3439,(R (R Z7387 u16 16) u64 64),(R u72 Z384 72)⟩,⟨(R u87 Z1234 87),Z4560,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1964,Z5687,Z1964,Z1964⟩,⟨Z2676,(R (R Z6598 u64 64) u94 94),Z2676,Z2676⟩⟩,⟨⟨(R Z591 u16 16),Z3684,(R Z7531 u94 94),(R Z591 u16 16)⟩,⟨Z1419,Z4942,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5778,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z6848 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3885,Z7682,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1600 87),Z5199,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2298 45),(R Z6044 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3028 107),(R Z6963 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z165,(R u126 Z3302 126),(R Z7297 u16 16),Z165⟩,⟨(R u22 Z1102 22),Z4478,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z1828 107),Z5385,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3521,Z7418,(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),Z4592,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2009,Z5712,Z2009,Z2009⟩,⟨(R u113 Z2725 113),(R Z6718 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3759,Z7576,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1446,Z4998,Z1446,Z1446⟩,⟨(R u43 Z2212 43),Z5799,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,Z6871,Z2879,Z2879⟩⟩,⟨⟨(R Z962 u23 23),Z4078,Z7754,(R Z962 u23 23)⟩,⟨Z1617,Z5259,Z1617,Z1617⟩,⟨(R u109 Z2324 109),(R Z6086 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R (R Z6981 u64 64) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3121 45),(R Z7024 u70 70),(R u65 Z26 65)⟩,⟨Z999,Z4119,(R Z7791 u94 94),Z999⟩,⟨(R Z1673 u94 94),Z5285,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3327,(R Z7338 u16 16),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),Z4520,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1878,Z5654,Z1878,Z1878⟩,⟨Z2633,Z6484,Z2633,Z2633⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3595,(R Z7457 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1360,Z4652,Z1360,Z1360⟩,⟨Z2057,Z5738,Z2057,Z2057⟩,⟨Z2795,Z6786,Z2795,Z2795⟩⟩,⟨⟨Z772,Z3825,Z7623,Z772⟩,⟨Z1483,Z5022,Z1483,Z1483⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2960,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R Z3205 u110 110) 126),(R Z7086 u94 94),(R u65 Z63 65)⟩,⟨Z1020,Z4240,(R Z7831 u64 64),Z1020⟩,⟨Z1748,Z5353,Z1748,Z1748⟩,⟨(R u113 Z2509 113),Z6320,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3390,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u72 Z328 72)⟩,⟨(R u87 Z1197 87),Z4544,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z1905 45),Z5672,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2663,(R Z6578 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u107 Z554 107),Z3642,(R Z7485 u64 64),(R u107 Z554 107)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2089,Z5762,Z2089,Z2089⟩,⟨(R u87 Z2831 87),Z6813,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z816 78),Z3861,Z7660,(R u78 Z816 78)⟩,⟨Z1573,Z5043,Z1573,Z1573⟩,⟨(R u43 Z2252 43),Z5972,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6942 u70 70),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3261,(R Z7229 u94 94),(R u65 Z125 65)⟩,⟨Z1042,Z4296,Z1042,Z1042⟩,⟨Z1782,Z5372,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z388 72),Z3464,Z7399,(R u72 Z388 72)⟩,⟨(R u72 Z1244 72),Z4568,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1968,Z5695,Z1968,Z1968⟩,⟨Z2680,Z6612,Z2680,Z2680⟩⟩,⟨⟨Z609,Z3708,(R Z7535 u94 94),Z609⟩,⟨Z1423,Z4946,Z1423,Z1423⟩,⟨Z2175,Z5783,Z2175,Z2175⟩,⟨(R Z2862 u64 64),(R Z6852 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z883,Z3910,Z7693,Z883⟩,⟨Z1605,Z5207,Z1605,Z1605⟩,⟨(R u45 Z2306 45),(R Z6054 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),(R Z6967 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R u126 Z3306 126),(R Z7303 u16 16),(R u72 Z173 72)⟩,⟨(R u22 Z1106 22),Z4484,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1843,Z5391,Z1843,Z1843⟩,⟨(R u113 Z2558 113),(R Z6448 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z3545,Z7424,Z455⟩,⟨Z1306,Z4600,Z1306,Z1306⟩,⟨Z2018,Z5717,Z2018,Z2018⟩,⟨Z2737,(R Z6725 u70 70),Z2737,Z2737⟩⟩,⟨⟨(R u109 Z660 109),Z3763,Z7593,(R u109 Z660 109)⟩,⟨(R u90 Z1450 90),Z5003,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2217 43),Z5804,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2883,(R Z6877 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z970,Z4084,(R Z7774 u94 94),Z970⟩,⟨Z1626,Z5267,Z1626,Z1626⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6100 u64 64) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3077 u64 64),(R Z6997 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3095,(R (R Z7004 u70 70) u94 94),(R u1 Z5 1)⟩,⟨Z986,Z4094,(R Z7779 u94 94),Z986⟩,⟨(R (R Z1648 u16 16) u64 64),Z5272,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6132,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3315,(R (R Z7323 u16 16) u94 94),(R u72 Z179 72)⟩,⟨(R u22 Z1111 22),Z4497,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1856,Z5398,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6458 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3557,Z7429,(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),Z4610,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2043,Z5722,Z2043,Z2043⟩,⟨(R u126 Z2768 126),Z6742,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z3774,(R Z7600 u94 94),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1457,Z5008,Z1457,Z1457⟩,⟨(R u43 Z2224 43),Z5811,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,(R Z6897 u70 70),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u109 Z3139 109) 126),(R Z7031 u70 70),(R u65 Z32 65)⟩,⟨Z1004,Z4212,(R (R Z7796 u64 64) u94 94),Z1004⟩,⟨Z1678,Z5292,Z1678,Z1678⟩,⟨(R Z2483 u110 110),(R (R Z6289 u16 16) u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R Z7354 u16 16),(R u65 Z239 65)⟩,⟨(R u87 Z1185 87),Z4530,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1884,Z5659,Z1884,Z1884⟩,⟨Z2647,(R Z6500 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z519 43),Z3616,Z7464,(R u43 Z519 43)⟩,⟨Z1367,Z4672,Z1367,Z1367⟩,⟨(R Z2072 u8 8),Z5746,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2812 u23 23),Z6793,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z804 78),Z3830,(R Z7643 u94 94),(R u78 Z804 78)⟩,⟨Z1506,Z5028,Z1506,Z1506⟩,⟨(R u107 Z2241 107),Z5849,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (R Z6931 u16 16) u64 64) u70 70),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,(R Z7138 u94 94),(R u65 Z71 65)⟩,⟨Z1029,Z4269,(R Z7839 u64 64),Z1029⟩,⟨Z1768,Z5358,Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z6336,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3418,(R Z7374 u16 16),(R u72 Z333 72)⟩,⟨(R u22 Z1212 22),Z4553,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u109 Z1936 109),Z5677,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2669,(R Z6585 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z565,Z3671,(R Z7503 u94 94),Z565⟩,⟨Z1408,Z4925,Z1408,Z1408⟩,⟨(R u72 Z2094 72),Z5768,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2841,Z6825,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z821 72),Z3868,Z7667,(R u72 Z821 72)⟩,⟨Z1582,Z5050,Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R Z5996 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),(R Z6953 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z3293 126),(R Z7259 u94 94),Z141⟩,⟨(R Z1093 u86 86),Z4471,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z1801 43),Z5377,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z399 72),Z3498,(R Z7410 u64 64),(R u72 Z399 72)⟩,⟨Z1267,Z4573,Z1267,Z1267⟩,⟨(R Z1990 u110 110),Z5702,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z616,Z3722,Z7553,Z616⟩,⟨(R Z1435 u26 26),Z4991,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2197,Z5791,Z2197,Z2197⟩,⟨Z2868,Z6857,Z2868,Z2868⟩⟩,⟨⟨(R u90 Z929 90),Z3970,(R Z7736 u94 94),(R u90 Z929 90)⟩,⟨Z1610,Z5251,Z1610,Z1610⟩,⟨(R u45 Z2311 45),(R (R Z6066 u70 70) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3047,(R (R Z6973 u70 70) u94 94),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3101,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u65 Z19 65)⟩,⟨Z992,Z4102,(R Z7783 u94 94),Z992⟩,⟨Z1657,Z5277,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3320,(R Z7330 u16 16),(R u72 Z185 72)⟩,⟨(R u22 Z1115 22),Z4504,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1861,Z5405,Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z6468,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3572,(R Z7435 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),Z4624,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2048,Z5727,Z2048,Z2048⟩,⟨(R u126 Z2777 126),(R Z6771 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z724,Z3799,(R (R Z7604 u64 64) u94 94),Z724⟩,⟨Z1467,Z5014,Z1467,Z1467⟩,⟨(R u107 Z2228 107),Z5818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2898 49),(R Z6905 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3147 109),(R (R Z7036 u64 64) u70 70),(R u1 Z37 1)⟩,⟨Z1008,Z4220,Z7803,Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5299,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6298,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3372,(R Z7359 u16 16),Z300⟩,⟨(R u87 Z1189 87),Z4535,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1888,Z5664,Z1888,Z1888⟩,⟨Z2652,Z6540,Z2652,Z2652⟩⟩,⟨⟨(R u43 Z530 43),Z3620,Z7474,(R u43 Z530 43)⟩,⟨Z1382,Z4692,Z1382,Z1382⟩,⟨Z2081,Z5754,Z2081,Z2081⟩,⟨(R u87 Z2820 87),Z6801,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u72 Z808 72),Z3847,(R Z7653 u94 94),(R u72 Z808 72)⟩,⟨(R Z1515 u94 94),Z5032,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2245 43),Z5859,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6935 u70 70),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3236 u64 64),(R (R Z7144 u64 64) u94 94),(R u1 Z91 1)⟩,⟨Z1033,Z4274,Z1033,Z1033⟩,⟨Z1773,Z5363,Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z6354,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3434,(R Z7380 u16 16),(R u87 Z340 87)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4557,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1956,Z5683,Z1956,Z1956⟩,⟨Z2673,(R Z6590 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z587 u16 16),Z3680,(R Z7522 u94 94),(R Z587 u16 16)⟩,⟨Z1412,Z4933,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5774,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z6839 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3882,(R Z7677 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,Z5196,Z1591,Z1591⟩,⟨(R u107 Z2277 107),(R Z6032 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3015 43),(R Z6960 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3298,(R (R Z7264 u64 64) u94 94),(R Z162 u8 8)⟩,⟨(R u22 Z1099 22),Z4475,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1818 107),Z5382,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 (R Z403 u70 70) 72),Z3505,(R Z7414 u94 94),(R u72 (R Z403 u70 70) 72)⟩,⟨(R Z1279 u26 26),Z4580,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5709,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u113 Z2718 113),(R Z6708 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3739,Z7571,(R u45 Z633 45)⟩,⟨(R u90 Z1442 90),Z4995,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R Z2204 u110 110),Z5796,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2874,Z6865,Z2874,Z2874⟩⟩,⟨⟨(R Z958 u23 23),Z4074,(R (R Z7740 u64 64) u94 94),(R Z958 u23 23)⟩,⟨Z1614,Z5255,Z1614,Z1614⟩,⟨(R u109 Z2321 109),(R Z6074 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,(R Z6977 u70 70),Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,(R (R Z7021 u64 64) u70 70),(R u65 Z23 65)⟩,⟨Z996,Z4112,(R Z7787 u94 94),Z996⟩,⟨Z1670,Z5281,Z1670,Z1670⟩,⟨(R Z2456 u64 64),(R Z6244 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3324,(R Z7335 u16 16),Z194⟩,⟨(R u87 Z1177 87),Z4517,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1869,Z5412,Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3585,(R Z7454 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4636,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2052,Z5733,Z2052,Z2052⟩,⟨Z2790,Z6781,Z2790,Z2790⟩⟩,⟨⟨(R Z749 u16 16),Z3811,Z7618,(R Z749 u16 16)⟩,⟨Z1473,Z5018,Z1473,Z1473⟩,⟨(R u107 Z2233 107),Z5825,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R (R Z6919 u16 16) u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3186 126),(R Z7073 u94 94),(R u1 Z42 1)⟩,⟨Z1017,Z4234,Z7818,Z1017⟩,⟨Z1742,Z5307,Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z6312,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3384,(R (R Z7365 u16 16) u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1193 87),Z4539,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1898 45),Z5668,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2660,(R Z6572 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z547 107),Z3637,Z7479,(R u107 Z547 107)⟩,⟨Z1387,Z4700,Z1387,Z1387⟩,⟨Z2086,Z5758,Z2086,Z2086⟩,⟨Z2827,(R Z6809 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z813,Z3858,(R Z7657 u94 94),Z813⟩,⟨(R u22 Z1521 22),Z5038,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2249 43),Z5870,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2987 90),(R Z6939 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3246,Z7197,(R u1 Z104 1)⟩,⟨Z1038,Z4288,Z1038,Z1038⟩,⟨Z1779,Z5367,Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3460,(R (R Z7391 u16 16) u64 64),(R u72 Z385 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z4562,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z1965,Z5688,Z1965,Z1965⟩,⟨Z2677,(R (R Z6600 u64 64) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z596,Z3686,(R Z7532 u94 94),Z596⟩,⟨Z1420,Z4943,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z6849 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3886,Z7683,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1602,Z5203,Z1602,Z1602⟩,⟨(R u45 Z2299 45),(R Z6046 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),(R Z6964 u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u126 Z3303 126),(R (R Z7298 u16 16) u94 94),(R Z166 u8 8)⟩,⟨(R u22 Z1103 22),Z4479,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u107 Z1830 107),Z5386,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3522,Z7419,Z429⟩,⟨(R u90 Z1286 90),Z4594,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2012,Z5713,Z2012,Z2012⟩,⟨(R u113 Z2726 113),(R Z6719 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3760,(R Z7577 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1447,Z4999,Z1447,Z1447⟩,⟨(R u43 Z2213 43),Z5801,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,Z6872,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z967 87),Z4079,(R Z7769 u94 94),(R u87 Z967 87)⟩,⟨(R u87 Z1618 87),Z5263,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2325 109),(R Z6088 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R Z6983 u70 70) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3124 45),(R Z7025 u70 70),(R u65 Z27 65)⟩,⟨Z1000,Z4120,(R Z7792 u94 94),Z1000⟩,⟨(R Z1674 u94 94),Z5286,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6265 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3328,(R Z7339 u16 16),(R u65 Z231 65)⟩,⟨(R u87 Z1181 87),Z4522,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨Z2636,Z6486,Z2636,Z2636⟩⟩,⟨⟨(R u78 Z503 78),Z3598,(R Z7458 u94 94),(R u78 Z503 78)⟩,⟨Z1361,Z4654,Z1361,Z1361⟩,⟨Z2060,Z5739,Z2060,Z2060⟩,⟨Z2801,Z6787,Z2801,Z2801⟩⟩,⟨⟨Z773,Z3826,(R Z7626 u64 64),Z773⟩,⟨Z1489,Z5023,Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z5832,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2967 u62 62),(R (R Z6925 u16 16) u70 70),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7098 u94 94),(R u65 Z64 65)⟩,⟨Z1022,Z4244,Z7833,Z1022⟩,⟨Z1749,Z5354,Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6326,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3401,(R Z7370 u16 16),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1198 87),Z4549,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1918 109),Z5673,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R Z6580 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z556 107),Z3652,(R Z7492 u94 94),(R u107 Z556 107)⟩,⟨Z1398,Z4712,Z1398,Z1398⟩,⟨(R u72 Z2090 72),Z5763,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u87 Z2832 87),(R Z6820 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 (R u72 Z817 72) 78),Z3862,Z7661,(R u78 (R u72 Z817 72) 78)⟩,⟨Z1575,Z5044,Z1575,Z1575⟩,⟨(R u107 Z2269 107),Z5976,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6943 u70 70),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3262,Z7230,(R u65 Z126 65)⟩,⟨(R u22 Z1051 22),Z4300,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1784,Z5373,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6402,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3465,(R Z7402 u94 94),(R u72 Z389 72)⟩,⟨Z1245,Z4569,Z1245,Z1245⟩,⟨Z1969,Z5697,Z1969,Z1969⟩,⟨Z2681,Z6616,Z2681,Z2681⟩⟩,⟨⟨Z612,Z3712,(R Z7536 u94 94),Z612⟩,⟨Z1430,Z4947,Z1430,Z1430⟩,⟨Z2176,Z5785,Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R Z6853 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u22 Z896 22),Z3926,(R Z7701 u94 94),(R u22 Z896 22)⟩,⟨(R u87 Z1606 87),Z5247,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2307 45),(R Z6056 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3041 107),(R Z6968 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3307,(R (R Z7306 u16 16) u64 64),(R u72 Z174 72)⟩,⟨(R u22 Z1107 22),Z4485,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1847,Z5392,Z1847,Z1847⟩,⟨Z2575,Z6450,Z2575,Z2575⟩⟩,⟨⟨Z459,Z3547,(R Z7425 u94 94),Z459⟩,⟨(R u90 Z1335 90),Z4602,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2020,Z5718,Z2020,Z2020⟩,⟨(R u22 Z2747 22),(R Z6727 u70 70),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u109 Z663 109),Z3764,Z7594,(R u109 Z663 109)⟩,⟨(R u90 Z1452 90),Z5004,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2219 43),Z5806,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2884,(R Z6886 u70 70),Z2884,Z2884⟩⟩,⟨⟨Z971,Z4086,(R (R Z7775 u64 64) u94 94),Z971⟩,⟨Z1627,Z5268,Z1627,Z1627⟩,⟨(R u45 Z2330 45),Z6112,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R Z7000 u64 64) u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3096,(R (R Z7005 u70 70) u94 94),(R u1 Z8 1)⟩,⟨Z989,Z4096,(R Z7780 u94 94),Z989⟩,⟨(R (R Z1649 u16 16) u64 64),Z5273,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6134 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3317,(R Z7325 u16 16),(R u72 Z180 72)⟩,⟨(R u22 Z1112 22),Z4498,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1857,Z5399,Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R Z6460 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3559,Z7430,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),Z4612,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,⟨(R u126 Z2771 126),(R Z6755 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z3793,(R Z7601 u94 94),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1459,Z5011,Z1459,Z1459⟩,⟨(R u43 Z2225 43),Z5813,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,(R (R Z6900 u64 64) u70 70),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R u109 Z3141 109) 126),(R Z7032 u70 70),(R u65 Z34 65)⟩,⟨Z1005,Z4214,Z7797,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5293,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u110 110),(R (R Z6290 u16 16) u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩⟩,⟨⟨(R Z244 u70 70),Z3353,(R Z7355 u16 16),(R Z244 u70 70)⟩,⟨(R u87 Z1186 87),Z4532,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨Z2648,Z6513,Z2648,Z2648⟩⟩,⟨⟨(R u43 Z521 43),Z3617,(R Z7467 u64 64),(R u43 Z521 43)⟩,⟨Z1369,Z4676,Z1369,Z1369⟩,⟨Z2076,Z5747,Z2076,Z2076⟩,⟨Z2815,Z6794,Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z3831,Z7646,(R u78 (R u72 Z805 72) 78)⟩,⟨Z1509,Z5029,Z1509,Z1509⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨(R u126 Z2973 126),(R Z6932 u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3232 u64 64),(R Z7140 u94 94),(R Z87 u70 70)⟩,⟨Z1030,Z4270,(R Z7841 u64 64),Z1030⟩,⟨Z1769,Z5359,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6346 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3420,(R (R Z7376 u16 16) u64 64),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u22 Z1214 22),Z4554,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1939,Z5679,Z1939,Z1939⟩,⟨Z2670,(R Z6586 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z567,Z3672,Z7507,Z567⟩,⟨Z1409,Z4927,Z1409,Z1409⟩,⟨(R u72 Z2095 72),Z5769,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2843,(R Z6828 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z822,Z3875,Z7669,Z822⟩,⟨Z1584,Z5051,Z1584,Z1584⟩,⟨(R u107 Z2274 107),Z6000,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3007 43),(R Z6955 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z150,(R u126 Z3294 126),(R Z7261 u94 94),Z150⟩,⟨(R u22 Z1096 22),Z4472,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z1802 43),Z5378,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),(R Z6414 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z3500,Z7411,(R u72 (R Z400 u70 70) 72)⟩,⟨(R Z1275 u26 26),Z4574,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5704,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2712 113),(R Z6670 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z617,Z3733,(R Z7556 u64 64),Z617⟩,⟨(R Z1437 u26 26),Z4992,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2201,Z5792,Z2201,Z2201⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨(R Z932 u86 86),Z4056,(R Z7737 u94 94),(R Z932 u86 86)⟩,⟨Z1611,Z5252,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R (R Z6068 u70 70) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R Z6974 u70 70),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3102,(R Z7012 u70 70),(R u65 Z20 65)⟩,⟨Z993,Z4104,(R Z7784 u94 94),Z993⟩,⟨Z1658,Z5278,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6182,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3321,(R (R Z7331 u16 16) u64 64),(R u72 Z186 72)⟩,⟨(R u22 Z1121 22),Z4512,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z1862,Z5407,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6470,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3575,(R Z7444 u94 94),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),Z4626,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2049,Z5728,Z2049,Z2049⟩,⟨(R Z2783 u86 86),(R Z6774 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z746 u16 16),Z3800,Z7612,(R Z746 u16 16)⟩,⟨Z1468,Z5015,Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z5819,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3150 109),(R Z7044 u94 94),(R u1 Z38 1)⟩,⟨Z1009,Z4224,Z7805,Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5303,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6300,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z315,Z3373,(R (R Z7361 u16 16) u64 64),Z315⟩,⟨(R u87 Z1190 87),Z4536,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1889,Z5665,Z1889,Z1889⟩,⟨Z2653,Z6560,Z2653,Z2653⟩⟩,⟨⟨(R u43 Z531 43),Z3632,Z7475,(R u43 Z531 43)⟩,⟨Z1383,Z4694,Z1383,Z1383⟩,⟨(R u72 Z2082 72),Z5755,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2821,Z6802,Z2821,Z2821⟩⟩,⟨⟨Z810,Z3848,(R Z7654 u94 94),Z810⟩,⟨(R Z1516 u94 94),Z5035,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),Z5863,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z2983 126),(R Z6936 u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3237,(R Z7175 u16 16),(R u1 Z92 1)⟩,⟨Z1035,Z4276,Z1035,Z1035⟩,⟨Z1774,Z5364,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6356,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3436,(R (R Z7382 u16 16) u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1232 87),Z4558,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1959,Z5684,Z1959,Z1959⟩,⟨Z2674,(R Z6592 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z588 u16 16),Z3682,Z7523,(R Z588 u16 16)⟩,⟨Z1413,Z4940,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5775,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,Z6840,Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3883,Z7678,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1594 u23 23),Z5197,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2278 107),(R (R Z6040 u16 16) u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3016 43),(R Z6961 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3300,(R Z7294 u16 16),(R Z163 u8 8)⟩,⟨(R u22 Z1100 22),Z4476,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u107 Z1819 107),Z5383,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6428,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z404 72),Z3506,Z7415,(R u72 Z404 72)⟩,⟨(R u90 Z1281 90),Z4586,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1996,Z5710,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z6712 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3756,Z7573,(R u45 Z634 45)⟩,⟨(R u90 Z1443 90),Z4996,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨Z2877,Z6869,Z2877,Z2877⟩⟩,⟨⟨(R Z959 u23 23),Z4076,Z7742,(R Z959 u23 23)⟩,⟨(R u87 Z1615 87),Z5257,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2322 109),(R Z6078 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3066,(R Z6978 u70 70),Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3117 45),(R Z7022 u70 70),(R u65 Z24 65)⟩,⟨Z997,Z4117,(R Z7788 u94 94),Z997⟩,⟨Z1671,Z5282,Z1671,Z1671⟩,⟨(R Z2457 u16 16),(R Z6256 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3325,(R Z7336 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z1178 87),Z4518,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1875,Z5414,Z1875,Z1875⟩,⟨Z2626,Z6478,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z498 78),Z3589,(R Z7455 u94 94),(R u78 Z498 78)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4640,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨Z2792,(R Z6784 u94 94),Z2792,Z2792⟩⟩,⟨⟨Z750,Z3818,Z7619,Z750⟩,⟨Z1477,Z5020,Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z5827,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R (R Z6920 u16 16) u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3189 126),Z7076,(R u1 Z44 1)⟩,⟨Z1018,Z4236,(R Z7822 u64 64),Z1018⟩,⟨Z1743,Z5309,Z1743,Z1743⟩,⟨(R u113 Z2507 113),(R Z6314 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3385,(R (R Z7366 u16 16) u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1195 87),Z4540,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z1899 45),Z5669,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2661,(R Z6574 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z548 107),Z3639,(R Z7482 u64 64),(R u107 Z548 107)⟩,⟨Z1388,Z4705,Z1388,Z1388⟩,⟨Z2087,Z5760,Z2087,Z2087⟩,⟨(R u87 Z2828 87),Z6811,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u72 Z814 72) 78),Z3859,(R Z7658 u94 94),(R u78 (R u72 Z814 72) 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5041,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2250 43),(R Z5954 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2988 90),(R Z6940 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3258,Z7215,(R u65 Z115 65)⟩,⟨Z1040,Z4292,Z1040,Z1040⟩,⟨Z1780,Z5368,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3462,(R Z7392 u16 16),(R u72 Z386 72)⟩,⟨(R u87 Z1236 87),Z4564,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1966,Z5693,Z1966,Z1966⟩,⟨Z2678,Z6608,Z2678,Z2678⟩⟩,⟨⟨Z605,Z3691,(R Z7533 u94 94),Z605⟩,⟨Z1421,Z4944,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z6850 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3898,(R Z7684 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1603 87),Z5204,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2300 45),(R Z6050 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),(R Z6965 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R u126 Z3304 126),(R Z7299 u16 16),(R Z167 u8 8)⟩,⟨(R u22 Z1104 22),Z4480,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1837,Z5387,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3524,Z7420,(R u65 Z437 65)⟩,⟨(R u90 Z1287 90),Z4596,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2015,Z5714,Z2015,Z2015⟩,⟨Z2731,(R (R Z6722 u70 70) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3761,(R Z7579 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1448,Z5001,Z1448,Z1448⟩,⟨(R u43 Z2214 43),Z5802,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2881,(R Z6873 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u87 Z968 87),Z4080,(R Z7770 u94 94),(R u87 Z968 87)⟩,⟨Z1621,Z5264,Z1621,Z1621⟩,⟨(R u109 Z2326 109),(R Z6090 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R (R Z6991 u64 64) u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3125 45),(R (R Z7026 u64 64) u70 70),(R u65 Z28 65)⟩,⟨Z1001,Z4192,(R (R Z7793 u64 64) u94 94),Z1001⟩,⟨(R Z1675 u94 94),Z5287,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2479,(R Z6268 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z232 65),Z3337,(R (R Z7342 u16 16) u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),Z4524,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1880,Z5656,Z1880,Z1880⟩,⟨Z2639,Z6488,Z2639,Z2639⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3609,(R Z7459 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1362,Z4656,Z1362,Z1362⟩,⟨Z2061,Z5742,Z2061,Z2061⟩,⟨Z2804,Z6788,Z2804,Z2804⟩⟩,⟨⟨Z774,Z3827,(R Z7629 u64 64),Z774⟩,⟨Z1490,Z5024,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z6927 u16 16) u70 70),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7100,(R u65 Z65 65)⟩,⟨Z1026,Z4252,Z7834,Z1026⟩,⟨Z1754,Z5355,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6328,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3412,(R Z7371 u16 16),(R u72 Z330 72)⟩,⟨(R u87 Z1199 87),Z4550,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1924 109),Z5674,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,(R Z6581 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u107 Z557 107),Z3653,Z7493,(R u107 Z557 107)⟩,⟨Z1399,Z4720,Z1399,Z1399⟩,⟨(R u72 Z2091 72),Z5764,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u87 Z2833 87),Z6821,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u72 Z818 72) 78),Z3863,Z7663,(R u78 (R u72 Z818 72) 78)⟩,⟨Z1576,Z5046,Z1576,Z1576⟩,⟨(R u107 Z2270 107),Z5978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2992 90),(R Z6944 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,Z7234,(R u65 Z128 65)⟩,⟨(R Z1068 u23 23),Z4312,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1789 43),Z5374,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6404,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z396 72),Z3467,Z7405,(R u72 Z396 72)⟩,⟨(R u72 Z1246 72),Z4570,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z1972,Z5698,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z613,Z3716,(R Z7537 u94 94),Z613⟩,⟨Z1431,Z4948,Z1431,Z1431⟩,⟨Z2177,Z5787,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R Z6854 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z3930,(R (R Z7704 u64 64) u94 94),(R Z907 u26 26)⟩,⟨(R u87 Z1607 87),Z5248,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2308 45),(R Z6058 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),(R Z6969 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z176,Z3308,(R (R Z7311 u16 16) u94 94),Z176⟩,⟨(R u22 Z1108 22),Z4488,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1849,Z5393,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6452,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z463,Z3551,Z7426,Z463⟩,⟨(R u90 Z1336 90),Z4604,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2021,Z5719,Z2021,Z2021⟩,⟨(R u22 Z2750 22),(R (R Z6730 u64 64) u70 70),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u109 Z664 109),Z3765,(R Z7597 u94 94),(R u109 Z664 109)⟩,⟨(R u90 Z1453 90),Z5005,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2221 43),Z5807,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R Z6888 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u87 Z979 87),Z4088,(R Z7776 u94 94),(R u87 Z979 87)⟩,⟨Z1630,Z5269,Z1630,Z1630⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,(R (R Z7001 u70 70) u94 94),Z3083,Z3083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3099,(R (R Z7006 u70 70) u94 94),(R u1 Z9 1)⟩,⟨Z990,Z4098,(R (R Z7781 u64 64) u94 94),Z990⟩,⟨(R (R Z1650 u16 16) u64 64),Z5274,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6136 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z182,Z3318,(R Z7327 u16 16),Z182⟩,⟨(R u22 Z1113 22),Z4500,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1858,Z5403,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6464,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3560,Z7432,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),Z4618,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2046,Z5725,Z2046,Z2046⟩,⟨Z2772,Z6758,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z3794,(R Z7602 u94 94),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1464,Z5012,Z1464,Z1464⟩,⟨(R u107 Z2226 107),Z5815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,(R (R Z6901 u16 16) u70 70),Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3143 109),(R (R Z7033 u64 64) u70 70),Z35⟩,⟨Z1006,Z4216,Z7798,Z1006⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5294,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2485 u110 110),(R (R Z6292 u16 16) u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨(R u22 Z266 22),Z3357,(R Z7357 u16 16),(R u22 Z266 22)⟩,⟨(R u87 Z1187 87),Z4533,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1886,Z5662,Z1886,Z1886⟩,⟨Z2650,(R Z6532 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R u43 Z522 43),Z3618,Z7468,(R u43 Z522 43)⟩,⟨Z1371,Z4680,Z1371,Z1371⟩,⟨Z2077,Z5749,Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R Z6797 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z806 78),Z3842,Z7648,(R u78 Z806 78)⟩,⟨(R Z1513 u94 94),Z5030,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),Z5856,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2976 90),(R Z6933 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z3234 u64 64),(R Z7141 u94 94),Z88⟩,⟨Z1031,Z4271,(R Z7847 u64 64),Z1031⟩,⟨Z1770,Z5360,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6348 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3432,(R Z7377 u16 16),(R u72 Z335 72)⟩,⟨(R u22 Z1216 22),Z4555,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨Z2671,(R Z6587 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z579,Z3674,Z7508,Z579⟩,⟨Z1410,Z4928,Z1410,Z1410⟩,⟨Z2096,Z5770,Z2096,Z2096⟩,⟨Z2844,(R Z6830 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z823 72),Z3880,(R Z7672 u64 64),(R u72 Z823 72)⟩,⟨Z1585,Z5053,Z1585,Z1585⟩,⟨(R u107 Z2275 107),Z6012,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),(R (R Z6958 u64 64) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z156,Z3295,(R Z7262 u94 94),Z156⟩,⟨(R u22 Z1097 22),Z4473,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1807,Z5379,Z1807,Z1807⟩,⟨(R u113 Z2549 113),(R Z6416 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z3501,Z7412,(R u72 (R Z401 u70 70) 72)⟩,⟨(R Z1276 u26 26),Z4575,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5706,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2713 113),(R Z6672 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z3735,Z7568,Z618⟩,⟨(R u90 Z1440 90),Z4993,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R Z2202 u110 110),Z5793,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2870,Z6863,Z2870,Z2870⟩⟩,⟨⟨Z936,Z4058,(R Z7738 u94 94),Z936⟩,⟨(R u87 Z1612 87),Z5253,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),(R Z6070 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,(R Z6975 u70 70),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3103,(R Z7016 u70 70),(R u65 Z21 65)⟩,⟨Z994,Z4106,(R Z7785 u94 94),Z994⟩,⟨Z1659,Z5279,Z1659,Z1659⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6232 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z187,Z3322,(R Z7333 u16 16),Z187⟩,⟨(R u87 Z1175 87),Z4514,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1863,Z5408,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6472,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3578,Z7447,(R u90 Z495 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4628,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,⟨Z2787,(R (R Z6778 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3803,Z7613,(R Z747 u16 16)⟩,⟨Z1471,Z5016,Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z5823,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z6913 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3151 109),(R (R Z7059 u16 16) u94 94),(R u1 Z39 1)⟩,⟨Z1014,Z4228,(R Z7814 u64 64),Z1014⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z6302,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z318,Z3375,(R (R Z7362 u16 16) u94 94),Z318⟩,⟨(R u87 Z1191 87),Z4537,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1890,Z5666,Z1890,Z1890⟩,⟨Z2654,(R Z6568 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u107 Z542 107),Z3633,Z7476,(R u107 Z542 107)⟩,⟨Z1384,Z4696,Z1384,Z1384⟩,⟨(R u72 Z2084 72),Z5756,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u87 Z2822 87),(R Z6805 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z811 72),Z3849,(R Z7655 u94 94),(R u72 Z811 72)⟩,⟨(R Z1517 u94 94),Z5036,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),Z5865,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z2984 126),(R (R Z6937 u70 70) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3238,(R (R Z7179 u16 16) u94 94),(R u1 Z100 1)⟩,⟨Z1036,Z4280,Z1036,Z1036⟩,⟨Z1775,Z5365,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z6366 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3437,(R Z7383 u16 16),(R u87 Z346 87)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z4559,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z1962,Z5686,Z1962,Z1962⟩,⟨Z2675,(R Z6596 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R Z590 u16 16),Z3683,Z7525,(R Z590 u16 16)⟩,⟨Z1418,Z4941,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5776,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z6842,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3884,(R Z7681 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1599,Z5198,Z1599,Z1599⟩,⟨Z2294,(R Z6042 u70 70),Z2294,Z2294⟩,⟨(R u43 Z3018 43),(R (R Z6962 u70 70) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u126 Z3301 126),(R Z7295 u16 16),(R Z164 u8 8)⟩,⟨(R u22 Z1101 22),Z4477,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u107 Z1827 107),Z5384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 (R Z405 u70 70) 72),Z3512,Z7417,(R u72 (R Z405 u70 70) 72)⟩,⟨(R u90 Z1283 90),Z4588,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2006,Z5711,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6716 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3758,Z7574,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1444,Z4997,Z1444,Z1444⟩,⟨(R Z2206 u110 110),Z5798,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2878,Z6870,Z2878,Z2878⟩⟩,⟨⟨Z960,Z4077,Z7748,Z960⟩,⟨(R u87 Z1616 87),Z5258,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2323 109),(R Z6080 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z6980 u70 70),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3119 45),(R Z7023 u70 70),(R u65 Z25 65)⟩,⟨Z998,Z4118,(R (R Z7790 u64 64) u94 94),Z998⟩,⟨(R Z1672 u94 94),Z5284,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6260 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3326,(R Z7337 u16 16),(R u1 Z200 1)⟩,⟨(R u87 Z1179 87),Z4519,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1876,Z5653,Z1876,Z1876⟩,⟨Z2628,Z6482,Z2628,Z2628⟩⟩,⟨⟨(R u90 Z499 90),Z3591,(R Z7456 u94 94),(R u90 Z499 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4648,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2055,Z5737,Z2055,Z2055⟩,⟨Z2793,Z6785,Z2793,Z2793⟩⟩,⟨⟨Z762,Z3823,(R Z7622 u64 64),Z762⟩,⟨Z1479,Z5021,Z1479,Z1479⟩,⟨(R u107 Z2235 107),Z5828,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2949,(R (R Z6922 u16 16) u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3195 126),Z7078,(R u1 Z45 1)⟩,⟨Z1019,Z4238,(R Z7826 u64 64),Z1019⟩,⟨Z1745,Z5352,Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z6316 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3388,(R (R Z7368 u16 16) u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1196 87),Z4542,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z1904 45),Z5671,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,(R Z6576 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u107 Z551 107),Z3641,Z7483,(R u107 Z551 107)⟩,⟨Z1391,Z4707,Z1391,Z1391⟩,⟨(R u72 Z2088 72),Z5761,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2830,Z6812,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z815 78),Z3860,(R (R Z7659 u64 64) u94 94),(R u78 Z815 78)⟩,⟨Z1572,Z5042,Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z5956 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z2989 126),(R Z6941 u70 70),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3260,(R Z7218 u94 94),(R u65 Z117 65)⟩,⟨Z1041,Z4294,Z1041,Z1041⟩,⟨Z1781,Z5369,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6384,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z387 72),Z3463,(R (R Z7396 u16 16) u64 64),(R u72 Z387 72)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z4566,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z1967,Z5694,Z1967,Z1967⟩,⟨Z2679,Z6609,Z2679,Z2679⟩⟩,⟨⟨Z608,Z3707,(R Z7534 u94 94),Z608⟩,⟨Z1422,Z4945,Z1422,Z1422⟩,⟨Z2155,Z5782,Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z6851 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3906,(R Z7686 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5205,Z1604,Z1604⟩,⟨(R u45 Z2301 45),(R Z6052 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3035 107),(R Z6966 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u126 Z3305 126),(R Z7302 u16 16),(R u72 Z172 72)⟩,⟨(R u22 Z1105 22),Z4482,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1841,Z5389,Z1841,Z1841⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3528,(R Z7422 u64 64),(R u65 Z440 65)⟩,⟨Z1293,Z4598,Z1293,Z1293⟩,⟨Z2017,Z5716,Z2017,Z2017⟩,⟨Z2734,(R Z6724 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z659 109),Z3762,(R Z7588 u94 94),(R u109 Z659 109)⟩,⟨Z1449,Z5002,Z1449,Z1449⟩,⟨(R u43 Z2216 43),Z5803,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,Z6875,Z2882,Z2882⟩⟩,⟨⟨(R u87 Z969 87),Z4082,(R Z7772 u94 94),(R u87 Z969 87)⟩,⟨Z1625,Z5265,Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3076,(R (R Z6992 u70 70) u94 94),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 (R u109 Z3134 109) 126),(R Z7027 u70 70),(R u65 Z29 65)⟩,⟨Z1002,Z4206,(R Z7794 u94 94),Z1002⟩,⟨Z1676,Z5288,Z1676,Z1676⟩,⟨Z2481,(R Z6270 u16 16),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z233 65),Z3339,(R Z7348 u16 16),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),Z4526,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1881,Z5657,Z1881,Z1881⟩,⟨Z2645,(R Z6490 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u90 Z505 90),Z3613,(R (R Z7460 u64 64) u94 94),(R u90 Z505 90)⟩,⟨Z1365,Z4660,Z1365,Z1365⟩,⟨Z2063,Z5743,Z2063,Z2063⟩,⟨(R Z2810 u23 23),Z6789,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z775,Z3828,Z7633,Z775⟩,⟨Z1492,Z5025,Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z5843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2970 u26 26),(R (R Z6928 u16 16) u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7109 u94 94),(R u65 Z69 65)⟩,⟨Z1027,Z4266,(R Z7836 u64 64),Z1027⟩,⟨Z1755,Z5356,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6332,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3413,(R Z7372 u16 16),(R u72 Z331 72)⟩,⟨(R u87 Z1200 87),Z4551,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z1925 109),Z5675,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z6582 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z558 107),Z3654,Z7494,(R u107 Z558 107)⟩,⟨Z1400,Z4728,Z1400,Z1400⟩,⟨Z2092,Z5765,Z2092,Z2092⟩,⟨Z2834,Z6823,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z819 78),Z3864,Z7665,(R u78 Z819 78)⟩,⟨Z1578,Z5047,Z1578,Z1578⟩,⟨(R u107 Z2271 107),Z5982,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,(R (R Z6945 u64 64) u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 Z3291 126),(R Z7257 u94 94),(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),Z4469,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z1792 43),Z5375,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z397 72),Z3488,Z7406,(R u72 Z397 72)⟩,⟨(R u72 Z1247 72),Z4571,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R Z6628 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z614,Z3719,(R (R Z7538 u64 64) u94 94),Z614⟩,⟨Z1432,Z4949,Z1432,Z1432⟩,⟨Z2178,Z5789,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R Z6855 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),Z3934,(R Z7734 u94 94),(R u90 Z923 90)⟩,⟨Z1608,Z5249,Z1608,Z1608⟩,⟨(R u45 Z2309 45),(R Z6062 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),(R (R Z6970 u64 64) u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z177,Z3309,(R Z7320 u16 16),Z177⟩,⟨(R u22 Z1109 22),Z4492,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1850,Z5394,Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6454,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z474,Z3553,Z7427,Z474⟩,⟨(R u90 Z1337 90),Z4606,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2025,Z5720,Z2025,Z2025⟩,⟨(R Z2755 u62 62),Z6735,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z698 78),Z3767,(R Z7598 u94 94),(R u78 Z698 78)⟩,⟨(R u90 Z1454 90),Z5006,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2222 43),Z5808,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2886,(R (R Z6892 u70 70) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u87 Z980 87),Z4090,(R Z7777 u94 94),(R u87 Z980 87)⟩,⟨Z1636,Z5270,Z1636,Z1636⟩,⟨(R u45 Z2334 45),Z6122,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,(R (R Z7002 u70 70) u94 94),Z3089,Z3089⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38335 ok38335)
