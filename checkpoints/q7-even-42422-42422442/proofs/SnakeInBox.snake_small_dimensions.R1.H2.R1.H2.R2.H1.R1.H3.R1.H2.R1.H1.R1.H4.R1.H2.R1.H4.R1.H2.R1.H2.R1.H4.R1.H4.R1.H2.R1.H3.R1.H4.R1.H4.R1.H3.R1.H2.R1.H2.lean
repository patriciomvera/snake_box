import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s42104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 9445795908718429044778) (lf 57349)) (node (lf 15906250925) (lf 900827138461597726) (lf 15906250925) (lf 15906250925)) (node (lf 97926681115943859833552900) (lf 9150666019036560490540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8781532959386884407304) (lf 7315693605) (lf 7315693605))) (node (node (lf 1400971) (lf 17249018097) (lf 8707908139066776682552) (lf 1400971)) (node (lf 62126769446957) (lf 918839882200645667) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551710789) (lf 8265096210403906191418) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 9445804900524521013262) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 3211569) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 8855446078252865290324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040714415) (lf 9002776810074652622884) (lf 16040714415) (lf 16040714415))) (node (node (lf 127005338427527) (lf 3514795) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576082975) (lf 1008901980485435432) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 1153055659186454644) (lf 1728667) (lf 1728667)) (node (lf 68727597867093) (lf 828753594928267302) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597575) (lf 70926889492541) (lf 882802288551755824) (lf 1597575)) (node (lf 34637770743823) (lf 107215269134376) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503843527) (lf 8855337970971087274030) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 882783596853755918) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301854223) (lf 3162371) (lf 1071964470836232252) (lf 5301854223)) (node (lf 131954281685164) (lf 1008916278633300040) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 1062942977795899412) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1532059) (lf 3522875) (lf 1532059) (lf 1532059)) (node (lf 1515703) (lf 7822257243650597011486) (lf 1515703) (lf 1515703)) (node (lf 9003002018649834406084) (lf 950349690858405902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186193) (lf 8560118002699601379364) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 31339370061861) (lf 3260781) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325111) (lf 918844280247222312) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 8707601867903835865096) (lf 14832804045) (lf 14832804045)) (node (lf 16980549861) (lf 8707800042780114944038) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 1153060609606910172) (lf 9002893910262034235440) (lf 13221568645)) (node (lf 131404458762415) (lf 1116987276527599660) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500754985) (lf 7231889366900686536718) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 122889) (lf 3522833) (lf 1153052355081388092) (lf 122889)) (node (lf 16443187379) (lf 1117015863829921888) (lf 16443187379) (lf 16443187379)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 134148203708436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 855771350710796430) (lf 3293509) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576115755) (lf 9150485867354883948574) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 1153037514090479652) (lf 2023623) (lf 2023623)) (node (lf 132507192074417) (lf 8560172045895129923620) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 90068884532267569981440010) (lf 3178869) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 70922862583865) (lf 1117024657037197352) (lf 70922862583865) (lf 70922862583865)) (node (lf 140752589652176) (lf 7674611221371986198536) (lf 140752589652176) (lf 140752589652176)) (node (lf 16577781943) (lf 8707664936990316838954) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 137455464202430) (lf 1044932977064640562) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1135002774548742190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 9298167919530025418806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 9445561706144642564110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 3309861) (lf 8707908152260916215888) (lf 12013756563)) (node (lf 34638307581975) (lf 927828389891735582) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965261) (lf 9298276015816687157320) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666798638) (lf 747687702123823140) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10773348923201055662114) (lf 3375445) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 68723839311931) (lf 9298239963929923944478) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711950553) (lf 116012436029500) (lf 16711950553) (lf 16711950553)) (node (lf 8892402629997261095088) (lf 9445831934216913190948) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 59926672416811) (lf 3416479) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115624272048) (lf 8264979109117012951084) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547)) (node (lf 141303956300009) (lf 9445588743135569625130) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 155655) (lf 16980599027) (lf 7231925414389403238448) (lf 155655)) (node (lf 26941189349415) (lf 954852741804097566) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111747289221) (lf 7084369475098456277038) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 17248952513) (lf 9445804923614265196600) (lf 13624270987)) (node (lf 7583703081) (lf 927848738507571264) (lf 7583703081) (lf 7583703081)) (node (lf 12249124497688531386436) (lf 9150666026733141884986) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 936838887815544852) (lf 16040943819) (lf 16040943819))) (node (node (lf 14564139145) (lf 3227955) (lf 14564139145) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 9150368773764572102686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 9298276022413756923988) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202605) (lf 792723698397610020) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1035927981061849222) (lf 3228003) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 837769590141796392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126020867216195738) (lf 74770817384456) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 13724936103172250566740) (lf 9445561719338782097446) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1335443) (lf 114852675792889672658288700) (lf 1071953475719888944) (lf 1335443)) (node (lf 61027123585063) (lf 123156241842216) (lf 61027123585063) (lf 61027123585063)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 6493992582353198022670) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 3285391) (lf 1062963868517138492) (lf 113810124955787)) (node (lf 11289920815357227327522) (lf 1008918477656555596) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100948774286038799349235726) (lf 7822347334334842257472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623227781164) (lf 855780690384781332) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12550627475) (lf 3309885) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 1062965520066510862) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926084153393) (lf 855774093315112996) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 57728185999397) (lf 3211631) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015642808479) (lf 1135017065582231592) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810637) (lf 6494001586253917896712) (lf 1810637) (lf 1810637)) (node (lf 2023543) (lf 9445777892120896274470) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 17249034431) (lf 8781587024572645507120) (lf 1105927)) (node (lf 131403384971431) (lf 878301994572759086) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 8265006136212335362102) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 792711603769704462) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 663567) (lf 3277077) (lf 8560226103384309628990) (lf 663567)) (node (lf 134152768077988) (lf 1117024662070427760) (lf 134152768077988) (lf 134152768077988)) (node (lf 5436465229) (lf 8265060189303468556360) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 1071964470836232212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 794689) (lf 3408201) (lf 794689) (lf 794689)) (node (lf 138001528610995) (lf 9150503881753393463326) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 116010288382000) (lf 1777753) (lf 1777753)) (node (lf 141303419347177) (lf 8560226089090658467876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 102815948431499) (lf 3309941) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362575929) (lf 6862972516317008347180) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 6789194527430081380360) (lf 942181) (lf 942181)) (node (lf 70926621122617) (lf 8707691958588081111082) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1122313) (lf 70926889590849) (lf 8707718984583891894322) (lf 1122313)) (node (lf 35737416622125) (lf 1008913531129298998) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769480) (lf 7527136375461634375738) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 1044913185855340558) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 151738241949714) (lf 3227943) (lf 9003074071839315427408) (lf 151738241949714)) (node (lf 93696104730989123407855638) (lf 1116979577059868702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7584096337) (lf 8265096220299510841420) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090831) (lf 8707610890496253411364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 15369347237) (lf 3359063) (lf 15369347237) (lf 15369347237)) (node (lf 11658900736126696767532) (lf 864785690750451752) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2040025) (lf 134154579509308) (lf 2040025) (lf 2040025)) (node (lf 1990771) (lf 8560054953404329705510) (lf 1990771) (lf 1990771))) (node (node (lf 33538393350181) (lf 3539325) (lf 33538393350181) (lf 33538393350181)) (node (lf 140750441873584) (lf 7822284272944942678060) (lf 140750441873584) (lf 140750441873584)) (node (lf 1925283) (lf 882780298319200264) (lf 1925283) (lf 1925283)) (node (lf 141303956283577) (lf 8781532978078582079530) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 828759092486406192) (lf 1106053)) (node (lf 34637904994343) (lf 1080953531370700830) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412670170696942895236) (lf 8264979110216524578862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413))) (node (node (lf 1679499) (lf 141304224751809) (lf 1044939574134423612) (lf 1679499)) (node (lf 132503030849709) (lf 1008913531800387648) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980293) (lf 7600959383852160712768) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 91263491948564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118759605059720) (lf 3424567) (lf 118759605059720) (lf 118759605059720)) (node (lf 66524279136297) (lf 7527091324072197799966) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990867) (lf 9298276037806919712880) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 8560081973902582349860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 22542605918217) (lf 3211625) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372719) (lf 900825483422728232) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389402717) (lf 6272631650169745866760) (lf 8389402717) (lf 8389402717)) (node (lf 139104664576213) (lf 1044926379994873894) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 141304224768237) (lf 8560145030894435418160) (lf 1409359877)) (node (lf 97318524510375) (lf 136350381572136) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120437257) (lf 8855446057362144362542) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 8707601871202370748430) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 3350935) (lf 1062977062656868412) (lf 113811198697607)) (node (lf 12282388627) (lf 1080977173353726030) (lf 12282388627) (lf 12282388627)) (node (lf 114912858267791) (lf 9298086860234290741312) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 1071953475719790612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 4228112399) (lf 3408193) (lf 4228112399) (lf 4228112399)) (node (lf 16711688377) (lf 7822284265248361283614) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038938879508502) (lf 14160461844) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111225898279995991730552880) (lf 1062939679261163556) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 57727649128457) (lf 3309935) (lf 57727649128457) (lf 57727649128457)) (node (lf 7084410014100092207262) (lf 1008919572671741992) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 778271) (lf 7674593206973476683784) (lf 778271) (lf 778271)) (node (lf 16712130803) (lf 7231916403891613597738) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617434119) (lf 16846348527) (lf 9003056039848619868208) (lf 2617434119)) (node (lf 105015105872015) (lf 918841538044854318) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 8265060179407863906358) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 8560081961807954444302) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219401) (lf 3408159) (lf 8560226106682844512324) (lf 5436219401)) (node (lf 1499191) (lf 1135043458626453624) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 8265069196502723313736) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 1153035862406725652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 417827) (lf 3391821) (lf 417827) (lf 417827)) (node (lf 138001260109995) (lf 9298086841542593069086) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 1044951123838697520) (lf 6510288969) (lf 6510288969)) (node (lf 141303419347121) (lf 8707908128071660404772) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6862972516324592599178) (lf 3424633) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362543153) (lf 7822203208151649861676) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 113643749955258445950943320) (lf 882798990016872490) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13490004103) (lf 70926621089889) (lf 855785088431390776) (lf 13490004103)) (node (lf 3288719401) (lf 900827140340645946) (lf 3288719401) (lf 3288719401)) (node (lf 5167996939) (lf 8855301948771138011194) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 1152999578522845198) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3457321) (lf 8781713156148537688168) (lf 1237015)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 9298239989218691383372) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058031) (lf 6789167521225479897124) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30239724216359) (lf 3359067) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244535) (lf 1008900880973791272) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 950373883738456132) (lf 1007691) (lf 1007691)) (node (lf 16443662515) (lf 7010555472807673069606) (lf 16443662515) (lf 16443662515))) (node (node (lf 97318390292645) (lf 878296495940796446) (lf 97318390292645) (lf 97318390292645)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1071931485487333384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956185273) (lf 8781587021274110623786) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 8707691961886615994416) (lf 1597573)) (node (lf 61026184060943) (lf 1134996726899245086) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217785703672605851654) (lf 8855301942174068244526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 738668406630416398) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161729888388) (lf 141303956250849) (lf 1153025966801928252) (lf 112161729888388)) (node (lf 1080969475564880044) (lf 1116999922857476160) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906513101) (lf 9150485886046581620800) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930637) (lf 1153012772662198292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3959676955) (lf 3227961) (lf 3959676955) (lf 3959676955)) (node (lf 1405189058732695606) (lf 9150404802561591132190) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 64327135043605) (lf 936823495659749384) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 9445525689442251440164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 57727649128487) (lf 3342697) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575599) (lf 1008911876090232872) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 7010501413119470108680) (lf 15101305045) (lf 15101305045)) (node (lf 139104933028053) (lf 1153012772662378534) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630683653) (lf 141304224653533) (lf 9445588746434104508464) (lf 4630683653)) (node (lf 105015240155303) (lf 1008900885470511148) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485877828) (lf 9298239972726016966702) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 747675607495917582) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837190347636870) (lf 3293449) (lf 1071986461069115452) (lf 927837190347636870)) (node (lf 16308920467) (lf 1080980471888609364) (lf 16308920467) (lf 16308920467)) (node (lf 936862535504150670) (lf 9298113881832055013440) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057823949) (lf 114354578489364) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87421510402190) (lf 3178821) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638710399003) (lf 9298023791147809767454) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777815) (lf 90165524004900) (lf 1777815) (lf 1777815)) (node (lf 132507192107217) (lf 7674701308757696561188) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 90067113590792198824411146) (lf 3457393) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592317) (lf 1117009263874179112) (lf 4362592317) (lf 4362592317)) (node (lf 141302345441489) (lf 9445480638052814864392) (lf 141302345441489) (lf 141302345441489)) (node (lf 2023667) (lf 8781442906086034505770) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208302727) (lf 140754267586798) (lf 9445795912016963928112) (lf 11208302727)) (node (lf 7010555477762724118670) (lf 1008901980485607470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668971721) (lf 9298086854736732602422) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 801718803024461838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3178789) (lf 8781713136357328388164) (lf 1543675923)) (node (lf 31339772698647) (lf 837756396002148382) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418185) (lf 9150593976835685220424) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 6272640672762163413028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1466531) (lf 3408207) (lf 1466531) (lf 1466531)) (node (lf 1126004372998013082) (lf 8855446048566051340318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 1098994319367241776) (lf 14564368585) (lf 14564368585)) (node (lf 132506789224625) (lf 8781713118765142343716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8633913991695749628042) (lf 3187075) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691389105) (lf 9297942734051098345516) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 801715504489578504) (lf 1876163) (lf 1876163)) (node (lf 113643749955258445145505848) (lf 1071950177185005610) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2885804043) (lf 17249050873) (lf 1098979471933276216) (lf 2885804043)) (node (lf 7583703087) (lf 1080971125435793466) (lf 7583703087) (lf 7583703087)) (node (lf 15772278987) (lf 8265060181606887161914) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 8707745986390446866446) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237127) (lf 3260715) (lf 9445831971600308535400) (lf 1237127)) (node (lf 105015642841255) (lf 9150359766565317345310) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 9150593980134220103758) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943823) (lf 7674611236765148987428) (lf 16040943823) (lf 16040943823))) (node (node (lf 88859811120682653817520134) (lf 3408225) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 864786790262095912) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1062965524495695952) (lf 2056413) (lf 2056413)) (node (lf 2007157) (lf 8707655927592038826022) (lf 2007157) (lf 2007157))) (node (node (lf 130303739125925) (lf 837759151492251678) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734412161093) (lf 9298113870836938735660) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7674701293364533772296) (lf 7047258181) (lf 7047258181)) (node (lf 9445854497302812229816) (lf 9003056036550084984874) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 90117) (lf 8389615731) (lf 9445831937515448074282) (lf 90117)) (node (lf 15906218149) (lf 918823944785068062) (lf 15906218149) (lf 15906218149)) (node (lf 117111747322053) (lf 9298239971626505338924) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549))) (node (node (lf 1663115) (lf 17249018081) (lf 9445777902016500924472) (lf 1663115)) (node (lf 7583703085) (lf 918839888039215168) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162629) (lf 8855446063959214129210) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9445831922122285285390) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282224791) (lf 3244337) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7527055295275178770462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823360118984) (lf 9150593983432754987092) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8855513644349823500462) (lf 9445498667844487168036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819750800901554310) (lf 3539297) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638307647519) (lf 1080959575597105192) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 6493893499862860808200) (lf 2056395) (lf 2056395)) (node (lf 13724936103172250681444) (lf 8560118003799113007142) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1204363) (lf 68727329366077) (lf 936845484885508144) (lf 1204363)) (node (lf 61027123585067) (lf 109962102112296) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165191) (lf 8265060175009817395246) (lf 13893165191) (lf 13893165191)) (node (lf 7986815079) (lf 1062927584632930318) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301985295) (lf 3187075) (lf 1098986069003108412) (lf 5301985295)) (node (lf 1466419) (lf 1008916280780783688) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 8855355995265201438784) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 1153014971685486612) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671579283) (lf 3178813) (lf 10671579283) (lf 10671579283)) (node (lf 16711622839) (lf 8264979101420431556638) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 950356287928270862) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 70926084186161) (lf 8707691955289546227748) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26940786647049) (lf 3309933) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911243935) (lf 927851479636181032) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353237) (lf 8781388844198808289288) (lf 16980353237) (lf 16980353237)) (node (lf 16980549845) (lf 9445669805729839185958) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1351813) (lf 1139548161054703836) (lf 9445615768031868780592) (lf 1351813)) (node (lf 131403519221903) (lf 1116999921515298860) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 7527136373262611120182) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 7674611224670521081870) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288457225) (lf 3178773) (lf 1153055653616320572) (lf 3288457225)) (node (lf 16443138213) (lf 1117015865977405536) (lf 16443138213) (lf 16443138213)) (node (lf 44535523156041) (lf 9298239982621621616704) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 140746078781460) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 532511) (lf 3342661) (lf 532511) (lf 532511)) (node (lf 94905178124558541550600218) (lf 7822338308443889827870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 950356289538883622) (lf 1630359) (lf 1630359)) (node (lf 141303419363537) (lf 8707745998485074772004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 102816082665643) (lf 3195253) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362592305) (lf 1135039055815114792) (lf 4362592305) (lf 4362592305)) (node (lf 140752589619408) (lf 8560054936911655288840) (lf 140752589619408) (lf 140752589619408)) (node (lf 2039929) (lf 9445534699940041080874) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208417415) (lf 2105473) (lf 1062947375842558002) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1135014320159031342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 9150666024534118629430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 855761998687207438) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 945853788618670227) (lf 3326245) (lf 8781695128555888640080) (lf 945853788618670227)) (node (lf 65425170161703) (lf 954849988058611742) (lf 65425170161703) (lf 65425170161703)) (node (lf 62128917192777) (lf 8265069198701746569292) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143398363182) (lf 7010510435711887654948) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 9298275992726942973982) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843417) (lf 127557509644348) (lf 1843417) (lf 1843417)) (node (lf 9445818464107209818288) (lf 6494019617145101828134) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33538124898341) (lf 3441021) (lf 33538124898341) (lf 33538124898341)) (node (lf 1153027620231119024) (lf 7379562415175108132908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (node (lf 141303956299961) (lf 7674728333653995716650) (lf 141303956299961) (lf 141303956299961))))) (node (node (node (node (lf 155659) (lf 16980599019) (lf 8560090987698906873904) (lf 155659)) (node (lf 34637904994347) (lf 954870333990141982) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 17248821441) (lf 9445831945212029468728) (lf 11476885643)) (node (lf 7583834161) (lf 954868685058244672) (lf 7583834161) (lf 7583834161)) (node (lf 12249124504285802504266) (lf 9298239979323086733370) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 1062939679260966932) (lf 16040943787) (lf 16040943787))) (node (node (lf 12349259912) (lf 3277107) (lf 12349259912) (lf 12349259912)) (node (lf 1515577) (lf 9297942726354516951070) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 9150666047623862812768) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 7010555471708161441828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8486322024707295297670) (lf 3309923) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405487) (lf 864791188308672552) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810525) (lf 936823494652624904) (lf 1810525) (lf 1810525)) (node (lf 139104933028083) (lf 855775192826740774) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597587) (lf 114852675792889672121417788) (lf 1098975073886765104) (lf 1597587)) (node (lf 61026049777679) (lf 123158389325864) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 9150512897748741242926) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 738668408241160206) (lf 7986798631) (lf 7986798631))) (node (node (lf 113811198697611) (lf 3293443) (lf 1071971067906097212) (lf 113811198697611)) (node (lf 11289920813158002606098) (lf 1008918479804039244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929465358) (lf 8265069192104676802624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 882802288551657492) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12550627467) (lf 3211583) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 7379562407478526738462) (lf 1581241) (lf 1581241)) (node (lf 974937) (lf 1071972719321268238) (lf 974937) (lf 974937)) (node (lf 62129454063665) (lf 882795691481989156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 57727112224777) (lf 3244399) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 927853678659469352) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 6567788562548890320904) (lf 2072797) (lf 2072797)) (node (lf 8121147507) (lf 6789194546121779052586) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1006706695) (lf 17249001711) (lf 9445669811227397324848) (lf 1006706695)) (node (lf 105015105904783) (lf 864786796906020910) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147913) (lf 8855301946572114755638) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 7010555459613533536270) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5436219407) (lf 3293461) (lf 8707800055974254477374) (lf 5436219407)) (node (lf 16376070322) (lf 1135039058432458864) (lf 16376070322) (lf 16376070322)) (node (lf 53331750412361) (lf 8855355999663247949896) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 1153029265336860692) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 303139) (lf 3424585) (lf 303139) (lf 303139)) (node (lf 105015911211163) (lf 9298077834343338311710) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 950363986791481392) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856721) (lf 8707800041680603316260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 129204227498123) (lf 3252619) (lf 129204227498123) (lf 129204227498123)) (node (lf 70922862567481) (lf 7379481350381815316524) (lf 70922862567481) (lf 70922862567481)) (node (lf 876647) (lf 792708305234821128) (lf 876647) (lf 876647)) (node (lf 66528306077753) (lf 9002839863767970807850) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4899020805) (lf 70926889525345) (lf 9445588747533616136242) (lf 4899020805)) (node (lf 3288719405) (lf 1080971125167358006) (lf 3288719405) (lf 3288719405)) (node (lf 8560262142083443753096) (lf 7600923351756606799930) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425608) (lf 1062927584633257998) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1243039678052057092) (lf 3260711) (lf 9445795929609149972560) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 1134993975837786142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090799) (lf 8781397866791225835556) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15369281669) (lf 3408215) (lf 15369281669) (lf 15369281669)) (node (lf 1423205656064114732) (lf 900814488306286632) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 761931) (lf 140746078969916) (lf 761931) (lf 761931)) (node (lf 7852679219) (lf 8707628905994274553894) (lf 7852679219) (lf 7852679219))) (node (node (lf 59926672416805) (lf 3383707) (lf 59926672416805) (lf 59926672416805)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 936823494652952584) (lf 1990851) (lf 1990851)) (node (lf 136905641238745) (lf 9445615764733333897258) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138821) (lf 2056379) (lf 7010591507102250238000) (lf 1138821)) (node (lf 26941189316623) (lf 1080971123556745246) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 7600923345159537033262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933))) (node (node (lf 1417349) (lf 141304224686305) (lf 1062953972912341052) (lf 1417349)) (node (lf 132504104607919) (lf 1080969474624847936) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906480331) (lf 7822320312737077985344) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 882796790993436692) (lf 1941613) (lf 1941613))) (node (node (lf 118759605059720) (lf 3473719) (lf 118759605059720) (lf 118759605059720)) (node (lf 66524816023593) (lf 7822239229252087496734) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728659) (lf 116007604027400) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 8707655926492527198244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 57727112241189) (lf 3228009) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372703) (lf 918839882200645672) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 6493992579054663139336) (lf 6241820749) (lf 6241820749)) (node (lf 16980549875) (lf 1062940778772791334) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483101701) (lf 139105067245805) (lf 8707718983484380266544) (lf 2483101701)) (node (lf 105015240155307) (lf 136352529055784) (lf 105015240155307) (lf 105015240155307)) (node (lf 57730333745221) (lf 9150593962542034059310) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 6272640660667535507470) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3449251) (lf 1071984262045827132) (lf 113811198828687)) (node (lf 16308953267) (lf 1117005970372755534) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967695) (lf 8265096213702441074752) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 1153018270220419092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86441664369572064459407374) (lf 3440961) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 8265006123018195828766) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 129756532932628) (lf 1777875) (lf 1777875)) (node (lf 111225898279994892218925104) (lf 1071946878650122276) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 57728185999369) (lf 3342703) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 1080977167783411752) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 2040055) (lf 7674638261661448142890) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4765048839) (lf 16846348479) (lf 9445777897618454413360) (lf 4765048839)) (node (lf 131404458746023) (lf 954870335063883822) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 8855355989767643299894) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487591464) (lf 8707655914397899292686) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 663601) (lf 3440927) (lf 8707800059272789360708) (lf 663601)) (node (lf 34638441930803) (lf 774706000279437342) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223439) (lf 8855365006862502707272) (lf 6510223439) (lf 6510223439)) (node (lf 9298226494919463764140) (lf 1071986461069115412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1351843) (lf 3457357) (lf 1351843) (lf 1351843)) (node (lf 855786745484361882) (lf 8265096195010743402526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 1062946276331118640) (lf 8120967257) (lf 8120967257)) (node (lf 132507057660081) (lf 8781695104366632828964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8633913991695816810658) (lf 3449251) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 70922862534705) (lf 8264925065921484406828) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 8560081958509419560968) (lf 1892581) (lf 1892581)) (node (lf 113643749955258445950943288) (lf 936842186350624810) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13490004101) (lf 70926621089857) (lf 1044936275599523896) (lf 13490004101)) (node (lf 62125695688745) (lf 927848738104918074) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893214411) (lf 9150449853951027707962) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 7674701296663068655630) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3162411) (lf 9003074085033454960744) (lf 3691241495)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 9298276018015710412876) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 765702100633337892) (lf 16175194319) (lf 16175194319))) (node (node (lf 88858040197222780681601030) (lf 3391835) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244527) (lf 1080958476085461032) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 1062965523690389572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880243) (lf 7231916401692590342182) (lf 16577880243) (lf 16577880243))) (node (node (lf 11879686315) (lf 878297595452440606) (lf 11879686315) (lf 11879686315)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1098953083654209544) (lf 1876069) (lf 1876069)) (node (lf 136904835801273) (lf 9002947950159027896362) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138823) (lf 70926889607277) (lf 9002839867066505691184) (lf 1138823)) (node (lf 34637770743847) (lf 1135014319085289502) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893181639) (lf 9150449847353957941294) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 765690004797292558) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 141303956250817) (lf 936856480001851452) (lf 1171471)) (node (lf 131953275027628) (lf 1135012670153392192) (lf 131953275027628) (lf 131953275027628)) (node (lf 14832738501) (lf 9298059838636526469184) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 93462515236884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302683) (lf 3277113) (lf 1302683) (lf 1302683)) (node (lf 1405189058262908968) (lf 9297978755151535980574) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 102762974726248130400632900) (lf 1062965519663857672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186217) (lf 801730897652367396) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31338833174537) (lf 3178861) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575583) (lf 1080969471201902632) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 7231862342004387381256) (lf 15101305037) (lf 15101305037)) (node (lf 16980582645) (lf 8560145025396877279270) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630814725) (lf 9445872513900345131228) (lf 7674728336952530599984) (lf 4630814725)) (node (lf 97318524477583) (lf 1008913530458210348) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135164195684672269221896) (lf 9298276001523035996206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 7674593210272011567118) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837191354310794) (lf 3326217) (lf 1099008059235991612) (lf 927837191354310794)) (node (lf 133603213631667) (lf 1117009268907638868) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656526) (lf 8855446067257749012544) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057823917) (lf 127550328635412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 104464276209814) (lf 3195205) (lf 104464276209814) (lf 104464276209814)) (node (lf 33539064487979) (lf 7527172388865490616350) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 116009483075620) (lf 1728711) (lf 1728711)) (node (lf 132507192107185) (lf 8560145024297365651492) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 90068884532267570048622626) (lf 3482023) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 70922862583869) (lf 1080987063388209192) (lf 70922862583869) (lf 70922862583869)) (node (lf 1153045214430691536) (lf 6494019600652427411464) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 16577880247) (lf 9002803834970951778346) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 140754267586750) (lf 9445804919216218685488) (lf 13355786375)) (node (lf 8781505959783715651750) (lf 1008913530592428078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013001) (lf 8265096208204882935862) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 828740400788733966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3195173) (lf 9445795923012080205892) (lf 1812111379)) (node (lf 65424767508519) (lf 864777994169024542) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 9298167929425630068808) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995278) (lf 6494001601647080685604) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1351717) (lf 3440975) (lf 1351717) (lf 1351717)) (node (lf 1126002723126591642) (lf 9150593953745941037086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885013) (lf 1153037514895786032) (lf 16711885013) (lf 16711885013)) (node (lf 141303419117745) (lf 9003074047650059616292) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (node (lf 141300197744825) (lf 7084369473998944649260) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131)) (node (lf 113643749955257345633878072) (lf 1098971775351881770) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 2885902347) (lf 17249050865) (lf 1153022668267028536) (lf 2885902347)) (node (lf 35737416605737) (lf 1116999922454822970) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893197963) (lf 8855355991966666555450) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 8707800029585975410702) (lf 7449960491) (lf 7449960491))) (node (node (lf 1499287) (lf 3326251) (lf 9445804952201567518828) (lf 1499287)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353741) (lf 9298167932724164952142) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943791) (lf 8560054952304818077732) (lf 16040943791) (lf 16040943791))) (node (node (lf 88859811120685952352403462) (lf 3440993) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356146207) (lf 900815587817930792) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 1153035862406750288) (lf 1810587) (lf 1810587)) (node (lf 68727597867123) (lf 9445525690541763067942) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15906218155) (lf 878304192522305566) (lf 15906218155) (lf 15906218155)) (node (lf 46734412128261) (lf 8855446056262632734764) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 8560145008904202862600) (lf 7047258149) (lf 7047258149)) (node (lf 9187586568371679461560) (lf 9445777894319919530026) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 155653) (lf 8389615675) (lf 801737494722134064) (lf 155653)) (node (lf 1062946280693907620) (lf 918841536971112478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 125907840344261) (lf 9298276000423524368428) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 9445615746041636225032) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 17249018049) (lf 9003074058645175894072) (lf 10403045515)) (node (lf 4362477609) (lf 918841539252813888) (lf 4362477609) (lf 4362477609)) (node (lf 59929625468997) (lf 9150593969139103825978) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 765702099425329172) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159239) (lf 3162419) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670284) (lf 9298167936022699835476) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 6567833613938326896676) (lf 1974385) (lf 1974385))) (node (node (lf 1035927981531652258) (lf 3162467) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96111964126363120197550110) (lf 1116988373152940072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1663131) (lf 639585917903945736) (lf 1663131) (lf 1663131)) (node (lf 13724918087124272316500) (lf 8707691956389057855526) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1335435) (lf 114852675792889672658419804) (lf 1044931877553012784) (lf 1335435)) (node (lf 61026049810447) (lf 113260637044776) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503777927) (lf 8855355985369596788782) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 6125057700878335901710) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 3219847) (lf 1153029265336860732) (lf 43433863667727)) (node (lf 63225878470707) (lf 1135017070347386952) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 9150503900445091135552) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 801737494051029012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671579275) (lf 3244349) (lf 10671579275) (lf 10671579275)) (node (lf 12953526455) (lf 8855274911780210950174) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269854716114) (lf 116008006680590) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129722499121) (lf 9002839860469435924516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 57727649128485) (lf 3342701) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325103) (lf 1008916274136809512) (lf 12819325103) (lf 12819325103)) (node (lf 1810645) (lf 9445471630853560107016) (lf 1810645) (lf 1810645)) (node (lf 16443547861) (lf 8707908129171172032550) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1613957) (lf 1153060609204256988) (lf 8560226095687728234544) (lf 1613957)) (node (lf 105015105904807) (lf 1135001675037114412) (lf 105015105904807) (lf 105015105904807)) (node (lf 110514274869385) (lf 7600923349557583544374) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 8707628892800135020558) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435940873) (lf 3195157) (lf 7674728344649111994430) (lf 5435940873)) (node (lf 16443187365) (lf 1135030262339436640) (lf 16443187365) (lf 16443187365)) (node (lf 53331750412365) (lf 9298276011418640646208) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 936856480001851412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 794655) (lf 3211591) (lf 794655) (lf 794655)) (node (lf 105015911276715) (lf 8265060166213724373022) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 792724800258048038) (lf 2023575) (lf 2023575)) (node (lf 141303419363505) (lf 8781532974780047196196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96218878664843) (lf 3228021) (lf 96218878664843) (lf 96218878664843)) (node (lf 70922862583857) (lf 1135043453861691432) (lf 70922862583857) (lf 70922862583857)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (node (lf 70926621139049) (lf 828755793951522858) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 13356032135) (lf 70926889590897) (lf 1098976173398392882) (lf 13356032135)) (node (lf 1450033) (lf 878307492667850806) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 9298276005921082507318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 882783596854083598) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 151734014066692) (lf 3162407) (lf 9445777915210640457808) (lf 151734014066692)) (node (lf 93694038668630720082395158) (lf 1008893184392364062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 8855365009061525962828) (lf 6510223433) (lf 6510223433)) (node (lf 13503516619794991923246) (lf 7674593222366639472676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10773348921001831055364) (lf 3473749) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68723839311917) (lf 819749693805658152) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 129756532932668) (lf 16711885001) (lf 16711885001)) (node (lf 9445818464106941382832) (lf 765703200144965670) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 59926403964965) (lf 3473789) (lf 59926403964965) (lf 59926403964965)) (node (lf 140750441922744) (lf 7527136367765052981292) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 9445561702846107680776) (lf 1990891) (lf 1990891)) (node (lf 136905775456441) (lf 8560172049193664806954) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 548883) (lf 16980598971) (lf 8707664940288851722288) (lf 548883)) (node (lf 26941189349391) (lf 1008895937332641822) (lf 26941189349391) (lf 26941189349391)) (node (lf 7822338331541218279556) (lf 9297978763947629002798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 141304224751857) (lf 882809985133166652) (lf 13624500363)) (node (lf 91882494649641645491191848) (lf 954870336271843392) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12249124504285802504260) (lf 9298276008120105762874) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846250155) (lf 1071946878649925652) (lf 16846250155) (lf 16846250155))) (node (node (lf 14496743560) (lf 3359031) (lf 14496743560) (lf 14496743560)) (node (lf 35737953558569) (lf 6863008537417445982238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 9298240000213807661152) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 7231916400593078714404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26940786663461) (lf 3342691) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 864793387331960872) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 1152996279987634184) (lf 6510321749) (lf 6510321749)) (node (lf 136905641320661) (lf 882796790993616934) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 7158066364012550996100) (lf 114852675792886373586534460) (lf 1153018270220517424) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 131952334995496) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729259987013) (lf 9298086850338686091310) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7231862345302922264590) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3318163) (lf 1098992666072973372) (lf 96217938911367)) (node (lf 11289920815357025861650) (lf 954876383787122766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967755) (lf 8855365002464456196160) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 1044931877552914452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1802394) (lf 3244351) (lf 1802394) (lf 1802394)) (node (lf 16711688377) (lf 7527136360068471586846) (lf 16711688377) (lf 16711688377)) (node (lf 974919) (lf 1153037512614084622) (lf 974919) (lf 974919)) (node (lf 70926083956785) (lf 936838887815741476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 31339370061833) (lf 3260783) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819292319) (lf 1008918473160097832) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 747672308961034248) (lf 794719) (lf 794719)) (node (lf 8121147495) (lf 792726996932493354) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2617319431) (lf 17249001663) (lf 8707908134668730171440) (lf 2617319431)) (node (lf 131404458746027) (lf 878307492130979886) (lf 131404458746027) (lf 131404458746027)) (node (lf 119311039013061) (lf 9298023804341949300790) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820840) (lf 7231916388498450808846) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 401417) (lf 3326229) (lf 8781587032269226901566) (lf 401417)) (node (lf 16376021156) (lf 1135039060579942512) (lf 16376021156) (lf 16376021156)) (node (lf 62127843434569) (lf 9150503904843137646664) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 1062963868517138452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 319523) (lf 3457353) (lf 319523) (lf 319523)) (node (lf 138001528610987) (lf 8265069173412979130398) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 950367285326413872) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856689) (lf 9002947946860493013028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102816082649227) (lf 3375481) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362575921) (lf 7527055302971760164908) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 7010555456314998652936) (lf 942183) (lf 942183)) (node (lf 70926621024345) (lf 9445561721537805353002) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 4899282953) (lf 70926889525313) (lf 8707800049377184710706) (lf 4899282953)) (node (lf 62125695688749) (lf 864793393975787578) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663051) (lf 7822284280641524072506) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1071934784022216718) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1243039678052057092) (lf 3309863) (lf 9445804936808404729936) (lf 1243039678052057092)) (node (lf 105015777091763) (lf 6420241643651337650206) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 9150593979034708475980) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 9445480653445977653284) (lf 16175194343) (lf 16175194343))) (node (node (lf 1026915284114751620) (lf 3424599) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1423205656265465900) (lf 918828887084204072) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1007709) (lf 140751649374268) (lf 1007709) (lf 1007709)) (node (lf 111830139851395719213236274) (lf 6789194543922755797030) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 59927477755949) (lf 89620801191966) (lf 59927477755949) (lf 59927477755949)) (node (lf 565315) (lf 8855301941074556616748) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1044909887320457224) (lf 1990819) (lf 1990819)) (node (lf 136905641238713) (lf 8560226092389193351210) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 7674674293757002055728) (lf 1204357)) (node (lf 61026184060967) (lf 1116982328389730334) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9445777875628221857800) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679493) (lf 141304224686273) (lf 1071961172301299772) (lf 1679493)) (node (lf 132504104607917) (lf 1080971125838446656) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027432133) (lf 8265042170506912530496) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478765) (lf 1062940778772611092) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14497022088) (lf 3506487) (lf 14497022088) (lf 14497022088)) (node (lf 1405158271937331240) (lf 8264961087021922041886) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1744981) (lf 936823494854443016) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 8781442902787499622436) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 31339370061863) (lf 3260777) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 927847081589604392) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941)) (node (lf 16443662549) (lf 1071947978161750054) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 141304224719085) (lf 8781505959779352690736) (lf 4630585349)) (node (lf 97318524510351) (lf 864785697394393132) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 6494001589552452780046) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3514795) (lf 1099005860212703292) (lf 783713206178758790)) (node (lf 12550824083) (lf 1135020368882270286) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 8855392024062220468288) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 104457765879828) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 105014032031887) (lf 3522881) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399027) (lf 8855301933377975222302) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 140751649374228) (lf 1777863) (lf 1777863)) (node (lf 132507192107241) (lf 1098968476816998436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 89464347826477860678582280) (lf 3375473) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356260921) (lf 1008922871206674472) (lf 35738356260921) (lf 35738356260921)) (node (lf 8657838161) (lf 8707610875103090622472) (lf 8657838161) (lf 8657838161)) (node (lf 16712130791) (lf 8560081977201117233194) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 16846282943) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 131403384938639) (lf 1008901980485435427) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 9150503894947532996662) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205353373736) (lf 8781442890692871716878) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1225023082331226120) (lf 3473695) (lf 9445669822222513602628) (lf 1225023082331226120)) (node (lf 31339772796967) (lf 783713199668396062) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965263) (lf 8265096218100487585864) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007367613317292) (lf 1153051255569743892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1368227) (lf 3490125) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078634) (lf 8855392005370522796062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901705) (lf 1062965522348212272) (lf 8120901705) (lf 8120901705)) (node (lf 141303419314385) (lf 9003056033251550101540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8633859947400709554314) (lf 3473785) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8657575985) (lf 8855220876281263800364) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 8707655911099364409352) (lf 1925349) (lf 1925349)) (node (lf 113643749955258445950812216) (lf 1044928579018129450) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 109960357789828) (lf 70926620958785) (lf 1062950674377441336) (lf 109960357789828)) (node (lf 4362477615) (lf 1008908582051905594) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 9298023806540972556346) (lf 15772262603) (lf 15772262603)) (node (lf 8255283307) (lf 8560145012202737745934) (lf 8255283307) (lf 8255283307))) (node (node (lf 1237139) (lf 3195179) (lf 9445795942803289505896) (lf 1237139)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353743) (lf 8265096221399022469198) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 7010528450110397169700) (lf 16175194287) (lf 16175194287))) (node (node (lf 88859811120685952419553314) (lf 3318163) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244511) (lf 1116987273641295912) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1153037516237963332) (lf 1810643) (lf 1810643)) (node (lf 16846315699) (lf 7674638259462424887334) (lf 16846315699) (lf 16846315699))) (node (node (lf 130304007577771) (lf 819744752982736926) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663171) (lf 8265069181109560524844) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1152996279987961864) (lf 7315726437) (lf 7315726437)) (node (lf 9445854497302812360920) (lf 9445669807928862441514) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1204359) (lf 70926889558125) (lf 9445561724836340236336) (lf 1204359)) (node (lf 25841409253391) (lf 95668450738216) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 9298023799943902789678) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 792711602964168718) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301723143) (lf 141303956119745) (lf 1044942872669356092) (lf 5301723143)) (node (lf 1080969475564880044) (lf 1135014321366990912) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906480325) (lf 7600977398250670227520) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 882798990016725012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 3309881) (lf 1269907) (lf 1269907)) (node (lf 1405189058732695592) (lf 7084387480700872769566) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 102762974726248130400632852) (lf 1153037512211431432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 7674647265562168016932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57728185999399) (lf 3195245) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309487) (lf 1116998268757737512) (lf 105015911309487) (lf 105015911309487)) (node (lf 16980386013) (lf 7674584199774221926408) (lf 16980386013) (lf 16980386013)) (node (lf 16712114405) (lf 8707718977986822127654) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1122437) (lf 1153060609606975724) (lf 8560172052492199690288) (lf 1122437)) (node (lf 131403519221927) (lf 1080958479508570156) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 7084387493895012302902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 6494019603950962294798) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837191354310790) (lf 3375377) (lf 1153051255569743932) (lf 927837191354310790)) (node (lf 8929061901273685835922) (lf 1080987066810892384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416623758) (lf 9150593972437638709312) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104396091597) (lf 129749620326420) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 104464276209806) (lf 3227973) (lf 104464276209806) (lf 104464276209806)) (node (lf 33539064422427) (lf 8265042151815214858270) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023635) (lf 90166329311268) (lf 2023635) (lf 2023635)) (node (lf 141303419363561) (lf 8707718976887310499876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 90068884478223274941366282) (lf 3506545) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356228145) (lf 1117015860944044072) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709823844560) (lf 765686707470549000) (lf 123709823844560) (lf 123709823844560)) (node (lf 2023655) (lf 9445525692740786323498) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10134610055) (lf 140754267521214) (lf 9445831940813982957616) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 1080971124630487086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 8855446061760190873654) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 7010591488410552565774) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422724115) (lf 3227941) (lf 9445804930211334963268) (lf 3422724115)) (node (lf 34638307680295) (lf 900806791724859422) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192781) (lf 9150666034429723279432) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 6567788577942053109796) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24741763391493) (lf 3457359) (lf 24741763391493) (lf 24741763391493)) (node (lf 9224227823600260169882) (lf 9298167906335885885470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777877) (lf 116010825252920) (lf 1777877) (lf 1777877)) (node (lf 9445818464107210014928) (lf 9445795905419894161444) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 26941055131685) (lf 3375485) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197744817) (lf 8264961094718503436332) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 8560090965708674318344) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 1153014971685634090) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1171595) (lf 17249050849) (lf 9445615772429915291704) (lf 1171595)) (node (lf 3288703017) (lf 1135009371618508858) (lf 3288703017) (lf 3288703017)) (node (lf 8634004080183119200394) (lf 8265069188806141919290) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 8781587005880947834894) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671546515) (lf 3457327) (lf 9445831973799331790956) (lf 10671546515)) (node (lf 105015642742935) (lf 6715398556030482104350) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 9150666037728258162766) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911055) (lf 8707628904894762926116) (lf 16040911055) (lf 16040911055))) (node (node (lf 100617059360903) (lf 3473761) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148527) (lf 918829986595848232) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 1153049062116687976) (lf 1728715) (lf 1728715)) (node (lf 66528306159701) (lf 801731997163995174) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11879686309) (lf 864780749256523806) (lf 11879686309) (lf 11879686309)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117)) (node (lf 9445854497302006923448) (lf 8781713122063677227050) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 7010564485504485965872) (lf 90119)) (node (lf 1433647) (lf 927848736225869854) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 6863008546213539004462) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 17248952545) (lf 9445795916415010439224) (lf 11476787339)) (node (lf 62126769446953) (lf 927847087293972544) (lf 62126769446953) (lf 62126769446953)) (node (lf 12249052440094493458500) (lf 9298167921729048674362) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846282987) (lf 90163980304404) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416376969) (lf 3195187) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 8855220868584682405918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898670280) (lf 9298239993616737894484) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 6789194542823244169252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1035923583015338118) (lf 3195235) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11732417495893935570990) (lf 1135002771930857512) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 2056347) (lf 7674485120582419595272) (lf 2056347) (lf 2056347)) (node (lf 13724936101522781798484) (lf 9002839861568947552294) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 114852675792889672658419772) (lf 1062946276330930224) (lf 1597579)) (node (lf 34637770711055) (lf 113262784528424) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486430125394151096454) (lf 8265069182209072152622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 6272631653468280750094) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3252619) (lf 1044949469739221052) (lf 96217938911371)) (node (lf 11289668611578869858322) (lf 927853686511222860) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929465414) (lf 9298077853035035983936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 96761050169364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550660251) (lf 3277117) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 9150422816960100646942) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098997070630109380) (lf 950373880114577422) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926084153425) (lf 9445561718239270469668) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 31338833158153) (lf 3162479) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325087) (lf 1080973869248479272) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 6272640657369000624136) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040563618513108) (lf 8781695105466144456742) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221798021) (lf 17249034479) (lf 8707800048277673082928) (lf 13221798021)) (node (lf 96218744414351) (lf 1135014320024813612) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 7822284278442500816950) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 9002776797980024717326) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 401423) (lf 3227925) (lf 8560172060188781084734) (lf 401423)) (node (lf 12349489316) (lf 1135030264486920288) (lf 12349489316) (lf 12349489316)) (node (lf 62127843434573) (lf 7600977402648716738632) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1062957271447273492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6510092319) (lf 3375433) (lf 6510092319) (lf 6510092319)) (node (lf 105015911276699) (lf 8855355976573503766558) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004269683425430) (lf 116009617293350) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 132507191877809) (lf 9445615761434799013924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 129204361732267) (lf 3277173) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738222010417) (lf 6715398563727063498796) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 6567833598545164107784) (lf 876645) (lf 876645)) (node (lf 70926621122665) (lf 8560118005998136262698) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7305658333200028598407) (lf 70926889590881) (lf 1153019369732145202) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 927848737836482614) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262138234951729288) (lf 7379562422871689527354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465828) (lf 936826793187835918) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1243039678052057092) (lf 3211559) (lf 8781713142954398154832) (lf 1243039678052057092)) (node (lf 93696104730989123407855654) (lf 1080950779504033822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965257) (lf 9150512914241415659596) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347))) (node (node (lf 10773348923200854310916) (lf 3490133) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1423172670715281452) (lf 837764092583575592) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777865) (lf 130856044576828) (lf 1777865) (lf 1777865)) (node (lf 9445818463007429755056) (lf 7674611237864660615206) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 59927477723179) (lf 3506557) (lf 59927477723179) (lf 59927477723179)) (node (lf 140750441922736) (lf 7600923344060025405484) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 855758700152324104) (lf 1925315) (lf 1925315)) (node (lf 141303956283625) (lf 8707746001783609655338) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 9002812845468741419056) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 1008913529518686238) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412634141899923931268) (lf 7084387489496965791790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 9445669789237164769288) (lf 15638241445) (lf 15638241445))) (node (node (lf 1417355) (lf 141304224751841) (lf 936853181466918972) (lf 1417355)) (node (lf 106114751783085) (lf 1008911880586788928) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432139) (lf 7527172407557188288576) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 1153011673150554132) (lf 15772246187) (lf 15772246187))) (node (node (lf 14497022102) (lf 3408183) (lf 14497022102) (lf 14497022102)) (node (lf 66524816023607) (lf 7084369466302363254814) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 70926084202601) (lf 7674638258362913259556) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31338833174565) (lf 3178857) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575611) (lf 1008908577555300392) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (node (lf 16712114419) (lf 936839987327369254) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1089541) (lf 141304224768245) (lf 7231979457584931782704) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 131954482479144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 7674584203072756809742) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3326211) (lf 1153035862406725692) (lf 113810124955783)) (node (lf 12550856883) (lf 1008919579315667022) (lf 12550856883) (lf 12550856883)) (node (lf 114912858300559) (lf 9150512907644345892928) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 1062946276330831892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 2039993) (lf 7600923336363444011038) (lf 2039993) (lf 2039993)) (node (lf 974871) (lf 116010288283668) (lf 974871) (lf 974871)) (node (lf 111225898279995991998988336) (lf 1044925280483246116) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 57728186064937) (lf 3285391) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819226783) (lf 1080976068271767592) (lf 12819226783) (lf 12819226783)) (node (lf 778319) (lf 7010510420318724866056) (lf 778319) (lf 778319)) (node (lf 8121147447) (lf 7010555475006696325162) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2617368583) (lf 17248936127) (lf 8781695110963702595632) (lf 2617368583)) (node (lf 131403384971407) (lf 900827139535339566) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 8265042165009354391606) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 7674638246268285353998) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663561) (lf 3359007) (lf 9445669818923978719294) (lf 663561)) (node (lf 16376070308) (lf 1135043456478969976) (lf 16376070308) (lf 16376070308)) (node (lf 5436465225) (lf 9298077857433082495048) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 1071971067906097172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 352291) (lf 3375437) (lf 352291) (lf 352291)) (node (lf 102816351084699) (lf 9150512888952648220702) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 950373882396278832) (lf 8120901717) (lf 8120901717)) (node (lf 141303419347153) (lf 9445669804630327558180) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 129205167055019) (lf 3408249) (lf 129205167055019) (lf 129205167055019)) (node (lf 8657575997) (lf 7600842279266732589100) (lf 8657575997) (lf 8657575997)) (node (lf 942187) (lf 7231916385199915925512) (lf 942187) (lf 942187)) (node (lf 70926621024313) (lf 855777391849996330) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9740205152082650513412) (lf 70926889394241) (lf 9445669812326908952626) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 878307492936286266) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 8265006138411358617658) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621449416) (lf 1098956382189092878) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 151738241949700) (lf 3326247) (lf 9445831958406169002064) (lf 151738241949700)) (node (lf 101717107957927) (lf 6862963501421172195358) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 9298167931624653324364) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 6494019616045590200356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1368103) (lf 3490135) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 954857684640038952) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 140746079068220) (lf 680011) (lf 680011)) (node (lf 16577896691) (lf 792724797909237798) (lf 16577896691) (lf 16577896691))) (node (node (lf 59927477723173) (lf 107212987236382) (lf 59927477723173) (lf 59927477723173)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1062924286098374664) (lf 1597603) (lf 1597603)) (node (lf 141303956185305) (lf 8707800044979138199594) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1335429) (lf 16846250171) (lf 8560118009296671146032) (lf 1335429)) (node (lf 61027123601455) (lf 1116999920575774750) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302198343) (lf 8265006131814288850990) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 9445831918823750402056) (lf 16443547845) (lf 16443547845))) (node (node (lf 1679533) (lf 141304224555201) (lf 1098982770468175932) (lf 1679533)) (node (lf 105564995961004) (lf 1116998271643877440) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832771277) (lf 8855337980866691924032) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930661) (lf 1071947978161569812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269787) (lf 3211577) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 8855256897381701435422) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 64327672045589) (lf 950373879711924232) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926084202545) (lf 9002803831672416895012) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 26940786663433) (lf 3309929) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691307167) (lf 954868679756480552) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369933) (lf 738665109706276872) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028069) (lf 1098969576328626214) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483200005) (lf 141304224719069) (lf 9002866888664269963312) (lf 2483200005)) (node (lf 131403519221931) (lf 878307491996762156) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 9150666020136072118318) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 6567788565847425204238) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394254614662) (lf 3383707) (lf 1153049056546455612) (lf 927828394254614662)) (node (lf 16308986035) (lf 1008922877850550356) (lf 16308986035) (lf 16308986035)) (node (lf 1071971074416656582) (lf 9150539929242110165056) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104396091621) (lf 107756703416340) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 105014031999119) (lf 3547567) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399019) (lf 9150449838557864919070) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 950356289404665892) (lf 2023641) (lf 2023641)) (node (lf 141303419363565) (lf 1153011673150750756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 32438747504683) (lf 3441009) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356260913) (lf 1080980466318344232) (lf 35738356260913) (lf 35738356260913)) (node (lf 106390194929471084095537232) (lf 8781397851398063046664) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16712130743) (lf 8707655929791062081578) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134560903) (lf 16577847487) (lf 9003074054247129382960) (lf 10134560903)) (node (lf 131404458745999) (lf 1008901984982138926) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 9298077847537477845046) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 9002803819577788989454) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3490079) (lf 8707908145663846449220) (lf 1204243)) (node (lf 34638441930791) (lf 819741997224230942) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 8855446071655795523656) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1153052355081388052) (lf 1957999) (lf 1957999))) (node (node (lf 1400995) (lf 3359055) (lf 1400995) (lf 1400995)) (node (lf 1126004372998078618) (lf 9150539910550412492830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 1071972721602969648) (lf 15101272277) (lf 15101272277)) (node (lf 141303419314353) (lf 9445777891021384646692) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8633913990596238000266) (lf 3506553) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96718788228421268288241712) (lf 9150368781461153497132) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 9445525674049088651272) (lf 1990885) (lf 1990885)) (node (lf 113643491687329514818043960) (lf 1062942977796046890) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1138699) (lf 70926084087873) (lf 1071957873766400056) (lf 1138699)) (node (lf 62126769446959) (lf 1008913531397734458) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980235) (lf 8265042167208377647162) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 9002866869972572291086) (lf 7315742795) (lf 7315742795))) (node (node (lf 1302679) (lf 3244331) (lf 9445804950002544263272) (lf 1302679)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 8855446074954330406990) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191861423) (lf 7231889378995314442276) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88859811084653856798556166) (lf 3375457) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 1135001672419213352) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 1044951125986181200) (lf 1810635) (lf 1810635)) (node (lf 9224480056519836713138) (lf 8560081975002093977638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611234469) (lf 878301993499017246) (lf 11611234469) (lf 11611234469)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 7231979435594699227144) (lf 7852597349) (lf 7852597349)) (node (lf 9445854497302812360888) (lf 8707908131370195288106) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1335431) (lf 70926889558077) (lf 855780690384879664) (lf 1335431)) (node (lf 61026049810471) (lf 105564055535656) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 8265042160611307880494) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 78069352267790) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 9482761497348356702400) (lf 1062957271447273532) (lf 3154370575)) (node (lf 131954281685166) (lf 954873085252239432) (lf 131954281685166) (lf 131954281685166)) (node (lf 15906611405) (lf 7822338327135587500096) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 936842186350477332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269899) (lf 3391803) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 7527109338470707314718) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 116008006352910) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 828752495416639524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 57727112241161) (lf 3244397) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 1135012667535654952) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 8560027915313891016712) (lf 1843421) (lf 1843421)) (node (lf 16712114389) (lf 8560226090190170095654) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074084997) (lf 1153060609606975708) (lf 8707746005082144538672) (lf 11074084997)) (node (lf 105015240155279) (lf 1080971124496269356) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485861384) (lf 8264979114614571089974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 765690006005432334) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574514024582) (lf 3457297) (lf 1099009158747635772) (lf 7600842271574514024582)) (node (lf 12416606373) (lf 1080987068958376032) (lf 12416606373) (lf 12416606373)) (node (lf 1071970524325265550) (lf 9298167925027583557696) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104396091565) (lf 130849266171924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 104464276177038) (lf 3260741) (lf 104464276177038) (lf 104464276177038)) (node (lf 67624059232299) (lf 8855337962174994251806) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 1062965521542905892) (lf 1728663) (lf 1728663)) (node (lf 132507192074449) (lf 7674728330355460833316) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 90068884532266470469812234) (lf 3391859) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362592313) (lf 1135030259721961512) (lf 4362592313) (lf 4362592313)) (node (lf 140752589652184) (lf 7231889363602151653384) (lf 140752589652184) (lf 140752589652184)) (node (lf 2023607) (lf 8560090984400371990570) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11208351879) (lf 140753999085758) (lf 936846584397135922) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 1116999921649516590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906121) (lf 9150593966940080570422) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 8707691943194918322190) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013723795) (lf 3260709) (lf 9445831951809099235396) (lf 12013723795)) (node (lf 30239992635415) (lf 918821190502776862) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 9298239987019668127816) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 6789149506826970382372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10773096719422698307588) (lf 3490127) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738222026797) (lf 9150666011339979096094) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 116011630624828) (lf 15101272265) (lf 15101272265)) (node (lf 9445818464107210014896) (lf 9003083054849314373668) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33538393350187) (lf 3391869) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 828737102253850632) (lf 1990887) (lf 1990887)) (node (lf 136905775554745) (lf 8707718980185845383210) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1269899) (lf 17249050817) (lf 9445669815625443835960) (lf 1269899)) (node (lf 4362477613) (lf 900827140743299136) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 9298086856935755857978) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9445669792535699652622) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 3178801) (lf 9445831974898843418734) (lf 12282159251)) (node (lf 135802505322663) (lf 6862972508620426952734) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906966728) (lf 9298276019115222040654) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911023) (lf 8781415881189735350308) (lf 16040911023) (lf 16040911023))) (node (node (lf 127005875364007) (lf 3490145) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148511) (lf 927837185984806952) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 1099008065611399276) (lf 2056403) (lf 2056403)) (node (lf 68727329415253) (lf 8560090982201348735014) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 130304007577765) (lf 878307491057238046) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 9445854496202495295672) (lf 9003074050948594499626) (lf 9445854496202495295672) (lf 9445854496202495295672)))))))
set_option maxRecDepth 524288 in
private def p42104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276447f4651837619e41018e08876b239c18cc9db11e90aae0fe82ab063237e411c8153076a464a18cc2ab0ca22ee418c43b59b16186470681fd055645ec3078465119645f46f08e070f9617cc2e9916f1b8219446fe803907da054c0c281870092017c6c3807912b6270c6fc82f91bb603743b5800f0f0a0ed4450495b85a2362c30c8e0d03fa0aac8bd860f08ca232c8be8de11c0e1f2c2f98651063237e417c895aa2df054c1188e0102da174c2ea91888ca307f40a9814f02a237046ed82311c0205b42e985d5030a0abc3284e018022004c0c385dd03a92ee60fe81530666270c6e082310ca207442ea801302d9270e19b8dea8ca308c40e9431983fa45ec6fe83171c1a45f46f08153008605b430786151c0e38243e58651063237aa4adcddb0ed622dc3c28905076b27644e043199b1614643018de1076a208c3c489c3114a245c18c46518c2a38242e983171c1a0aac0fe917d1bc2054c1688189030a017c10382311b0e37046f5807903ce0ed4411865106d122de06e82a69167086c6e082070452089c8b7488f8c320b6a328c1b9231e248a242c1fd085b054c0b642ab8556383418bc61903fa0b6e0a9919285b30b0c6ed42ab9b6207f40a983170556465470342ab83fa45f46f082d71bf237ac0a68627033a0aac40c8823103e3824707861507ba1d4436686710cfe1a147058dc1043e0b646c38079119e239c45288f503820d8c0de42d9847e0a72155c1fd22fa37840ce86270f9617dc6c582ab0ca210a446587891382228c47281fd22fa37843e585f71b16067431382ab0ca210a44658789138e22a449f864d05b60b648ce8433085a37f2219c3f1008e186c207442d9b1610a446581fd22fa37840ce87cb0bee1de468c8d151a2e0fb41fb8039086610b4200853112d225b445b88b312ee256c8c88bb91c023824242869d0e3616dc5fc8e0f111e2fda700c9a70e0a189c68c86150d9e19c433f86851c16370470088cf0dca11bc2544bb983fa45f46f0819d177146766c5847f233a37f41f68039080146760fe917d1bc20b5c6fc919d093a38228cec71b0e0e466e707891d909e382a465c5150a3237f41f880470c361042155c1fd22fa37843e585f705ae37e41558ddb1b16054c4c888a5133a270c3c487830a2a14642e78dfd07e2011c30d841308fe37ac24e8e090d4e1a840f387071b82382c04083450466448a18bcdb11b1607f48be8de122f637f41f68603007214648cc8e070f96189c0ce919b0f12206418b88e5114624e44c784010c9a11fc38286990da2382218bcde1033a189c0a68d8b02ea11ac1038009062e1c143268991114a231407543179b16378414c83b3062e247407588ad915a232a8cdc19d0c4e05344e089c3114622944728917132205d418b864d040e0ecc3828298a33307f48cbc153232b183c8c9c04302d946462d28528a31f276447942ab829a362c0fe917d1bc203743b582d5055624144518939138245ec6fe83ed0c0600e428c878507fe1f0c3e587c90852381c70787570cd9463647389db120d462e2ae8112a313061c00d81d4a30f14e418351858ab2460e2d28524a303272c49e517d82a645ec6fe917d002600bc6c582bf058a376c7068deb02a203743b5851901da230c4518905055a0ccc19d83351b8237e48bfc23303a145f68bd8dfd02a605b415f82c50baa17cc30a8d8b1bb638346f58e0901ba14640a8876b10461e1c4e088a3120a0ab4199833b066a37046fc823303a545ee0a980470c3605b28bcc99f22ef272c46e51758c0200dc0b351738d1e02340eb5171914e26242e8516f9b0e382c043916d8d1607528b5c6a522d323cc4ec899a8dab16642ab85bc8da31b442ea86d4919f053c027821d02ed02f64f588ce817702ec00d80bc99fb2d7c0508cfca2cf459c8b48ccb0992334a8b4c4e109aa331a8b3c4e709b6133c67251618f8e45828b2c04d0c4e05da701c3ed007610041fe8e03085e14646c54e039c1a10bc701516397862f043c08bb6a2c31c6c40e8d10a2bf02342c4515d8ee2182c3d3515b810e1a140ec515993a2274c4995153a2a62b745a08645167d455e4ea894d937625328aacdb11ba208246e04e01a2aa087c705842f1c0145566e0842f1b7d454e8a98ae90c862b9a8a9c6470c922d7a337c7550cdb19bc2e9866ca2a31d6c14f514f833206346cf48998ac222642df514d823604e28a5c14d0296053c76c514988a6110c2a351478d161c0a6a6cd4d0a8d45161a282bd0bca07628a1c68d03a945061ad913f902e20542f8511ba236050489ec125005911ae313817888cb11ac29a8464a2771a243438588a273047408f802ca26f159c089496392f219564f089628ca719542e28652a26b27844bc513388de121a898c47b097d257e2a388530b1122d645a895ea25f106c23984eb097144b60e18358a257106c25e512990262172893c80d1085449623984a0a2471a2c0ec512186520d562b48112822b07440ea81210d1a1a3c2c4410b822a14e4085435386aa161c1a9511f8cf21a8a88ec6210cf61b7a88dc0fd0246050288cc2550315445e3058664a22b1ac436185f0a2271acc36285f0a223049c09d510f8e221c2c858510ba2160524886c14316b5442e59b81451979442608d813aa20f382c704870d1ba1441603f80830b11440e0a78223066e06ea880c14b02c5) (q (ReplayFast.packedGroup 6 0x56410891550bbe06128aac15905de0af400e8182924f05642ee85e50316007415e42119ba201448aa82ef0422056468b91c9238e0074032806300be0af46c385d70bca1dcc6f591c50a8e145c46c89d911e6249c6e08245234a37e43f991bd22f947266e8805122aa0bbc108815902da36740a585dd0c6e18d48e28e0b1c0e469438985fb1b8205846f5917d11b237e44ec825111e6361c493c079124d471e02882ef02b206228dfcdeb02da36740ee82ef02b2145c46c89d911e6249c03c8d87223209447058df9220719ec88151a59c0e374402882ef042205b46ce8249048a382c6fc87131bd607a48bec517076e236c8d0828ca2ab0bbc10881590036008c03b82bd0bbe37ac0c5851711b22764479892701023702493c16d1b3a07a40a581bd238219ec19b89271c1508460ac82070422346600d80230316177c15e4211840e0564108818b003a017c15e8d870bca08348df4211840e177431b81d91c16083c6e040519ba205646d88051040e084c8aa82150422361c7058df9010e1a2c1a281d880a3374402889d911b237ac28bc16d1b3a07a428b82c11c1934560b68d9d121f00dc6c54517829618140b040519b62374418582a302b205b46ce814b11ca23cc1608d8b1bd6383401b81e902be23744e5899f239246946e091c7067e0cdc19e8df922fa014440f8e0f109e382c314867b235901460b68d9d029600dc0af88df135e271c3028d191a2a47340de85cb0b9e19f40ba81770f061e1c02887af0a2e0ba42b9890f13c225ca8e6c16d1b3a18140a5800702ee173431387871c0e14643048dfd008a17f28bec16d1b3a18146e881e91c12208c88f91cd0e4645f28d2c16d1b3a052c6e88deb03d200dc0af88dd1396267c30291cf0d161a148d291cca39f37ac0b68d9d029637440f4803702be23744e58925133e181404081d703b207ec7048823239a09346fc83b706d947367048e0b220e472e33986a2a39305b46ce814b1ba207a46c5803702be23744e589251b620ccc8e383671b81471e47988e5037606e42e5800702ed0d9e19983451bf20edc1b34369866605b46ce814b231237041a28df91bd60edc4118368a38b05b46ce81db03ba075c6e051c391ba272c4928366a383052c0ee81b8a37f07646e051bd8e0a199a8ddc5590a8d46e63f68de0a36f452433451b58e6a19a28d9c14b0bf6059a3ffc06503111fde3fb85370ffd264e4e58992a36319fc366412b825604a401651af894602da8d6c14f11ca23cc0bb80070379466e8cd8df8914b23d445289a90db946ae4f589cca35323dc8ca88cea34f19ec70551a590463822450c8a1001d085e10b828ca32704a41ab49c98c2a1b324e2c5ab1085270609b80b493430534103817502ee0b740278df90496361a48ec207029a0b5c0ba81730c52013c705824f1b0d229e34685889147272c4cf4651818e361a2fec5150a3237f41e3c3f1093a104a155c3ed0c061464200416d82a605b40ed919302da0aac6e886151c1207b46f5416d808605b216cc9d9120905b61e38de11bd60b6470682ab1ba2054c6c586511c12208c2fe8e0f107a1c8c15f8ddb02a21dac06e88a711462414156833b1b8205b430781690ece300a2fec2d91c1a0f1c6f085fd0ed624722fec3c71bc217f448ec2bf1bb517f632882d91c1a37ac70488230bfa362c1558dd102a20a8c06e88a71146241415683351bf22704307861b1c0e37f438f83ed134224724e0cdeb1b1603740a882a3114e228c48282ad067637040a9816d83ee05b24d2c78701da22b44e448a785b238346f586511c12208c2fe8d8b133627043c385150a3237f41f8861b082611fc45346519b160f1c6f08deb05b238340a9861502da07e415f8dc1134a376c0a7833b0ed6037415686511212272c47b49a18ce6188435185d1133627644c2492784a637e241ec83d0af22112463c6350312199c03180650fde1f842a348a987e2104a453c3f105b238346f58e09104617f41558dd102a6345c35386a90ce21c1438f91071c0e18bc2f886670f62223e40787768f1318bc33343c79b160aac6e88deb078e010c447820305b23834704882302d217f40fb8dc10cf21e2428a85191bfa0fc4209847f0d4e2684454892706d91e261558dd11bd60f1c021888f04060b647068e09104605a42fe81f71b8219e40a789a5138a06bc0ca8e071b621e24351899b133e228c45388f3118e06f4001800b01d51e2631a82d91c1a37ac70488230bfa19e40a782ab02a61c1488386670f861e244e088a311e619440de833700f237e46c382532345271616c8e0d1bd6382441185fd0cf20aac6e891a50e0a1c7c8838e070c5e199c3e18789138a229c492836ca34b1a8c14691a11339223e1558dd11bd60f1c16c8e0d02a605b430786151c0e382438f81af10462dcc5b48b77112a1d9a16cc2d903ee223a8d1c05f030d46864ed89009247060c0c2801b0bba076216cc61902a6464c4d28dc1029e0aac6e88deb05b2194447982c51146378449183c706cd0b666e0833b05b126966e082ab1ba2455410689a500be361a4d2cdc1055637440a9820722aa083c0c386371c1522c645889a4a33f2764472519d8c5e1f9c3335195914e23a28c8d1890cf223ec4c6c5d1116226328c4c679037545f64278e0e97731b2c4e1c6810d061622328c1db0ca1256e14688cb91ca) (ReplayFast.packedGroup 6 0x23a44e5892d03b60dac15049c780a2376c0b68d9d116637e419a82070296059c46c89d911ca23cc0dd91df1b8236c411a82dd138e361a4d0c17b000e0702459c16d1b3a26846e088b3235926864d0816d1b3a08cc1228dd1031a36c28d6c9a102da36740a591ad139623dc8f18dd1031a36c4129825123a547360b68d9d029647aa8d6d1ad11ba47328f5d1751b1547360b68d9d029634540b351ad921201446ed816d1b3a052c2e48d8b01ba0ab419d8dea934305b46ce814b134236c411c824504a609446e88dc11c16361c0ee91d111ee272c46e91ca934337ac4d08dc102da36740f189a11b8205b46ce91cb239a23646c389d904ae46b470549a180a2376c0b68d9d046609346e88e0b0c52268447289d911b2479c8e551e9842a46fa8f3c1e91bd5245e342808103f6075a18ac8db13b6245c18a51a1a342236a8ecc63523b147960458588a2ff02048bf51e38482469c8f14d1982b234628f1c16d1b3a052c103823f037a01e46c3405180a2042a8f0c611107d0dae1d9836aa3bf081c11881b91b8147762b28546a3b71ecc2a351d980be062a8ebc74d0c1218d433351d58ad21ecc3fd51ad8cf646b28e9ce0b1b0e474633d822500f206f28e7c23b0c6a468a8e5c16d1b3a052c8e551cd809e08740a591cd02ee17142e58161037e47128e6c14b11ca239c4ec89db11b223d40b085c72389472e68a815ea39302d402e8546a38f1e6c403883ea38b01e410e81bca35b087c31491aca37f18a436e51bd919226bc46f51b38b32149248ec2fb0a8d08460b68d9d046208cc6d88df9031e2472028c211055e01428bec59f0b81440e043917c9c0716ac41f41b982da36740f1814b220606e470580790486361a1c2c5cb02f50dae098838480a305b46ce80511c120dac4a0c1ef1bd50dae0288e0902da36741608e0d0c0a0844199814b1bd6208c68a836a837f463c46c40518422014409081be80a30844028816d1b3a052c3408351101a0d246f58dc11bf20b040f18d8b1c1a00dc302816711b223844ec897511e625048818e0b0e7608040b68d9d1c1a181436686d10c26182423f8dfd1c06381a0dfcd17220e06fa8d2c975128145f611a81d4837f01441008159037e1a148be808103a945f61088685068a01440b68d9d0296081c1188237046a36c47058d870c52013c8be86cf0be6184c3048dfd1c0e00ec0c9816502ee466e8cf88d8a2fb1d4489441bf82da36746e081bf1167078c6f541bf837e00bc0088dc104220ccc028815906b20f64459917d11b22764479829902da36740a582070482469c0dd517d82da36740a5917d1c0e182436785dd0cce1fb4706860502cd24961ec8239053122ce0b68d9d02961d3439d8e071c1645f433d88d913b223cc0dd8207043e22ca0dfc09900ee3704108833300a205b46ce814b1bd6078c49286d10e9a1cec7038e0b0cf606fc47b89cb11ba243c8bec16d236636728aac14b02cd249604c8d170b5644121b5c16711ba272c492836aa20f124c24f85889167060c6d845fda31e06f2209c4910b110846028815902da36746f5821103c607bc6e08e0901021a1428b421182da36741608e0d0c0a362c01b8deb00a205640a5816711b2276447288f30422104c15e82d105da0bbc6fc8db10bfa37040f980810a2e0744459868b046a382c6c38629138f013c0bd45fd84360cdc0dd81b90b96001c0bd441382da36740a58605006e059c46f89af1192056406b80e101da00ac00a80231a2e145428c8dfd082617f46e0441383e6145c8b985d50d1a104c463c49b0b1117f628c8dfd02da36740a58605006e059c46e89cb124a267c2fe860d0c26381c7048823223e0dac1b4871b066e466a2fec5191bfa1454015801502da367430284130bfa11fc70488230d4f19e4353478787b208fc14f478584021b3228bc1f303ad0da638391ca842301446c58deb058238341b4816d1b3a052c302803702ce23744e5899f11be26bc4e3821105721dd43b485eb0bae23240ac8d170a2e1e1c28a85191bfa011420884130ace126c23491050f07107c016451782da367401b878101dd0da63b485e50bae05b46ce814b0c0a00dc0b388df135e271c3c187851032207c41185191c1e38246fe8751093a1b2a108c7690bbe175c0b68d9d0c0a084433387c30fe21e0c40f8e0e842305b46ce86050e0a1d043a68e0b1c12208c8e5405182b205b46ce814b1a2e3744028818d034a36c470382ef0c6a062400d801d00ca018c10882bd0582175c2f287731b1638348e28547006e18140b387f311c219ac4ba8429229225046fe836787da14641ff42119ba205b46ce8051031a36c41778159034a381c31a818900be361c0108185040e052c19982b70582362c6f58e0d006e181410881e91b82059c0e788d911ba17c44ec89cb0c1223cc49283691c1108460a581dd00f206e447b89cb11ba059a028cdd100a208441999155040e231c6e08367237e05b46ce86370c6a382c70385fb0a2d231e6e880510422455410382ef02b205b46ce8d17049209147058df91bd607a48be8705220e1c4c38b8e071c1e1824463515585de05641b381828a2f05b46ce814b03ba083c33d915503750d9e199816d1b3a017c6c38deb0a2e236446e89d9139623cc49283671b82083403c91c086cf05b46ce81e906cd455647b89cb11ba0582108c05105de))) (q (ReplayFast.packedGroup 6 0x2dbe7038b6ea3cf441401651e38ad2477e3fc91d38a8a043a8e6c56111d1472e296843c871b0e3488851c38b4614928d9c50d236547061cf91109223274c48851b98d3243f28dac7b50f6217c28d3c5ab101a20fa8c6c6f3096d45b61cd9108a26b204440785f0911f14444474e0d844a40a2705c813074e2182703c50d0a49378630486cc8a431434290497f930225fa6edc5ab107536c61d78d8b8dea217a6c3c1011a2f107c2a345cd8cba173268ac62f0c1246d25b6c6fb0dfe17c24a0c78f0f3a17c23cbc8810f661e2c3cb88071281271e4e388eb16e12dae1578352938f05145698989135b05245b449a1900a0d844144989910a0e6c19683e4929316ac420494190b224ae37386ed0be1243e2b4810e87270e4c485c103027517262b485c89213167c09649078aca198c3fe489d8ac22272482c68503a923e62d386bd108123d60e785f091e70cbc08748eb8b3e158444185be91d3167c2df48e593c2277a44ec59f113a16fa46ec9e11291235e5b584f716d922ce40987b3110a0e3c42d47ff81ee043a328c62f10b1173e89a89de8b9b1ecc32b85f110221b9c42c45c981f6043a2d0c78b0f2e17c2235c98111ad0f064bf898113ad0ede07d87bf06090ed607b9110870f049409d41638076058a18ac5590b4a148a169c5a10806148a153c081049245b20ddc63b0c72151a0b3c81300a31efc42d400d8bee1f1c326400b82aa18ec3ff40098bd2177402c8186800b05b46ce80051ba2479c00680051ba2081c0288ddb02da36740a580091b62059c70381a5239623644ec88f3120a06ec156800b23820b4a0ddc0051ba205b46ce81671c0e06948e588d913b2269c47980091b620034103814b0b9e17340dd8dc10492382c38986dc82cf05b46ce814b062a0a9c2f9860d02ce00ec6fe42a79b1600146e8831523960a240048db1054e378431a800d040e01446ed816d1b3a052c01b80dd22ea059c70485c50b8e172430282ad1c1a242c3f689af0cce26b439a86dd1c150c564598df9000a37446f583b7001a470a169cdc1048e1942153c8b31bf200146e88deb076e01446ed816d1b3a0b4c0d08315239500260028dd102da36740c680511bb622cc6fc82dd001a081c0a591cb11b22764472890502e6002415343858c12199a1b5c5c50b8e1b72154c60b0ccd084630691490cd506e630486ce801b22cc6fc8051121e376a002c8b31bf201446ed890f00a2376c0dc8e0d0ed605b46ce8605116637e4103814b1a2e08446e0836b1b62055411e823b0782382c6c38079038223dc4e588dd1212262415482ad05a20b4c002800d1bc2059c2e881e50c3e188470481891c0e475c03280630fca1fcc2a3436b842237040288ddb037238343b5816d1b3a22cc6fc820702960b74154890b135e23ac47c836b1b0e090c705867b0c5226821b5c079009e0e140e0421180a2376c0dc8e0d0ed605b46ce88b31bf2081c0a58235046208dc6c38db11c160b740278629055246340bd41b982da3674235836b0be6181c30085fb1bfa3824703874d037207d4342849d0d9d06e6235836b116637e40288ddb02da36746e083410422361c11d8db103720b7447b89cb070d06e64598df900a2376c1a0820703710e1e2e4814b070d08464598df900a2376c6e08341076a05b46ce846b06d617ec70386011c12081c0a5809b00f2098c0e091d711ee23d43f687e71396276c6f08e0f11d224ac10843b588d60dac2e288b31bf2081c0288ddb02da36740a58237047a090c6e08db11b0e0d0416e804f00f205ec1da81c088d722cc6fc820700a2376c0b68d9d0296172c1e08db105ba11ac7058237048637046c38341009e05ec47389db11ea06e60dc8dea88d701446ed88b31bf2243c103816d1b3a052c1e08db10b9601446ed88b31bf20b7433d8dc1046a361c027817b11ce276c48385cf05510f06118823d234e37021b5c8b31bf2081c0288ddb02da36740a5836b07820b741698db11bc208c411e823b1b82382c6c383410c4201e470381c10fda23dc8eb89cb1c1223740f291cc8783187c4598df9040e01446ed816d1b3a052c1e08e0b046e08f41218dc11b62361c1a08627009e01e470381c10c161d0447b89cb11d205cc0c791b90ccd0f062e688b31bf2081c0288ddb02da36740a586291b6208c411d8dc11b0e0d0403c81c111ee272c1c3c90905510dae1b58e09070e0f047054387916637e410380511bb605b46ce814b046e08f41218dc11b62361c1c382dd009e23dc8ca817a87830dac70488b31bf2081c0288ddb02da367423589db11b623d448383871b820f04487c3351bd50f060b68d9d128201446ed88b31bf208c46d882dd02da36740a582a7000a059a1c3c14b068207948c44211916637e410380511bb60b4c10883c11b820d041c3446b86d6382410389a908d6383c38486dc88d7239c2358e070fce1d5c305836b1c1222cc6fc820700a2376c0b68d9d0296199c31a8db105ba05ec000804f1b0e08d46e081e5138e37aa235c16d1b3a37ac487846a86d734541b58e0708d637aa8d6c70f0db905960a58164925b23a44e589ab0db911ae4598df900a2376c0b68d9d0296271c0f18dc1046a08c46c38db1009e0b740c9846b233605921b5cd15116637e410380511bb605b46ce814b0e9a37ac19a89c703c6370411a82311b0e36c402782dd02f6) (q (ReplayFast.packedGroup 6 0x16642dd49db81fe00b24ecc957129d274e2b4928293a3220493d49cb829e46424dfc56924f926ee2c889de822b055c08a45cd910217324d9c621235926be0ac9144934f13cc92c41638c0e058a491c15712450da62fa8368933b07cc8bf451782ae145a4ccc14d238922de0cb914e82a3054445b498b833e45924c3c14f231126060ab8e00926f052c8ba4173829a05ca2dbc15522310ab60a882ac82ef05340bb417b829a05ea0bac14d02e906f60a781bc8383053c0e043fd87da0ff21ffc3ed07fd10061f6840082c3052c0b044a98b5e12a228ec50b0a39146e285851a8b5b16b42db41338b6204ca253c5af094d12ae2d784aa82bf052c0af4921926e24824a2c981128924664e5891892db276c4b6493b93b624ea462c9db1189236e4ed88da930b276c4ce49539376254a45fc9bb117d23c64dd88f08a63274c298497593a627423b6c9e10ed925ae4f0896a92a327844a8457393d615ca497c92f136525ce4978998928724bc4a148b992ea22e248dc9af123523264d788c88ba327642e848a193b222824b8c9d9134d1db64df876c8ba326142e8496f931617424b6c9870ba115ce4b8857292d725cc2b9453192da14c24a2c96f0a6122be4b585308833251420c400f915e003a2fec1e70cf2053c410911f0bfa266a0bcc14d02f147b62d691eca553046c953c0f7027549a62b49268a4a7201c92945c98652172218ac50d06290aae01c82aaa3b305548ec51d1829e4742881c1572205468e0aa91a2854f055c153515b82ae456a8a1c1572285448e0ab912288170fc4205441187e210423bbc5110eed038e28980e2831305540c4418b82aa062a0e8c15703a1061e0aa8186830b05540c2418382aa060a294c50d0a51148e28685228a4f1434293447d87ea11f2206c3f10819103e1f8840e884f0fcc21341d982ae07620e9c15703a5075e0ab81d683ab055c0ea4d9d82da367215ec1590579448607d9120a4f3157c93c523b873e48ea926c807249948be1ca922e911f1ee4447491782ae245a8e7c155239d45ce0ab9172a2df07c48b752a5805a4a8e07a810ca543167c2af85bea53f15842df529d8b3e157c27e85bca5371ecc3fe45258ab616942868524a53315e4096529781fa4532292c79f0a49471e2d591c6a52b198c3fa490b875a242a949c60b0f4e4a462ef86668ca31ef4328528f900e16ac946c84525122102945c79312554a263559182a50f18c433548458d6e1e8442252858836151a941c10f0216151403487fb0c7e10fa48fc91f11a124f622585468e630a2439848a3914624f24aac9e711bb26044aa443b882e44cc21d88dd12a14a063078668a4ff05c47cc527d8f660cbc93dc7f90ffa1e3c2e652798b3613dc2de527788ca118c30586330ccd277e2a9886713bd49d618887af0fa9277e4ef8828a4e70c849165159a2b20f5a938c79b0ff149be40588090be149b62bd926b8b0e210a4a5c9d3129549a63db83290ff9499e19787f6a4cb0c443d787d8a4c713e43ae52618aba4922028c3ad00a126de39989d113a626da8e1c55b2385497e43c91dea4bb21e40b348ab801e25d445543b787420eda924c7a32491496e0d98da4a4b3106c8c652578a86043292ac4e72089259e4c08966918324dc4604db780c202e26d1ce131b46064c6db495793d6255a482c1571209470e28691c285a71434169525390f6494637a885c937326ec4dc43b7855e0eda927c7a11085493643c924b8f66216a1dac3a70769470e3cc91c2a49314348e152478e6a1fd2922c5a71081490e0b882eaa48313cc89548fd937623f21dbc321076d277e3ea83038606277a91fc8e5126148f691287d4a477040c91cc127028148de2398588a46b1bd444f5233859e0bbc16652318892151a5b7c50d0b4a2dba181c9e1139d0c0618085450605472e8e587d0a45f1efc914522d81f648ae2ae810ea45321fc90152278af215ec1ab4b778a161e0428e41678742059a5b8c56316d303ec190810e95a712cc05d49ad855e0c84165490b8af6242a46bcad316ee2dc42b185bf11ae222c5b448d791ae26b2912c655139d2dde46b8b7695a7235c569859f028a2dc246bc8d72447046c910c103075a04ea8c2c50d2309487e2b3810e923f278448f52178a160fe428d48d7a42e2dc42cf88d72433158c90c521d807a0262486c9eb1219485e90b8b76a437273c3ea5219911616fa90bc8d7242b03dc8b652138b3e484608d812ca41f1694096520d8df6460a8d5d1ab1219481e09089c692d327ac4b48530a3071ee43de85f096ef05145694b75a2da0e6c2a2885a96e714348c14b6f8aba14925b3c4fd16cb157c2dd4935926e24d24e3c5ab0259235e5b488d7135b050c56948d7a40e2d944e38b7516d20c3c3d789ad16e2167c906856301ee44242de836f10fa2ddc4438b73051647dc5b3836107ae24c449989e113a6277c4e88b6f13421f542cb855511ad2dbe4e38b750ef21e045b7495d93762572906c9ad16e2482e2cf92098ac616fa903c9c716ea2da443a886916e22ddc902c56323e9480e403885aa4031e8c2d1883ea3ff0cac08551fd86560fa28fdc38f07cd47e644b91f2a3ef0e9c88851f590fa47ce2ce85bea3e3155432187d8a3df016c03a42bba27e0aea1c9c11b072547b62a884e30b6d23d6288858885770e741ab8359057623d28f5c6350cd1) (ReplayFast.packedGroup 6 0x477a4b7c96f234a0ff2990c7bf0dfa489298cc81306ad4bfe11e8702a5f7073c1ac52c18b521622912c395226a216a5f8d18107f92fbe0d1901c97db21945ff4beb90d630125f4d15517cf250c47144a7a08614647594117894e045c5f2c86324152f8e37e86f90be12516309840e822f251408b84a70b32158c2918e070c2e2f8c97d840e97c716642b18523080e2bc604c811f0259251625381170b32158c36a84950a45045e253856311d2045c90284a6822f045c57880f7128a129c2b1914d021a00f49724bdf93ba20925edc0a12581045e08b8bf092a7146c4a9848c9107164c89989530a35045e5f4894517ca129c08b854f11062fba08bc4a70ac6167c2de8593022e2f9c27884f517c62fb41fc8bdb0a5a2fac5f787810c86146c91287d097b7129c2b1859f0b7a045c5f384f517da1a645b88bdb01e616c42c9850b17d64bfc5f785710f021ebc41288e5115d045e23785b10b26142c25385630b3e045c2de84c125fe105c5f184fd17da1a64096812117be122c4028573129d4c064028572a5ff129c5b88bdb01e6158c2cf85bd098216c42c9850b17d62fbc44387af17da25a434c894f09152516253856323ea2fa45f8809512892fae44184a6928b129c93c8be30ac6166c2de84ed17ce105c2d784fb17da15342858b7117d62f6c57880f311062fbc3c086430f5e1f444a289d6822f045c0964beb81ee45340868a3580aa01d2490c92113d1129e253855d0b4a28d45f5810b021e27ac935c0f900e92fae5f58a35094e157497d9301020e49ac03a52fb8b4a28de0228522946b129c2ae8beb146a4bfc0874a35894e157416985a50a46101c5f58a35146e4c0403881072272026403e813925f54c06253855d26022faa98ac81310c14a2620d84b693a703ec08949bf849e451a479c6b725111e5e2378572894f1e5c4e988f317d6129c4df528f8a6e151408644a790c62f8c5f4858d0a9628d451b931517ca135c1fc88072632146c4b08957094e4a3c42c53198b561de441f5317808a103298ac863100e23e24dfc79710c6274c5f58a35146e2fc443389bf17dd129e36b86f317ce105c253526b80aa453497d52478282223605380ad00591e5e4798be317d62fa42c6854b0f2e2f9426b83f90b5a25ec4ba894b111a2fbc990810b00d24c5c21f4ddb8b5649aa446cbe911e62f8c3cb8be507f22fac2c6854b09ae16b44bc86550a361de498a89d30ad2223440387b310b2491c6ed479791e62f8c5f584e50f2d16de02f85b68f2f4c542d389d30d7a23cc5f18beb17d216342a585ad12f225ec32a897512964c8c28d83f7224a2f9c20b879717de4c640858069262e10f241dd2a9229a0ebc05c4797946a28dc3cb883aa6474c542d389d30d7a1de4935d26b138d4c8619088d717b64c7632492649077169c35e888d100e20ea98ac9d311e62f8c5f58be90b1a152c5f8931517ca135c1fc85ad12f2195498e851aa62b23cc5f18beb09ca2fc44e988f317c62fac5f4858d0a9616b44bd897512964c7498a8bef2396235a98fd13902594c560a29314a63b28d451b878117de4c6e2b4832f13a144962779124a39701b432491caa6330c2c3ed93178c92235a94dc881253527463d989d093a7274c5f589c702364bea981c879100e4af63d9885893a72fac4798be317da138c5f4858d0a962fc443591ed12f625d44e98bef0c861e0495e87db00d20c2c08549d397da2fac5f4858d11e62f8c5f8886b23da25ec4a589790caa138c2a589d307f22f94981931595e203dc8a692ef00aa025403a5303828a2faa4e9c51b0ef20cbc4e952bd929625d495e52fd8c3622a2479cbeb260601cc03888f3146a28dc97e531181ee4532479cbf117d64c0c46b856717d216342a5931117ca137c4798bef10ce1e042d6897b12ea49d45b48bdaa62715d409648f38ace051457880f711e54c4651a8a3700e601c4987d139261b16a4096530b8a8a044a984c0f702254c1e3069305808a22a2981c5672603043497fc0f725f54bf689c89c6a5f7051457852f98ae2122a97bc0f925494bd620d8504a5e7106c05b52f18cfe1b3a977c32f02154bb61fb87790a414bae2a084bea5d3011420752e7815e4532972c07d01314b8e2a2813aa58713cc96152e18206453296fc48b0ae2209296ec7bf075a218296ac121101a4b5296dc3a725b3204c42d52d792ba235268bc05d1a2d4b56420883f0b12184434186cea5a71eec1598776a5a3441404c49df8aae277a967c5f1259b11e437484b6a59719cc2fa864f0d4a26144c852c986a21622963c8130b114ac62ef87a681ff03fc95852c5a306216225ad13b096a11f2961c41b09714b0620b84a8a57f010420652bd8f02190c8e552bb8c221b3295cc4750b11276e08289da92c7258c28d495392a6259245ac8b513794ade07e802ca56b1a6439752b38c7e1fea958c2b101c54abe30b840ea55b489428d52ab8b3a21f42e0528388e612da93ec59f0b7949ee23784a8a4b317ec88051c58b1a219c3c085ad12c614728d6c0fd01c546462948433059d4626403885ca2ff18342075175a2ea1f428b2c643087d453e4ba914f22ca0fdc3bc85289143228446151758a5a10e28b2c64310e21f6a8a7c94b12ea190c43884390a5a1f628a2c80710b1129e23784a6a2330abc1804e01883611824f5c0410a45278602d854693bf)))) (q (q (ReplayFast.packedGroup 6 0x48bc53580f30732296c1b788630266235447e94b507d221c44328ac710e62a449e4839b141e1c149178a6b01e60e3c53b811906de04cc46989110f5e0e6452d87c306160bac0b88a32a96b09941178171145552ce1fa83f30136029425f8aaea9632a141fc8a8c8a2f020428b54af91024af2a56d3f30d961a0442c54ab8a9616b295ac4e1256952a62798e00a94f1664291482d874a4b62413c8270ada20b25e7c0a1013e2f3a8e2c55323894fde043868b27ed529643183e8a6af02049ab838b122d528e30587e70cd55286008949f803602621e3c0450c260f1aa4ec6f10dd617c2a4dcb9d172e1e045cf4a6194c2298c2f854998142309aa4bc1d103a6004ca3f4b5181462d42a4ac08126ad524e0ac815706b552463bb85f0a91f1a442f8498b829a262aa46c435153d522e22b84a0a913466c0b254878bba0752a42d3970c99520e0ab81d70bce00b2a40c043278551fe2ea842ca8fb02040e8547b85e251e631a8184855b1dac15654778c1e51d601f842ca8e725c44c7547191722382a37c5dd0d9d51b63ac82a0a8d71d34150542f838e0714a2e942f031151a631a9462a8cf0164a32c6370311518e3a48384a8c3117403a545f87220f82a2ec5e1030200b2a2dc6350311516602c805504b9515e8bb8936837f47440df9154a8ab18d4a29c0590311514633c81bca89f238c45886a2a89b32fc0a28b38a89745a48e8544984022102a23c6370309511602f8182a8870b141f44b07986205145834c138142304aa20c6730d4950fe0f98358a87b129488e543b80b2061aa1cc059030550de02c94358c6a061aa19d19b283d50c60c3942f804217c2a16c04d283150ae31b8186a85301340bc542789324e22a12c67b0379334626f84c909b63342a11c71328431884327541f809e08aca0c48af8ce61c2441086a28edb1db4457541da2ee0582a0dc321022550663148176a82f1c149f946b58d6a17c2a0acadb028a2e62a09c07d016d5046027862702ed503e0439122a81b1ff43fc86571281502e5cc8b95098a2e4aa04c177280f193ca02c97311dd500e02a80b6a8030cac08753ff8c6e468a297c64504e60c4480b42e78ad21ff2172c2e70a5e0b926e4c1a5035637229fec087048e07529fdc03322014fe68bc86a4a7ef093c0ea45c58b8a172c35253f58ac6043a669c54510b2216c31b825305fa062a265ccd31996132c6724cc789ba13442718cc699a7131426b8cd2a7e719fc36553f18a1212da9f7c6ef084212da9f6c4570c1a010420853eb8a86112c08649538a9a254a9f4c6090c221fd22a8c5510b2216b29f3c7af0c921f5a9f2c08103b14f8e020860d08ae103a9f0c6450c862e929efc645062205c47c153dd846e07529edc2bd059928ce519887114554ee64dc897c8b47168c2d388a89b53184c30b883c9b1f36a40d281990362363a6d4d3b90356064c6d453b9a772364a9ecd3d91faa3cbc0ee9024a7b34f640ef81e91df54f6678881e31f694f5e34593409eff1bcc28087669bbb169c36188409b5737740d581931b5537767bf81911bb94f5630a883ca7a7064c0cc8f08a7a31cd41c253cf90fe4f364038948a7972b0c3218aa2a79321fc9e3c32b07c94f169e293c71e7a07b479453c783d207ac84953c59e1640cc0f7901ea787185421644cd957e2a8c2668aaea78321c49ae53bf849206129ded3470ccd29ae534887114d54eee11b93ba87830f043ec53bb8d16074a9dcc19f1db500a6014802b230516de31b85b6a76f16642ab85bea76b217442f87bd22694ece2c785aca763163c26e85aca75f02bc054802c92bb14042b7c76709661d7a298c5a526e912a646a895d11a616c405084170a6215bc25453ada22621029d5c5790af60d629d4c50705a6141223dc47b00590b4e2ac82d2a74f1a0c23e53a58ab211a29d1c5dd0cc944f6091813f027a040489e53a1a306217a9cfc07d01714e7689a920d90b6483442e539b89e61bcc3b253998c9e4e5e4b988e2a72b046c98653938b0612829c8c12702794e3e29c854308cd225644a88f88247048c07e813aa71b2f9c1fe51ad824646b29c5c5ab24214e262598504895711bc25553878d7e21029c2c1c306a54e0e2c1885ca56f040495b53818af615e41cd92e326ff0e6c42d537d8dea1d7a9bdc43b129e255c06084a889f7166c27d5379900a1a644155377816604f29bac1210259254e2c983f912a54dce0e881d7049e4dc64088860a6df1a7c415536d83ba07ac0f48fd6a6d7078c0f290268a3b164c28e444788b2111c2a353698c6618c42a353678972095c25b53478c164d1a9b2c14f03ba058a9b1c1e303d23ef29b0c6bd0d7e02629afc97f0b594d763ea83c1878216b29adc35722860d4a441c3f911054d6627a85c0a6af07ec48244fb89f617029aac58725314c660909318880f101c18a53538f4220f29a8c8b10d494d3e2d386bd09414d363c087d4801f250c007534b810e00b29a4c79b0fed4d1e304883ca68b02cc25f53438ba224e24e4c68513914d0604081d4a67f1bdc99ec4ef097548a699485ab10fe201c420861102420e3c8948359245219fc0ab853d23064cee1fa8588a67318643d35337871e4cd637a9128a667226c483533187321c0442f532f8c5e44d2996c54502814cae89a885897d721c45f5532990fe4c9e4038e02a64b19fc2f85323910a) (q (ReplayFast.packedGroup 6 0x5522ab2c03d08c54bd623392f508c9556e04d84beaa9349d45cd522d82fe18f25aac78116aa157465a4b558ef21e045b98cb493af275c65d8b3f828a2cd24ebd5490b2e556c5ac855313ae559458b8325245a2d543c08963167e559e2b38b6893af154c4eb897f276555962a98a13142211fc195810b007a555c5aa878124ea2b9aab1c7bf072a03ec192810b021e557e2b3955eaab70cac08591d32ab603ec5b48567072a557aab0c3f921a9557e01e83072abb016403a555b8656042c01e85b108fe55340a28abf157a31746418119100a555c680854f0f0255444e792751775554647286550b2e153c3c0851b2aa225aa4b1c4d707f2258c2d6555987320f82aabc55d29ea483ca7b9138aaab12ec25f841b0a11554e30893f3a7e64dc436548278d3e209a8c8d1911c0d55462408824a32315648c8554f91ca25442cb869f25bd5526aa48d0d028a2d82aa6c38f0242204c1ac832b23a60f84040931503e64f72aa5c4330a514ece26f93b2aa9316ac23f89c70656042c2c3811f007a026443f9547908208048fe554582a60b1aaa1c77916dd55061cc93c8aa7f05c45dd52498ab24922a9ec1b7068554ee2d587a3232154e6049931eaa6f0f5c91f8826916b138436c9535116a4ad2a9ac6d9095554ce008801301694be6142827f11ad26de4b689a88fb326dc3ec50e9a1d23b3428c90d28adb15b497c49bd89c21a74246873311ba26f2a98c303104954be0ab8081005954b678984191f6d54ae7ff90bb03c63d6a834c3a51026418a4dac5731369418e090912c9c8b39ac71881e31c893f067e08fdf20d20cec8494fc1a0c63f5c19a8fc0a0c70d0419b9062aa533f243e58ffeaa4f0284598552587e6143c2a35523a9a215749578b72a5ef14e497b5521856a546aa8fc5330a7e0432a8ec5d50bba19aaa8dc0f501c55466299853f021d474e29b91d2998f331c0c4551781f2019a1e6c3cd07860ee492bd0211d6b40ac28c8ea6879b3ad41e690371d5214648174eb59d6a423428c9096a02714d492b43d1a0260f241e8902ca02740741e6907a877f404c1e483bf07a2407a809d51720260f34838551787860ee4808551588d2118ca89c60d1151544602a950f807a01d2a7ad4d10b4a1574a7a550d874a20b491a9314aa17201c37a887b10b141be7fa906f067642baa84c11d02b20af42f59138aa0f05240a18b5caa0b050c0a48b52a837159ca688451021925ae285859312d51f4e07d941a8a571f4c29587daaa071bdc94452ad8b26153c32183f9255a1f6aa80c119260153fe16782c70ee20af2a7ec0ab226153ee4fa89f7005953e650c8a1b005953de07c8071021953d65b98617146e103a888c3a32221535e47289510f02535aa2ec55f09e216f29f5c59707f212d29f3c31127cd4de62cb9378a6e7021c9b94cc782aa5172265ccc709954676305919c9b9306a46e4536b8a6a4faa20cc1dd26d50fbe1f78418a9571634a5553d18c5e4f429dfc637277d334e0318cd2a7bb1a2c9ee41638296058a4cec157133947e62b191f8a9e70adc44754f1897a12ec211847aa9df47b4271897d29db26e439954eb91120f8a91ec7bd0f7244d4495885ca37714348dd44b58f0248f428d40898b12022425a54e9859e0b1c3b887a6a9cf049c09c54e587e252caa71d4e310de219c54c54e3953a21d456854e18a1e0fcc2b491daa9bf0d849bc4a49949229341be8a6494930dcc1b88a48a9bb1e6c41e54db9fde411c0ef90a8a9b31914879535fa6be279aa6bc59725bd53562ad8526a9a70cac1f04a2b8cca28ac87954d18b4a52ea90cc59f2431529e2ab85990a413bae1f88da38aae529a6c7cd8f1b46067c0d58eeaa99f0cc43d9888505cd53261f894baa79717642f384cd21c71b3404b86ca9f4f0cc42b49322899b21fc2664e13a1c2411438690e2899b16aca5c83f50bce17ac01585ef07e6009c2f085d9004204bc90491fd065604b49ba8e1307ca161ca648841090a080436784991ea60b1c15e8b690722159c05a8665097205142668a2b21c93d4e00c85d90859384e2d58019004e04b42c39361108136ce40388409b1f384c7d381911ea528ae9e58abe916f363c51588b71dce068c6d954cd87e20fcca65c56708cd53260a28abe86970d2c2c454c789b6254aa62d3e50409530e4068840a9830a541f4525f8f7e497aa5fc5ab07ea143ca5ec121101a16229a7c3f107ea4d3aa5dc55d0a4552de40383f50a1e16ac08d8588a38f0fd41f9918c9457363c6e98f1103223dda242c8630be228cc515886b10ee1214a5b91c7153152de2f894b729731e6c99454b7a7920e6c0a28a16890b2b4454e801900560cb41f283e914d6121416354b587360f92a59c5a50a4550c62b4850f07e61edc92fc0fb0a8d38de0818306945717c45198ac310c628ac548886d238e2b1a719c79b0ad20cbc92f4a2b8be228ac5198ac3065a218c01583e514d722cc1ca82bc945717c45198ac3116617c45198ac314d60e642f88a77004e008452d81d9145650c41ca839b14d2283c05a8171013e38e4719833b1c6d29ae196886307c928ce1fa83f3004e0084439887110ca2a4456393c907360e645078a5b14d652cc51986d9155e02d425f4a6b90e221cc5488865158e4f241cc8a5b0736283c36b809f146721c44398a9110ca2b1c9e4838f14ee0e6c50781190e0a) (ReplayFast.packedGroup 6 0x46ac93a447b84e6540463781212a4232fc4ac8961189227ac65987810a9e142c07987af0ace165c5488a8f0b621a7c5cc831124ea12d4a9889cd139e0fdc2b8896912a2553cafa84150982132465d84631956269c039807108f554061398cbf12b2258462489eb19661e042a79551139e49d45cc49eb880e2a44547847f2aad2586ab3895984e632fc2cb85b1025e11fc3e18c950aaa136c4f58c490f5e03cca7a8cb30a160fe43c093eb12b2146c4b2830b19562584321896919761054379846d18de4dd42bb84bf23a6042ca8695e088db02f4079811906fe5404099846d2ab527ae1398c9509b632fc2cb847f01f60c845cc864913d632cc1fc878112c927ae2d2855d2a4627ac08856098f7e0e8498a56078c26102a4b2c55512c94b160b88c34a47f48fc1eb4bdb8f421e4c2f849598b26132423783f917b64b144ac50d18cda4342b02c69d022d57de37b84baa2eb1efc1d595f692cb146c4b28655129a273c8ba56038c8a14aab00c68f08f94d662cf935897b7136c2378bdaabff14f442c5335874a4cd2afec55f083613c4231478387e61e0a413c365104d4b7e4a888e525bd57ee0508ca8ab77155c51b95baa5db184c30484608fb725d44a587db25da10e2afcc7bf075621826c5c7bf0756362aafbc8871b1557d6270869d09154d664439358abe71efc42c55f188de2f7aac8c8050d325642af7c1dd1e6d457e8af8114abdb1ebc18787d4a6df165c9b752d3a5a609dc1408bd2a5a730c41348bfa908b16ac43d884111e62112889c84325a6444aaf5d5eb18620a1c5c055eb84de09dc5dd550b859e1844a74528d8f0220a2945c80710f64a34a854845900e16ac43d88452516380aaf2c7a10f262db23d2c7a516e548d642d923510c10d0e40285970685578e1bd837918154e1e223866aa5af201c43d9386814b131c052813325ae54d2ae9c11f0b1109ce3e1827323f2167c2b185bd16e20cac8ff9375021e242401e80f900ea542422882cb058e53440a98619227217ac3d355a18afa12faa8cc1bb031151262ec85e10ccd39862e995a084e711fc139832b10fe0fa42d5810b025a546401e858728924b42297c5db0bc6199a139c3b308fe1f0cae9827306560f941f4852f158e2b146828e6113ae1384af1931719b61424ab055e3a3fe0cacaf1803d0ace53dc5b4802d2bca023c1c5829a9cc347fc01e832b052a0a4c5df8099186a006c03e809f00ea39842b3831116d23182297c47f065609cc1f491ff2bc6574c1d987c30a5e275cac586992bd643f418b954d2ac6576aaf5d0870ef21f2c167919921e914be23f827306560fa48ff803d2ba61f0c14a8099003601d42b38b692a9a5792161c011013109ceae983b30f860b0c19591ff2a9a2224ab189d72bca31841f08399186a2efc13983110a5e05c4a2a8f6cabcf12fc3a184b8abc301f4aeb42c386560b0a9f0d51109e602da161d5d3076611fc3e191ff007a22244eb86992a9a558caf283e107320b0c16582cf2b3a579c04781692bc205643e182bd0bbe17ac33393e0abcf00f423f809900460af42eb842c85871f0c23f91ff2bca1a6401e959b2b26579c04781d9252608140a982c30c321e9c2f593e12bd30474a8d53e188fe00b4038850927c1579e3e1847f007a026401195db0c3210b2af2c03d2bc6576c0fe8317085a4e6c16555e3807a578600e80f52bbf043caeec56700e9576ea74939b058d55462d88119100a5542aecc1f50da1575e02a80b4abab0e646c555d38a621694a64855d08fe574c23f94f4aba7101ca7b920f065649ccaab95092a8926f614189bca5fb011c97e55d18e722162ae7c651277957362ea85dd0ccd572e34e8732a35705c48d555c988ba19b2ae3c11d0579571604081d6ab8701f405a55c18b4a14a48c2958525d156fe0c1818500c606eaaded0bb20ae07a47ad55bb8aae46cc9578da2ab7311444f5840eab6f185c97455b58e0253f2ad9c08d03b156c620f91ba8ad707a47ae448d8d0a075a244c4890ad61232ad7c87f1b6556b632190e4a9db53b44f251aba3560baaad5c38f07c156a61ca83e0a2ff113c8bf4b778a9e2ddaad3c4af0b11569620f8466ab4700ec30383ff234a23840b255a18bba1b2aacfc82321e9560eac1820327b5567610186d0ab3717542f287a6ab334eac9ba5597807a56560f9957ca60b185c9825593ab0655eaac8c597091a2554412558f8f7e217a5efc8052a022f7aac6d01d21121c4c841558b84021b429f0d3e109c24382ac4d17301021624ac3c81103ad561630886130a51560e2eb85e50d9554062d89500ab031a140e9557f91121472a98d5310fa955f60408098a5174a2c42c554ba30a552aabdc6110f4d1476379851caaf33f747de81e91e0555de21184beaaeb16942c455738386096aab8c08704c155be058802ca737175c15e52c592a2121a462c5a50a5114764d3939b0b0611e432f92c487f70e3c89443ef8a16147428d896901ba0fec029862d01ca23141f7556d8aee55ae2c2812caad306dc7ee4343a6de0d8c0db8342a6df20149b755498d5e17c28c3c537230d3dfe7bf875e81ff047407f55298af222241c7885d07ce4eac37a829527ad2486a948ff6868724841a1536f86c64dbaa81c69f09152d56279950293af275c90a8cbb2552163c26f83ad1896154c2d6897b12ea046c4e38cc316aa))) (q (q (ReplayFast.packedGroup 6 0xed45e45537979a49cc5e39543022e0c3c34c886502862bb41da8bc906c20dc41459536acff21943c09603ac06235a082c10506094d6e0908091012e4d6ab3ecc1d10d63062b3dcc4b10d631326a9d1351aa559e6330865b2269591e00f80250169549e2c8886b2a4d54d62639534aa130484a8454df90da537a9f3c55527cd49461cc9250ab67152cb2354f78ace53da8cec73d2339346634795b2924f0be412283451a32249c0ec542f82aa50ba8a7c555229d472e2aa91caa5ab16ac96a53c18aa64f02912c7bf244910ee261843aa9bf165ca6f55d58f662214aea5677a5d6217ab3ac4750d2130ae050809f1855433686690cb0e0e4322b39c41d08c1341e6838877197159c61d29314acdf1bd4a57566d80da191c70a566b8f36469ab34c88102cd599e662886b198159962399576a4a3222492856638042009c1f980b5097159863068760acbf226cb20c32d07c532a623984ef19524a0a15dc39d2c820aea889c8072bf2579437f91128adb13742b64845900e16ac43d88451082009400b9360a49f011492756578cbe595a8b2c3f922c9597602184b4acb70e0461e5659902604841ac915f27ae14f498a56578cb217c299dc50f267559562c8882aaca71bcc99e56038626580a99cd339058d59462698c90ac9f13942748c96ac9b42ec7ed81e12055592e30c8f2caba31d3cae8554582b2551289bc071226d592623984ba927f232449f56478b1a146aa93c8050d36549ab22c3650d3642f299ec4732679590e83d908703ce3f32ab7c47309de4fbc89286b90d5a23d299fc473267d02ae055956eac8305fc130563f92762642ae5c2832b9558f60618e5aac7701b46e9563985121914728563788e613ac9445635813e301a47ac5f1227e23d2b19c7bf072a217ab18c47309de4632b17c7a32b8220f2a77c64329dd479e29f80f923cd58b69b48666ac57223c49556298642042a985c537261549963229264ac4f201c43d88f8a47b48f442d524f9152493cb12c6131151588e0909492ac43457c04581d4ac3f00cc3008164ac3b18040b0437b86f20deab0dc92f11dd58661398baca0734a3c4305035a072212c81a561791b60592b0ac15902aa0c22b09c197285909ee13d8bba850f0a1c322852aac2305640ab8352a2af36a445444398872455c8f8560f80d2042ab06c60d0ccd582e1d29128ac0b097cafac05f0311490e0798383248557c630986110a41564642d88590dea0ec2aadcb8d07022de2aa8c5dd0d9954c62f486ccaa4f0d8c41555218eae227aa80c05500594d362a7934c88171e0420553eb8aaa4faa98ec555263951fe2a7878124e904a60949520a6bb010c04081f728fe0752956c0a1185949ee3c089a0a46b16a49ba521b8f7e0eac91a437b86f6301a8d9c60722a946ae2cf9374a1a3017c05a4d5396da57e25bbc59516ed32a629d85888a5745642954c0d8b2a26825efcbdf199619245d74bdf8c8a190c5d04a8b89da16f24dac475039e1a424b2c37b06f230324acc92f11c51f6e2c885b18aa64d72296c6f52bf113ee44384fa8953190c2aa89750fb614b48f8440b89b225921f7c4c524f509ce1f7926108160fbc23f814304e653d42b1847f29a2167c2de91b30c2e56e408680f90ef20fdc1f884c1253a101c9ba812d227229b4549959115350fbe205920504e60fbc0a1840b0b3e4dd4636811916e2311c1bf80f30f5e158c2de85b1197226d46498555095232d434c8cb5192615545b88c470ac6167c2de84c112b22e5a254c4c1025e13d46549527095204ca4dac59f26ea31b465c88050b2e2a2c54685630b7a130423f929d28ba53dc65a8b97195254e434c8645051211bc36882a11aa626d439949eb853e41a4150494d87f227aa21fcc4106222e421f7c40b2416221c43e854f0ac6167c2de84c104e6050c86883ef0f024dd46618c4d18ea2f7c64d83f90c8610fc9328b9e887f0dfc08c80f3139a275405e894d0266030421f4bdf95362a74a7b8b9f2a7258144ac43efa1a2050c205920b110e21f42b1859f0b7a130413983ef26ea46ac90d869912ca2f7c1888b910b3e4dd42c9850b28ba2e34af88b94a437312c1888b9aa35731341888b9e97bf164c2858c3d18822f7ca2e846f188925962c983f90c8625921f7d0d10286102c90588870b26153c28585630b3e16f4260827326ea0fbc90d92ad0d3246ac34c854f187a25645c6521b8a9e312c63887af2aa2486a1f7c40b0b3e4dd486881432416221c43e82731986313463a92ad06fe04641f78b9ea35720145ef953108de1ebc62284f1188143465b8840b8286102a4f5c54f0b26146a4dec807108925864b086f30dea309a4b0ccf70e0230c22b8c285177512d60fb957c88f7076c968440b88f6481c139847b24c232cc2a785ab15222a3c2058807108a275c27084b5189215c43bc88430d262e644acc7af0512191418887d88ae309cc637840b08f616ac25a8c4906fe4984659811908522e641f7c0f30f5e164c2a785b124ea0c444e689cf017a243432a813305d60ba405083ee896b2a4454780fb064244dc0398071263d102e23d8273151e2a4464a926119660fe42c984db0b5611fc3e18807108a275c284864312ca26f43bc811710864344362840a88f709cc65f895912c231243d780f313d632cc2a787812a0231bc23d811720d2305c1c18b990622) (ReplayFast.packedGroup 6 0x3a4e30684109d1f120c21883fc915f00dc4574e8d83b61b3a745c53905ea018a743c86f17f522be30088ae9d0b18d4031c00b0312018c2a34e838e9a0e12457c1ef115e39e68bc9154800708fc12080029c63538c5488ac710d22b0a716c4572dc1388e7118e2d186621a460b4e2d90de219c60d4e23987630d443a8c1c9c4350cc0b24e198e2e1cb439190e6926f079449b402983ca00a2429cc95099e32aa3edc8670fb50bce00d801300e9039e22e876280075bc43f2863100060e143a6825d074a245a014c60122aa23648c786791331000eb7887e50a6e00f4001825d02ae02041cc80e7005210a422e84571c4217542ec85f30c1e182c32f94010a4e0e9442680d703ae170c9a381db2d7e214c17981611c32237c46480e51daa3b2c2418ed090a7388c179c2f310a63d1a711c16111c2238c8d288b11c320ff486a90dd0bfa436a70cc03b006e3b2a014c0e708ae000c073845d2de209740408157007a38842ea85d928020e9406b81d703b600a407346a78e1a5102179ce190d4d039e01e82f30fca18c433585d70c1e182c1d282cd00ea007415e4029ade2000c3f286310a6e10a422e8e210be6183c305865f0a4e21341cc93bd0052039c4298e1980723a240648e1890a7388c7458e871c62214a711c0e5119a22c44a183ff0a323d7c7ad8f35115e3d82073c03b22aa237c47188c911620394073818d1d663a9c75788af1d61039e74c8e911d2a22bc74b40298c1e039c3538037005138863f286310cce21343b140e78be6183c07386a79c5a032479f40e7a2aa237c46480e500533aac0c68e928007081c17996f10fca18c429b83d9291600a40ed81fd0522452c3b9866d0cce10a422e84570be6182c1d2884d059a20f429382bd01ae1a9c71180031d6e039c8508f2b1cca06fc7e840e787da120c7e990ad1cce3e3c75c851900f2013c0734003800639e48aa88d911be238c8c788c91162039471084831da222bc7674e219c423a748e88ec89cf33a14718c4831e9a3d3c74488230a320f3c65c4e239c623a348aa88d911be463c46480e51d423b4c8e88e229c633d2c0648e308d4f46fc3538e791e863d6c745851900725b5a73cce831cf23a3601b803b1d8d39e68aa88d911c2463c8d283fd1cf2474486c4e839d423f9c9a78ffe8d4f000c746915511b22384471918f234a22c41fe86a71fd622bc7f446a78cf206f435380791042208c7414e8d8006214c742cef71c5a01e47a2485387fa46944d18853115e17f47a748539ebe214c74645fd8e165102001c0031d8a3d1401c8e851d123a3c2fe8e8c9e8b3d1c7a28ef70bfa3cfa762c003006e00ec7628e9d1d923b2c2fec70b0bf946feb7991bf1d6f5bd401b803b1d6d5bd674380391e5546fe8df91551e6a3a1c4298f2aa37f23644708971234a0ff48508fd11f1a426c385867b237d5bce75e8f31213e42ec9a7c03710a71464b6b4029807a18c4a3b946d05421d5c3b983a510a65bcc01480750cd6007430593da80531dcc32f8029057a0b34b7a96572d9a4d3cb7bc2d30f4d5bd6b6582d311f21e9ab79c53d0d2215dc23a92d08ee71dbc3b982ccade30bdca2a56ef80aa4aa405b548b8fca00f404081f32afa16a491a81d722e6547422e948aaddb1fcc22c866cadd7181401b8164add317ec0b256e791de23ec003c177000e06f2b72c58702815b8e379918326555b86306866aa803159c3c1802d00e2118a904c39726ed02be0578bbd2412051457453f58a8614d4a005209815e2ef407b814922da2e7209dc39b279102be2cf9209015e2ba40a1888b173902be08d80f7027648249fa83db173a02bc09c8563075e5b7e086950f80aa4e7a9fac0f727e902be98880af02922ef42cf856328ba03dca87810ca4d7043c935810aadbb53d42039556adb72dbca6886170b4a157408595b90da91a9e0f286a6adb3037428c89a58ed62692b6bc0eb127e1002b6ac0dd01c95b4e0c881a31ef55b462b092f5a5ea1422b67cdf5086a4292b66c02700320262b65c025002e02622b0c5650ac21422b64c03b11b624ec0b1869d07f95b1e23c84bead8b0a141448c18ad87007401180b8ad831c4c38f90faad7f5ae45cc8bbd10e62eeab59d6b318c15af67308384ad735ae4438886717855aee5758ae70d322b7ab5ccbc110d62f121e0c55307815ade4ba9264ad6b021c0ec56b390ce219462e4c8990d63222b58c3a7024e4b64894854527ee0502b57c08703a15ab6b5690530e22412ab56c7190e264392b55c11901e60dfc09956a98bea189c21b871d0c9d5a9e2fc898b2d4b0ff4b51c93b11cd585e3039616a65b0224996557183a655c40eb56a18aba381ab4fc0f723fe453401e939525c95a7608d920ead3701f401691ad2bad5a665e9814515d95a5e18f83e4ad2b161c08e91e6845f05c411756938ac2170ab48c4b70976108c05a568f8ad21fe2b46c04f042605dab45cf071e42066476f5689900e167443e883e8d1b1a340e948a18b56530a073c8a101cd38062758e00a4871ebc1889242ad0f059c3df81d90d1a2162b42c6090cd55a0e07b813ead03204c42c567f886a0ff2b27c3452245580eb278c9509ce32eaaa1c33105cd54de34781d4a6734ce416549a182862bb4aa187810b2a21944d089e312ea580a5e6c865022e050c5768bcd0b2e54dc5e887812cfe273c47289a12a87)) (q (ReplayFast.packedGroup 6 0x9cc5ef4aef9a5e3d0c475920b110e57242b191f50b3e00f4a88807524d6109c00f802101f2016c02c914d26ea2dc46c194d11626352cacd812d058a0b042c085850a8e2134425918304c212fc30893e5040a2f3c8a9902527b2402c818833515dd2f3e09893c5179d352e6ac90510a8e454c4268131206d2c861ba837a9627222c443886316262c848a981311aa2151c6a6857d1a96146425f95fa9aa3218c426884b04c240d48178f710456146460a4b219aa240f42a38519109a2cc409890309627221c0a191531aa240f42a38519109a2c4c5908371206134be7a18d2f007a38d602a859f00ea13c40968085023602da70ecf4300aa167c0499211011e01d427880b69a5f3d0c475920b110e57247568d2f16e2167c9ba888b0ac6109c01e8e1d242204b47538e3500e254247528bd91d522fe6098833507722c725eccf431b0653442cf812d023a161c047921116e24dd4905888b0ac647d447583b1109e2f645fc952f03ee041c2ec94e89c6b34bc935807522a6041c02d81310a8e21347544e29ab26560a70ec59f007a2bc47a18563241623ac2cf8887084e00f4ae48ead1a5e13dc9358075020e016c908854722a621340988ea8978f3ec4804902f178e3dca6c1c4951a471144607d4f50819301e0c4810703752f661d8884f04ba51646634bd18ba655425e5c1311f5d1e96acd92ba884f1e9401e87a517a22dc45e58d231e86482c2b18bd917f21bfc380884b084e151a5fcc56324163d0c5fc884d0a8e11248f74bf990c2098431c945297b32f2c5e884091c3a482c445856323ea23ac07b8bd50bb217ac1f887a71c9a395c28c8a0b02862a323d2cbcb17a2102470e920b110e158c8fa88eb1b0604343d28bd71ca22f542ec85eb07e253343d38e4d1cae1464a464bd5a4162f545e9884f17992f5ea24852f17a51e960858d8317962f44204920b110e158c8fa88eb012602543688e530f4a395c94982c51ca238a472481ab03de235a3d2c56323ea024c9058887012a1b447298e1d17962f442048045008639247268e2903de208c28c8bf88813158c90594d129ca2f5c4278bcd0f4a04345e984092db91e962cf85630f4a53445ec8f4297af167cb5087950ac653943d294d11e862f5c5ecc4952b712f5e2b1928f021a21845ea801716d92f5607a80f917a654bc0aa8258884f112402d842697a7167c4994bd18b0e24225e6c15502ae09725e5c59f26ea2dc4905888b0ac6167c5768e4b2d0639241dc8bc91c96348c096807f2b7e38d410d82291c7a448c72a4bc9981e2c041bf8c08978f0d0410d82dd180d2bb64d0914d0761268607d80f7076124ce07a91e692171d6c14e44a989522f4a2dfc121069a457a254c4a911d62f5a254c59f0ac616fc43e948f12162f1c5ea85630b7e222c08b830f10c616f42608bd9179a26840a1927917a22bb45e584a9076a0a2c4998bc906c20dc41eb548f8ac6167c44385be9217167c2b185bf1116242c08b814315d945263189369229210442ad866ca3bb19a433387b723b9443ea47910f214e1c1c854548fa15642cc38e90b88833523c9b684191f59523e7848f3103c23bca87cc0fb06562da48ff85372abd0ba6a7182e921f14cce83d8f37031e3e62174c2d105d1422e3a08f4685d30ccc1748c3321160f643c7948b25733b543ebc0f505790ba6174839b16090ba63e1908b07b2296c52b82e91702192460f85671da24ccc3eb8b69021e0c5c07a838f2bb51f5e52d8a570b56159c085810f025a01ccb4a42e9872a302c3d780f32572422c3bc83d906de296c52b934f185e153c3eb89cd121a0ba4151948b862e0b1a9a7c55d29a2483c2d2810b021e0104b4a5333880e44e49074125824a04e295ccb81062243e61ca8c0aa1170f741ec948b291e1fdc619908b052a07fc5c08c31107a191461a934f10ca50ccacf90f8a1172f4c84582db2915422e1ee83d9291e1fdc619948b0c2a422c95c9432a11720f461a933320f6422c4119086a66720f461a933306c6538e1c78c10a91f4664a45c3d9059d50cea1987cf0f9242d2a19d0c30f9642daa14c1a703363b829c0c62f0cfe1212999d33320f14d4e5f483fca647201cae752b987ba0f6495c91e318654ae695c932318154ae61ee838918224ae41b18587138e30d29a7d08310ca4ca461a5333907a41d440e8c34a6470c445c052b986c6380c61a527d8d6e4d4a374c6e925113e9eaa1860b1f4d48860199429233644028dfc2150dbd46a607b94e6811302248a64a8b8b362a2a1c5c1290ad20cb48ff93c71daa0fa48e9803d00ae0e2c935802d2666023c14d5137851e0f8286dc11b270204b286cc88510be4c8c42d87fd0dfe182c89a4fe991e61cec8a24f5f900a0d8ca9e48998b3e22626dbd2b90be1242e2b181030f7e0eb4910890b2d060e1c2c085bd0a8e12c46db4f4d80ca061a7a3c5cd101e52ba7a2c5110a8d3d0e2b1927c9def03dc76ac32f121d3b4e11f82570ec90e7e1cf92a89d9f20340908ece9da303e489b4ecfa20e2282765d0bd1e6e07947ee4d4b9a96213c6ad4ec989de449496693ef1d8f1ae42f84ec58f3a18243fb496f87da25ba758c1d50716075a755c243271212cc2dc939f0a06212c68b4ea18e36003274ed1a913313a663d9885e9c0f56142948e07093a15649744e97848e18d48d14e958a1e14442be857f291d) (ReplayFast.packedGroup 6 0x221c445802f06da0dec2b18f43109627bc2cf9375098247d43ec8b63164e28545af8a171692537c4b2869913ce53d45a088dd16ae24de1fc84888fb3050c1b6452b803e009405c446d8cf23a721aec15902ae0d721bdc37b06da00bc905888b110e158c8fa8f431096050c5b8859f26ea0994905886308da27bc5a594f50a561e045a1452b963e2d2c5a38b1116760dc41b0830f0c8614aa236c59f24f2280c502896486f70db4017920b1116221c431856323ea167c7a185b308fe09cc1bd94d129ca2dbcb6d87790c2e0c2cadc810d01ee4dd4a7a96dd08da284450c89f913da0dc41b0828686f70dec017920b1116221c7a1915105421c0448485850b0e1f64947901310c208fc25f47d9921216140498f4309e23874abb807486f7482c43185b304e611fc017888b110e158c8fa859f1e86140c1bd94f722a20a841bc8a1b143254e21bdd20b1e86167c443888b005e0db443185b304e61f641bd87af061e1304204920b1e86167c443888b005e218c2d9827308fe140ca7b915105420de45058a092a710dee23f850310960dea3ecd20b111600bc7a187d910970de48a847d9a416221c445802f08fe3d0c28188630b6609cc236c59f16e227d44fb89648813164c34c934d0f024b7c4e7437b881228444b2436d805e3d0c260920b1116221c431856323ea167c47585b326ea2dc44e58a010126025c4849211011e212c08e915106f629243ec8a85194e31a46218b2d12ca00b4aab87af0622140c49b836d23e21c04211850b0b2a11b44e647d99492212c322826504e627fc59c8b0f12ca1a643d78311126e15543ec4a4993fa09cc5414a01805e482c44588870541272e5b8859f005e482c44588870ac647d447589cb13df025c15049cb952e2a644b2866d0542329464c94f5196e0fe46608cc50d322a6454b93752a724c5c00e8e29173a191c86b4965a9ee54e41504937991e09cc595492981ee04e2425cca304e62cd2204c14314250dee4948ada805f00bc905888b110e158c7a1840929ee03e4086951100b6453449b837b022e025c48485030b02161425f884b13c124de142814305162b9a204d20b110e222c017840911d6167c49b92f901262424908811d050a050c4f689ef005924de90588630b660dec08b8093012e24245fc8929126e09cc1448cc0926f0a246514929973a09cc5c94409811e0fae97c811706f709f41418b9a86f30ebc954436d993e09cc598402f86da042c2b1810d01ee4a8c5b8859f26ea482c445888710c647d447585b306f621240178153058a010c5b78bd717a61764a66842d012e38a41bc8a990286285a1bcc37907d6454cb1d8a0087d709cc0a18a84805f0db4a8f859f24160dec424910516e2222c9ba8563021a03dc1d8884f01f2404c951888723ea23ac7a1802f049604b42048585097e0fac4948503012a025ca4149298ac6043407c938f299a0114a9743eb82ae51249499539059a075c2f282bc805f0db4a8f859f24160dec424910516e2222c9ba8563021a03dc1d8884f01f24a8c44388eb1e8624a4017866d28b613c41f54929812a13b466383eb816e0972017cf4316e20db42b192a3021a03e4905837b1116167c9ba80f70762547c4249105110e218c8fa88eb005e140c05b938f299a01145ea402f8b3e16cc27895bb005e38a4368402f876224a41bc88b70312331c2ef802f057a0fac589915286f30de41398143172524a605788b70312177c15e88b70312174c2ef88ad8f4e0b32213cb21084e2c341b98afc884f0dc41bb8afe87d73ab4788904d1f6a402c49b91bd2da90de68a996bb20990dd61ba837917110dee1b68563021a03dc809928f25462dc42cf93752416222c44391f511d63d0c0968587023e21841bd8a370126011402180950da2109c23385030e021bf40c29123116e235c9e2841927b20fac8a9836512c9109e949862f059a4e6c33343eb88ce140c38086fd030a22dcaad8ada86f70db4947859f025a161c430811f0ac6043407b80f92a3e4a8c5b893752416222c44391f511d63d0ca848bd7115a1de45b782cd02a64bdc2ec85e107e25334216806303b6025c71481f70a0612cc3808427178e2f7c301915317960deca588a7e86f70fac494876b139629241bd49cba03e3dc4819833b0c4e08744e548ad96e2158c08680f90b3e04b4a84810b115a24a459283b91d52373481b903101ba00c416280e515de3c2a592cea7204a40ac6e580dd058a00c40728f0915df23240d588df2dd124a680283b9200d22b65b88563021a03e42cf812d2a12047c08592a326ea2fe449482c5115a2bbc782900b1b8e401c0d5837f17152bbe577901f1b9a40c4785833b03563ebc510952e95df167c0968bf906fe0d0419a8a652a5e3eb2456ca6d115924a6166902b206e403c0a98335115b29bc97b436d8b3e04b408f811d1a5e3d0c57780731c6a109c5b8859f26ea114418a84f124f201c4224842911d6482c44395c91116218c2b191f50b6604b42c0811b2a1202640ed8bd91c522f7c59281430262407c8179007206617e401c96d5119a22b44a1892907fa0db4139869919f92c9608d858129f653e45fc8863077e041ca8c8b250a8e3dc480f884b206a08ac1b0826115fd2c961dc8371204e2c9434c8b1e97f3046c4ff89fd22712f7e812900b17f240c25e7c3f91931278607c89e09627))))) (q (q (q (ReplayFast.packedGroup 6 0x291e2ad8b72948b03dc8884a43a3364fea520c3ad2b1d274629b885882672f940994915803e009405b8bcc895311742844133922a12a40998117245e218c5ea4133895204cc48a886310ea21dc4e88c010f665a3c43b88750f3630024e8c1330952274471984a8947b45e40b149d190ea290c52044a9826612a4a028117180a274443187b3122a5a3a4e8c4a90266501408b8c05122a2fb45228a47147a1fac4e84a3d895204cca028117180a218c3d9891505cd04ce2548bff026638cc5fe413389522ffc099813b1d0e045a469c03515dd04ce2548bff1c6612a45ff8a3b147226f443184a917fe201c099885917fa24545fd8873022e48bcaa0969917ba235ca23932327bd04ce5fe8af717c22bd408c84a917fe201c51d8a3910c615043df87bd0f722f741bf80f3147a2fec43981172a824f24b4c885717d644549948af517f603cc5f980a517ea28ec51c8bdb0d0612fc04d88d302652fae5f08119147628e441e884117b615dc2d3869117e65abc05284bf17e92be6373869095ef12a45ff9229022e28ec51c891510c622848d389bd0c222fec4398bfd0f664c0c3c5938105cd28f62548bff147628e44de49f1872a0f924c4c7b30aca59e43fe49119f0606947b644a99312218c25489150f660b9c51c8a3b2d1e182c51f881912222fb408b89f1291628f2535d4291b5928f640c8bed022e2454a5249f18f1e272c53549118952262451d8a39263512a651e89890952206448a886317fa4b245f5811717f652d457a809f12222f840b3838f22522f7437983830176397418888d69223218c51e8989095220645f58bfb1472245451d92c9022e52d457a809f17fa0e044f8891117ba03ec3df83072b1e216c31b86f3226a02ec72e87cf0f9239d43058e7693e326249648117072a2f74488d2c9022e26244318915296a2bd45fe8a3d0952027cb5588d391a6244492188d6931326244338863122a21bc08b94b515f1262648a89892a8a2bda4c4c86f022e26240a289f095ef4c6c4378117131221ac0a28af6947f1ecc74c932f10b528f648a94b110d621bc08b839918ba1eccaea8569147a28fc86c4c5da96221bc08b886b122a31749c154b1903224544318a391476533437a94b10f663d1c17354cd947628e45f68bfb022e2fac344c7b30d1152c6964811718bb0a4c62e548f9ede392410e8faca91b511cadf857f257924561978914a893094ca2354098e6a4bc2a03c2f1288d5016431814521b62bea96bc185288e18e442f4a41948226f257cc14515f124565f2832b25ad11ae48a846b2d554e6e0c294470f7a45129c1cc0110ce2fea09ec13f027a15142c3937ea64f13cc94452e78c161e9c96fc5df0cd510ee1fc843a9d0f21d496f4c03898245f25f6cbed17fe21dc6014bed90da3a1a5f5cbeb17da2ff296bc1172592301496b8bfd25bf28ec51c8873137a2fea96bd2c9180a21d443b8a41148626f460052c990de21a45fe4c0597fe21d460252bb8c121cd436652a38bf210bc38883fd2c7e192a042c135010a49e6b4880baa43f3064618887510de30dc9818c38a3eb2e1c5bc886f170147c624a917ea3df201c2c451e78c1a4ba28dec23d285546162a382f72a3140c63139030a06f1884327898f233e087c4c550358c4e067c818c64f280a233a209c04508264b42817c5190bfe0374b6c869f2dad403e4b886dea0171d6c44f500980b2062403a80fb243d3c160cf8f04a00f00f403e951104863a04785d63701313c163138435006a17fcb53898b0d3a501a756c75b05413aa64cb864a86cf00e41b34ea5855600e428c893e9cab1d0472a4e81847e5bba72bc03d02aa016408381092a320bbc17b951b2a4a00b272ac00304c539460c98627009e5022726cb6f27d90ab606e82ac9177250c45d806e9c6b01142079185115106e63a681b89c53482c2844e1dac2e26426e6c6271405371e02089449b831794369493f927e03ba6acc6d10d9e16ac40591049aa3146401c89a581ba26926a6c23b21a10ffe30383ff1a972f9c0b14d2fa56e151a663c6510cd5318e19287bf060d122634f848898bb0e64a754c5388de540a625c5ab25ad2f7e2b487b311023d1c3fa48bf917e03525ecc055007a5a6a5ebc5ab0f4614a4b17849d10792f562d59207138e4c9c0858587023a1e8401e884129fe080c2164bd38f664b625e5c34f25912f1e3d992da97174e0cb3b4b89904612225abc569065e04425a5c10b23a6117417348838aaa1e044414b41a6d219a259dc5750a8d2c9e380885c8d130e64198856921b111f6344847c962f2c5c625802f02923172590c56525092c5e59d8c53164e31745909213162d2c9e0a28b2696772cec90c8c5c96772cec0a28b169677025cb4f4b27a42a2c5a592d2f702252c8662e920b113a218c1398c62963f183cb164b13970205149548ad495ff05640aa830095df17e4b3f4a49824e204c1d38358800f18a433d821f000d28668cf918f119e172c4cc4a158a6a150c29d9369089619a2504cfd51f2208747344a0382ee50143264a019cfe1d1c74049f99fc610d46e049f78c121b2a4fad0c11fba087c7cc49ef875e02cc43085830b0e12fc2a18140845f09c411749cb81ea3b524b2c88d0496048a46ec05f048e060a425d66710ce21c466147d981f24b9a398d1730d0a47940eb436d8c8a1cc2017c8eb2416) (q (ReplayFast.packedGroup 6 0x296c5268145242a27ca526ca5b029229329c6d38d152a09e4526538d851609d452e53838e9a562a532c07d0966017c53253778e8e4e22745c5451d153fa643d8fe89793109c5e451e3865e478a9a6c0352d4d3b9e30396c886271364189428790e60a1a45ac2791169354601d8ee694ef165c53b46038c06354257cc81115f104f61cd813c87ff00ec1ff4c6381f6318a747c5ff1d1d3e9e3d98fa6a6771ca4b604ed7a49254ea4b1c58f12c5100630384009393078476b41f983f22722997c253280d4aee33f92ba8dd311e437443678c060d9a990c24d2c9d43761fa90dca523080ca40408d811a5802928c08d2a6d471e8e380bea2cb09d41358116a29f091c8d185dd27f90aee5e682ba89c7138c8a743138a9e4592143c313050d22d605188b4a3ef4c84b1951bd89c2572a87fc87129dd4376b3180be880300ec2004f9f8f6a18d4173430782fe0c1a10bc3c5042d3dde9cc815e9e4b16a42d288a89dcf181c9c681629dbf01648de4945808a0f1c24e93a51289095612a93fe9db718048804ed7841a01e4a284c539e4e3c843e38f24894f129c82e4bd597aa314c78781991e91314e0c9818d20892f567cf8f75034a3b92488c91117aa5a2c0ca819d1e2124466298911034206a47bb4c539dbe3b6c0d78ee697ab06340c98bd4815b055c0918c532906074401080ad2279314e0ab8013004e021c89e4ab5a2ee2a7e30093fa94ef13246294a6f8ace01cc0864a33849e503a513cb5316ba1e045ad4a1796722cc43c08b36940b175c94849ef8e0227ba500c3af26ed13369978ac686f74394875870721d902fe2668a0106f6289c50280bf142e1f0c2ec85310032009c195809929d207f41f48863028a286e1398aaa940348d41bd44cd86f6286c50084cd1521289e266837a9437051405f4a05a97e0dea4ffc53722890dee1bd89ff142e21fc3e185eb00564cea1bdc37b14de28060a180be93ff02fc1bd920b028a29da41dd0ff13fe437205fc83b017d27fe28c8ed6935b289c54f4147828e382a268d2db028f15148fb40bf942e0dec4fd9383141e02fc43a886713fe48a450d40bf86f627eca5281472706283c26884d306f627ec409802b0032008401389ad29f6285c2a985910b5a25ec4ba8a0513fe494405f8a00940b1ebc1f8830f2bda4d343bc94d8940322241c783fb0dae0cac1f18ab5140126b61bd89fb142e26b4a5f87c30bd6176493987a689a3051c9c18a0f1426134450b8a3306f627ec1f894d114161634a55897912a24b04a5f8a05296a11bc24554d9918a282aa52d4bf14354e0e1bd84cd13f5285ea6c94a52706285c1bd8a77141e22cc0a18a90a9b323ac50b54b1835e06a46c95383942e0deca52938311660514a5854cd8f662204b4054b5940a1a6450d54b1829227faa52ca07142d50162b28466a7ab0a54b2f4ab581422ad29c1c14513f54e063d9882ca583204c1fa850f02424b028d4c5191d79285e8d48a17270205145615381a352285c0a19219153146a61bd8a7b004e00848d48a4501714ceeab193d4a65f1e0455b4aa595721e045664a278f022a921bdc37b144e0ccc2f5802b0bb2558c15e91ff270616ac43f88072a8e51d419594fea593312c2d580190a1e589c40392d0a4f705c41338f629f733f647dc81e91dfd45e67e98fb303d23be255ac0a313e52a9e04b86cc86f70dec5538143005e20ec5074303860649ea559c5590a4d0c0e181934c9563159c92f4aaf8bce17ac2f785e10bb212145648875157d2ab63c085b0954f05241bd4a899fba40b40f090bc86f70dec41dc027004203dc41d437b944e27fc0a28a9106f62a62533c3ad00a2040cb724a6584aa02e24b1c54b12c5289e5138a6514ce0cc4199802b0bd60b4415e82c705960c5c3f383e894cf533c513c8eb144e299c534c145152129962b488eb144e29a45488a65259229ce0a289fe94d323ac539943114d129ce00c802b004e00845399431028a4aa4a7d4a73803200ac013802128620514a7d80f7265d299e77b89fe944f3bdc0a18149005e283a503c0f729c126ee1f883f50b521282266c8130b3e048499d4147828e00bc5574147899a2a240a389bb27162ad24ddca2715660fc4a688aad099a2a243c08143140e4aa42668a890286281c1d3922314e6299c1b088050f5e0c3c4dd4a27899a2a24a7080f7028f051c50344cd944e133455a4a27a7be289c8bc8ab3155a1e0440c85eb0bb21e9c9c081210bce178409685a9154e54a455886cb0cce1a64a6c53df87e253429c0c4cd22f217ac9c0802b27ab0af49c1c3f10bd60caca689338899b133409d8a06a70348645578393028a281a997d14d072e02e28bcc32d22f2281c44294b4a2f322748bc52c98f6e040ca925179828a2aba888c57f0a8d436633986010d4645e49fd46e38d0a4ff2370c6e10b961b8a828d0170f92414280dc7cf20353e0e35d95489d0f08ec8d14e77925e23ea73ac9c31bc117de2fb843506cd07c60f894749cbb1254607440b90ca102a62ecdcb180b031c6c242c380fa0b0c9cf4c01858a4f542164bff865655124c6c14d0c5226325facd97032e3b825f6c32d07d12fae0d08f7a87831ebc18883c097cb0e44b4b443b8b2610ea5eac18f202d2bee2c4848f25a12bde2c284a095df2bbc57d8af72d3e045a57bc02f02922ffa577c02f028a2ffa4e9c32513a5) (ReplayFast.packedGroup 6 0x2cc2a2813eae532044b5a572790be5c2c4305725a28a1acc8c14e0d9c9238347d65723874e44a2a9bd5371c915b9642f885d0a8a5b9291cd2db074e151491c5721891e125c2c452a38c424a8aaafc3f52abd2db638080bf16d95c7e89a92bcae3b2f8c05d571ba022407c16b8f6eae33160409c5717ae2e21dc4378b60ae2f2d744368b58ae2b21dc4378c8aae272c5c43b886d18c15c4626e872eae1f160c95e570d8e0259c2b85c807113d5c260c68f2c8d2311e434843058f760c12b83c69d15dd27c619289f0964f0e64593570589e2170a998c7b326615c0e3d993e9a7d252b2b80d5550a090d5e2c1858506ad5bfea8e81d6adfb1c44812523d8662533c84583e8925724ac91e568f86521edcb4756fb8246223409f4051875a24ac0284beb97d62442763c6ad1d8d5be630786190ff55bd6a4a8efcade712fc05f56db8f662182683d1b50a8d33a6683886f10d632d264fc20105352d0e64f8b43005e05146744c9fa42a327c017814919d14cb6409932cadb31bd41d7885ca65b049c1d392db265a44a2b6bc25123452ea65d48bc48a4710cc29156c98d1a457a6a5cd4b0801288e51184e514515a866fa8f37035642daaf7c4d712a54d8eb50818d032254b28bcc57b06b53c4e8bc936303c63c4a9b1d3631e594b7e2eb92deaaf3078c7d8552d9b96078c6dd501d8a6a14dc31e4f899fb2086471f4bef8c6a57d25f5d52d17de51545f5901d031a3e225f5c18f17d554b67938f19035a06546d294551dd94db65f78f271e3206b46d24bef97de37940d08dd697df069c5f75363a2f2077c7874f139fa607748114efdaaf23bf4af7902c9dfb4d8c0ef8f189ddf0fcc1fa84b7017d106620c936d1dde077c0f68efc9ddf3c4c0f38eeea6db10649b681ef2a59464e15a9192ad830204b5dc9172b0e21029a4c32d26913ac60408eb0a42f164c90b56a7ab021a3442056a1ad423d940ee8f6ead4307a40f18f62a93b1bdc05f949cad37084c7b254838102520ab4cc88d227924de26c8936ad23154c2d6568b88e64fbab3fd3690cd54ac62e992b0acfb577c46b51f38dfe1ef4b384c63872a318a4ffc9ff23e527464e895beacef07f4aa8c10f01ea53fa88cc01d002a037caa84105a232582415786370209599e27487328edf203c3b78860acc706eca1d4ba99786190c5d455dfaac6577ab2fc2c729fe04b400e9508abbf0cacaa6809323fe07f416394ff003a037caef565b828a2e02898c0a92261593e27484df175d04160c281870f7e04129afc4e926bd58ee0a28aea95b3051456c560fac1e2ef49e496b8ac1f4f24b5c8bbf10ca2eea80bc5d30bba4e827e6c58310aa12fa790cf21034e06b47884f21a02e068c7904fcb8af221625e4c80710f22102213c0f702190c4eb07831286fb109c5e48fcb06fa0e0c58e4fcbacb62c3a7e3cfcb1f9a1f1c7e3532d8a7a4cb294ac5650f66220494a562f97b6380e9378e02a4e315a41979270ac5b093c02a84b32c4951063839440a5971c1c9655625810e02e2b0bc8610e8a216ab09c4b30a05581e2fd81ab220151be33d821f037934062e9946e8f17335c1fc8d008eef1e2c3bb56018d9253d260ccc19182e30c44398c32abff156c20855fb85721ddaaf8d5cf182e30c4aeec86d186952460ab93212921270602e89c0abb716847014c19abb6306443a8c36abb721c443b8c1aab9f59f4437887718714e7605f939d0e05572e1028419026556ee407881116da4e82adcd4451ce1567e1be8b04ab3b189c74e54e3a9c619b2ac1d0992b06419aac2c15502ae096a495c80f102224ac9d0558386823f72501c6270bf6280aa97d52f1b5955d634c8cbaaabf0fcc05f93990de612fa2e7c5cf10491486af885210ebd556e00e80152aa3043caee810a8a4318343058520aa93005403a55478bea19cc32694730db954f602786270426280aa97d52f1f2154ee10e82251f2954de7b7822b205154be0d58ee0a9db1a64a7694deaa530e8c9234e798c0239e435252bf84965aba6bfc2472d5d05d610a81749ae7114495f4d339a6635fc28c8d72aa4b34ec0d28d62a9f70664a7d51558a1a14ec29996252c0e010423446058c0a4552a8fc2f104a251120bac62902e950961079424aa0758fc32755018e0a5672089c53f0a66044aa7dc6272d1953d60209624a9df17ec0c986270c9d53ae39f9388a9d30854b0953258c5e4c92a73c8e729cb236cb7454e38c1a118a9a6c43526994c4e2c09312a64b144428786092649538601e805928c1536610288d6a97f1cec33f8702a96b15fcaff54a58eb612daa40c04d00dd517601e850f0a2601f4a8054518a661622a07c191280f18a4a0f961b0dbd4ffe3108033035610dc7bb4d778eb614226b8cd71086a35da665c4e509d2332a9d2c50d2ae94e66010802701694ab60a18b44a42f153490b522189c213a46644eeb8a82215c25b4dfd89b637f2704ccef10d23282531d5f30761297e64d83f919712976019815f14b751c40374a538c524882528c7bf07610d360b18edb213d0d2e1a6834a949f10bc6a849f393e6413c38d905493e71c24387904c929b027c956459b97c64c0a205c40b13e5158e3c0894c881702fc9ac80bf13e6102c52884ed0b36158c2de440b93e648144f98a5d017e298c52d8a5f0b3e3baca2e8a530816293a52dc8eb13e5293621a8e0893e7))) (q (ReplayFast.packedGroup 6 0x2c02a46cc5104e6317a3cbcca104e632f2140d20b0f2e0a049aa966e85031e5c2e482808f2f52e43cb4ac18b564a2a3cbcb4516462d6c59987971b162c541b88ac1167a136c85794a9291a40b2a54c75915ca192485b4ac19666362c84c8ac1205a0a145724ac196b62ccc58a830f0dea28345078265052208fc1eb8af5248224c45a689bd12a229dc5ae4797968a2c8c5998b0506e6426456086f314c6160c2c389a7241e4c5c3cb8b3ca91b031c0668e712a2237d29f0c0d3018e03348578e711bea015403e93e0a47b0c941f4829524794f26b0c80aea47b47fc5b4803d0ace0bcc04c43438686227405283432baa557caea85c90ad20cc491e948d02a64ccc51447978f2e2d4a1a1d20b068547e61cc83e6868702941a19541295216ac62591f92d4e09cc9e48fdca95355042d58c4b2ad256ba1a1c34301492b065828b4d017655d2414cae5162a2c14a1c927e868727c441494ed068627c45608c5f06fe42641cc92751ce254cca918c0f2e0e4292560c9f104e631441bf9099073247fc93a95e11ce10d0e4f8882929da0464a548ced1a1e2b045618c5f06fe42641cc9677186655fc1a1829517f952a62b389f1105253b41398c5106fe42641cc832b2aa259dca6083e922f64664a54570799da340c1fc8cd8acef02ec738927582624264063809f05d240b2414cb5d141e28345918b45162a165c40296dd16b62d745138b531052153c4f1897524ea2b92abac0a31ce153b663c827319090a1e6758279184502f65ac82791609029605e920501490a061be83b12131029605e8e33014a02f440385ab108220fc3bc8611050e4bc442e95f306de52e45998b5916b62bd458a828117ae45642a78b52850f0a1ca5cd10b279709ccbc24287900e16ac42086b3107e18443bc8b33141e28345ac8b5b2306216c1b7828715c947e6b5380f31fb9029605e94ed2972550440391f90b56210405295811fba03cc13993c9aebe2fca079cc852e9230ca052c8070b5621049e593290c224f241b7922f2a8247e404786b3014a2aa48c18c2319d635b4bc09783013e159c94289c11ce1029640385ab10821acc30882731a1632145608c5f18660464b9280f3014a33e437e8bdaa9db02f4aa0880723f22d642d5884129da55a65828b2315ea5604ab454eda3f255d205ed4ed017a482c5ac93e92aeb577c81683e704f20e6458240bda9da482caba89f12cee09cc6858c851a1e317c9bc837f13ba426405e83992d56027c619567793e24fa467597810ace0cacb3b83e8aaeb4fa419895df07d153b6aba920b16ba5c1c85e978716b62d145ac8b2316660a2c27094ed0c8a2b92abad20b2f0a09cc8859787217a050caba8cbeaf0f15a4b815785828632829f4c6d117f642f22b0c7b30ac24fa2bc1c50519c6135485757818a12332427390aeaeff2cb434c8b38aefb40b40668df4aef70814a6297799a32229abb9d07b1e6e4ccc0d38edf1be95c1e5ac869916892fee5fd8d0d2e0e33baabad57519412feebb98bfb0d322fcabbbc5d70bca1b32bbacc6d18e61e0463a484383b6449c421958708315dce34d869f19d537060cb8eec8f83175c6e043078f820c1abb8c69f12a55dbe13c827117755db610d8facaed733ac13b8c22aed3063479b5767813e02844b05471806601bca3887b0aecb0ac48d657638cf60134314821f2ec324b40bb575f984606dc63c575da88e0614a2287bd02725d6e2c38858a05f00e481757598f964092babc64900da06d2baac87310d23432172c17105c95d4e13a8b82a2b30c3c8ac95ecaea3181c0b24ec79d8e1282b54c7af061e0c0a72ec0451cb90c0e2ca8302a9170caca4551bf8c5246faa78ceef29e126d640b89b4a88317d4a20543d8e2250f2745c53f1d15581e0cf96a8a6e74afc9b9534587e64d12998c885266127fe43e89fe8f6300ccb0347778f621dda747c0351d1d3e9e4428fa6a3e301148f846e989e61ba2569c24315a5102643284089cab5bc472a4d59811e3562804c03d201145262e991489d571d1c7554ec988e63b22181c8690605387601b8e1ca06f067c81b4d838082360a728c5fb1ca150f6112943c810b161404248838986220a4b2c15712c94b2e31092caa59f1f0496747838f0611a2967c5410f764b3aba7c4a50456501ab7dc7b92b2130ae1d7920c969f30ac58480a3169d0d7695b835c875303ec1d496faae9b12c42a353458bb217ac9a24fe99fd25d2e3a991c6ab770fcc1fa96f2a41b56ec9065749836e2ff272dd0771f8a089472d49b1888a01d2455c8ab136155ce0e19572a9e753ccba3cb6d2ce154a61428bbe8ae30a2c2b8435d824e0e8c1ae9528ae8b1d1c857488f911e2db26dbd13f1b6d5d0e9f295ca99e35d0c43b886f19e15d0e675886d19dd54fe58b953f18615d066118c5102e22eb2b88c6992e215cfe641886d190d09660aa815704b15cf64e186ccae7715e42de479787f242922d7c5af0f2d50368da940ca68b52741fa9345017d5ce6142827517015cde8538f2d03263e3ab9ac07d04b93d362a381bb1e994ace9598732a25b049c1d1912cae670c3458b57318c1a19a2b02c6f324811b1e5ad886f16c51ad636386b4aae75814ab9572fa7363e62b96d099077a41eab95d2db2e461ef48a356998f7e204c1d096169c6f1efc1d68e3693df0ebc09f8123017e5a6209fc3af13de) (q (ReplayFast.packedGroup 6 0x2a22476c5ab11d929560ed919691db2284b60462da05a37d42d9862d174e40b46fa88ed08523b9c517d0bd216e17d4816871f008601f404c81f71fba19e44ae8f9914ca43043af94230c42083c282898f0946403a4aec2090c4e193c4b996e691db40b48dd8df491732574284462da05a37d485e8ba7205a37d477385b31bea18b421491f1214a00d4021807d29d6430438688b91f3218d48d1898707ea02fc5aa8a2e91730134a74806f91da22e4037498782a6017c1a18bee8c5b3b9c307804302a601f4284850129d6026438284a3218219cc3168f990c6a017c5f7866b2dae03fc9ea8323005a5cb4510462da9d2586c8df407b9bea42f40528f370c0218b481681a303d62a7c47189731b0e10a40618e7100f642dc38f942329de295203dcba703d6068c54f8429018639c446c918f0b6635ac6b784c123e242946a883ff0b1e1204a55897729d6430438690d91d1e3f74a12820f00f64c044c34e8f83d6068c54f80c31ce223648cf94e91d2e3e626c3cdf5014a18b42d98d871d1e40b48ddc5090a0215bc773c0c31ce13a3e0528f37205a068c85e81eb153e361c46c8971233e16cc28485010e0a1cfc25190c129d23e647478fdd041e1b82747c0c31d2e39c26c3d02d174f0344857462d9e6e37d485e8d6d0c5a076c0f28fdd01022e9cb508191034e3e6483d8635046251eca3e8115030a0bbc9134ba7a17a3cdc31681e51fba02040ed93dd218218046fa85b3174e10a46c390af2b2a011476190a51d1e42dc70e94209d1f565402290a5085202049ee90c10eb21414251829b0ce6081c11a82311ce23e64a07941f1dce239a6c3c1e51fba076c2608d87018a39c26c3c08127ba440c11a868f25120b0a5d3d0bd0c0216cc5d390af2b2a14240228ec3214a38748dd4ba781024f7486090bd09821c2c6c38e8f214a479c3ae8ba69d1f361c85e8483174118b679b86011bea16cc74790af17162a7c8f588d911c647c4022897112e642dcaca8fdd287e10a4a1090c126ee18b2a1fc679215e16cc28485010e0a1d1c25190c10c421b6a5c5cf371bea35b4b508191034e1d647cc907b0a0a14248e786352dda3a2c20d854705ee56fc11e8239171550863839420a3d7429485785b31bea18040b188e312e646ec28484290a0a106ca65816311c222e401994811f32473c31651bb8e0a1d643a390b7218210d4a104e8f9e6e37d46b684c11d1e429402291eb2d4206440d391e70c1a114c2218f9920f6545431a8e8b23761f9417b86672b7e5464148949ea3d701143008df5153e238c45884df09d256548f586a49d1f3cdc3008df500662fa47474829841a08244148e70a7d318540ff9474a7c31ce49c453cba6ee3b7c7388f992777064c940ca1911b2058a93fc1f52bb24b549dd958129fa123293ac42f07f948f601f8a34a45318bc94051eb8cf23f728acc61325d1361e21b8431216e479c8524c7d8d9e1a1477e4c799bea3cdcb5081910c1247ac7cc4c23832642da52cc7e500c5029690580a494ab4304414c2551f311e5e6b68a8901020452316c0c11ce10e2e7cc8673280d0a1e6248c1702e22e6205ec4290a01029605284d10179014e316805302ed02f605280bd050e4f848164287a66a5a641c5879714660a5c52a93cb22165334379944901763e64738821d050d0e2e91e8a59105249d473893992c8e51147cc974104e60e2c0578171291920a641483892d2d20a65728b15105205c46fa8f99018256e252ccb0518460ba413983e5066230ca4dfc4b3137d29565728b051ada2c540b88f99289256fc29b9680817b029452a9069017915c62b88cbb05122e6205ec0bd14b240b460fd5eb197609e460b4797a132307c0b395e317a61e5a60fcb0516660ddc0b38b1494b302f414f4a33960a050c60b428783e63f7205eca33205a0fa405e828706624f2413982891a1529566b692d527d128ce090922910260e3ca1f93e88efb0ebc37a96e4814b482c052428183b60262052c2810e0a02943be83931b160eb45338a4121321bcc5198fdd14b2307c857937714a9307e60f837318f2132463e4c1f984613244b04a59982e3284655820b09925d14816477d814a0de4052828121b649fc3be8a55ae7240b23bed311183e1df428090af019e215ea878df48efb10a460f90db24fe4c4408d8d6d2552483c2b3836f0efa215ca22899d13e9215e42b8d87273d1df613287051846296452a8c0b185e309c26490af26ee1d4c3ac90c1217a42dc2fa86730c421b744d5899322e2192c3be854f22b1307e37994a902364aa407b920f262e429460f899d2eba27d260fcc23183e0fe461754c18de63f3442c527fa622312460b944524fe2e62a5cc7bd031552a64d38a018aee48424afc1db054110262af9704850302949098280868703fc01642818502029486d811b14020d0c2048cba8fb30c3c77b8d0a881357ac20443438236280486d8d6d01ee1f641a185690f664a14284895e8687436c08d8a010fb20d0c4afc4e1215d1f66650976b08110d0e07b92a9075a1f6408d920f2622280486d8d6d098214249c484b1095e159c942895f0f521ef42d5818b29520d0c61154a99f32430410a8409853e40b21a1cc171866302c61a8c2f061e1022140c505215e0a0467584c919ed0a0628290af09c25e0a052c0a506860a02609d4a9013e304aa54cb2f0146) (ReplayFast.packedGroup 6 0xc639f9228801f0294007804b006201bc9f48f3680df35b40188201009600f404c8625216e020c03e811f2b2a3f74037867d0e76562c2d591ee8cfb17ec8578e71003635b48608711094a089488e89ab132619f40d4819300ea41ec7cc8567020e2bc233ec6210c9e10a417946258e9a18246ac406f80620804025803d013201f473880832b2a3f742d98d6d0ea601ec312806f2b16141485b8da92aaa429476f803b1f32189ca7388ce80634a4401841bd894602f2018c04b037a42bc816803d0062026403e848b819639c2018c04b037a42bc79b902d007a076c0fd8fdd006242dc39581a50cfa10a424590a507e2184c7928b5512b23e625aac1a5041224fa4acc15500b24c7a49fc5fb0c4e53bc4c78991233e236c0bb86e38002440233ec1a51b8e4294217848a806307ec7ee81db1ada4f8c852803121821cd4466844b08be593c0d093d120f617de3f285f6806335b401884290896117c24581a1031a41ec7cc96f10bef041c2a3448b89be3542018c03d07fe063401843ffa6ca23648c791d12a2239c20decf37205a00f434985b3098212a485b81a507fe55f404c8fdd1dfa01dc03e85f71ce24304106873925e214243688da9085206f21ffc5b3095242dc0d284c10d26076c0fd8fdd0bee430439c93890a1239c42148451041a01e40ded0a526ca0ffc6a888d90b1a52ac8c78979037a254433e848a8bef12a485b85fb034a17dc2148451284642944c888db26c917de10784a9216e1c4c0d285011b8e128c852911d12b24d92254c74b0951012e948804a88e31294a03406f84021d4c6ac809880973cdc23890b70bf65a8403790af1bea012c1008d6d2d9a5b2c2fb8465008a184c4a28f2525a21074340926f0da517de21b85b3119a4564910873b214a4304310864f132224ec26f88d288e301bc857804b040235b43a686091ab2233404c80450ace4dac231406f9e6e012c2d9875317161424037850483734ee49d8406f9bea00cc214841b1ada49fcac5806f216e06e43088da921864294761838badd62f9c2fb41b9840235b46ac8099008a4e3c537406f84021824a0481b921825b1c8e78f9913ea0134037942c80974a446fa902d174e37d48168f37034600cc2d9804b216e17ec1c5842902ca17ec0d188e312e6030ca118e7127c243021c5cf370bf637d481681a30a121ce48609159214a5b3ca11898f1322467c46d81630186076c77e8e710dc653a47cc404b9e6e40b4304874b0096076c63e404ba3e2429430385b30e96142421484c103461a4c9fd83ff1aa223642c694ab233e463c4bc80c312a239c424593e108e24304a1294e91fba3e641239494801f0294007803d00960e2c0fe8317013245ec86182f3214a10a4761851911730d9c01c893e871742f46b68f37071622e485b81a9032641ec7cc810700b20424578c3212a3122e62d98f370c4a42bc01e95951fba079430093e3214a00ec24188b908524d4a45cd3e3214a120c01e95951fba19e446695110e0a1d0473886a528964302312c03d1ada01ec85b81a903261892316c2f70a8d0e2e85e803d2b2a3f740f286010b660e2c85788b9216e1c7431684292c9e1d7476f8f9929de264446d81608c5b42dc85790bd007a56547ee8679119a1d74a888edf0c5a39c21c5c03d2b2a3f740f286010cf201ec85b838b0852114485293cb02c64304517c8e312e650821c5c07b216e00f4aca8fdd0a121d1c86086212a2201d473880591d3a3e6203dc7590951012e00790bd014a16cc816804b00f60e2c4a1c0d3215d20a61fe80391d850e2e01e8d6d096a3f741c590b7033206bc312cf9920f60164311c10700ea112422d9184871719e422e80d90a121404a8880590e0a1cfc2518e711f3243044e48e77237d01ee2d9807b215e00f425a8fdd0c4642bc81690bd27c64294b2784830ec620a42698b7d0dee2eaa03dd02d007a12d4544807b0852117451780c71ce101ee01e84b51fba40b485e85090a02128c91e8e710716272485b875f11ee1bbc37b919500f50e2e382947701b21cfc0fb8059218227d41c5404ba05a003c79b804b034206940c6907b216e3e64190945481b300f4a30404ba17a40b479b800f014a012c06c90bd1e6e40b40f5804b085242bc2e590a527c6188e3b3964e8b97120c6a840d9885207ac3008d6b1ade1304228845d214a42dc01d816307fe1c7c46f88e30a9652ac46488b112e625dc32786530b96188c31286a312d2471406c80e4809742f48168f3703d6012c85788b90ece233626f8cca91734f8c852848309ca3542025c5b30a12140485e803d205a3cdc251804b0ebe1bbc37b88b9119a303c85248cd9ce242dc85e902d1e6e07ac0b188d9233e01eea7d943b1f31012e38281eb27c61cfc85290c102c619cc46c8971237e00c6aae8f98801f37d403d8043006207f48cc90b7119a067c0d9831722f610b47cc907b218642942e9916f057e0fb401a8e871fba419c7618e71029e01e406e85f70096003a466cdf5217a466485b81fd0086565404c8fdd00fa39c446b88cd1f32087478290a50c36010c7928af0919b07f40218099003610b42e98189030e08e411e958e8c5b56747cc40ed818a42ba018c07b1bea0294816862d036206b485b907b0c1e0afc1628ec320ce430c71a803101ba429428c80ed00da23344a183668c5b010c31681db2afa)))) (q (q (ReplayFast.packedGroup 6 0x11fc6b68f370c0207947ee80ed1f3206441ff90b70e0e02940f8c49503e242bcba78e7087ff43040c890bd02ee07947ee80330c02076c1ff8e211ce10ffe0ab804b001e35b411a910324a217742f285e703e20a6c3ac85a91d8d07c611a808103e103b685e81771e6e07947ee80810c0237d40ed90c10096003c23f8d6d046203b485b96a103e202966fa80a5214903b60bb81db217a07947ee8081009608c40ea85e70bba17540ab8d6d239e51e47388981030e276c03291dd0eb203b20f8c49b022905de86090bd0ce6012c007847f02ee42dc31087072882266c4cf918f12e246041ff85291bea17147cc81f11fba27d48e8946f0dbe39c403b84a300aa3a049cf41f183e2186430d90c3105242922e2c03f1ada45bc02c8fdd23a239c4743823b00ea50e407d8567037514a61ff90c1001e11fca20899f2302234c852804b03fa45ea1ffd0c1001e11fca20899f22ee266c8c7919f00963cdc3d88df507fe3f748e88e7109163e640c98006891708ec02a939f2c6e54421ffc00f08fe51044cf91771e6e0ffc7cc81931db600dc76143ff9e6e1ec46fa804b04620024198c1f3268105de025919902ed0aee83382ab0ed64d0a0bbd0bd2182012c00781771bea3cdc300867308fe35b415d8fdd06623e6431483ff1ce2474474e88fb266622c408485fd0d4a42bc382843d81b257243f289e087ff180402a951101b210a422b90af214a17f401d88a307f90cc68e794e11ce242bc8e891690bf90aee79b86010ce611fc6b681f30102235c2d48115040e08d41188e711f324ccc31481bf215e1c2c2fe84a5201e266a0dfc7592b920cc4a3641779e6e1804860804b05763f740df8f9913ea01340c88629148605da0dfc0330c02473c0df8e708577012c0f982bb1f32064446b42bb8102012c0f9800f0462235c0e89479034e41ec17882ef26b5036e0ed842c8097036c948804a82e7263c4c8919f127605dc00083fc81b705cc06d90af009640b40078f37057642dc39583ff03b63bf415393f7093a52547cc8e71214a081c2178e5087ff3cdc81682bb216e069406d90af0096003c23f83fe85773cdc02581730cfe036c0078d6d0c1218bc39a82bb03b63bf495d93f70926127c48b8157069620349ce883f225e12e488b83f30b410aee007977d009605cc81682bb1f32063423f849d214a35442148d1485771cd431786090cfe055468a943b04aa44bc33e417381b642bc025977d001e3bbc0b981db057600fc9e142bb83b64304816847f1ada3cdc77e849d214a00ec30382bb216e069421783fd2c7e508a15dc49f0926245c1a5868502ae5254040803d093a182415d826100aa04ac88388f5101a20543198de11d925bba15dc60902ae525402c94551d2e0aea0b9c04b2522036c857804b205a003c23f8f3702e642dc0d283ff893a293c85241739e6e036c857902d02e6122a15dc03d122e04ac15d4173a05a4304025977d001e11fc0b98f99031a127421e90a51fba354421483fe887b07ec46b417381b63bbc025977d001e35b4a2a863502aa182401e807d2a22276c225845f23ba151c35687bb2cad036e312804b8a5242bc85e804b216e17d4816871f01b65df4007847f02e610f47cc81990c4e17140ed8a8927ee39c4a7d88ef12e6193c217862ba2f642922e2c0cb0b8a39c47ee847183ee4fda21ed0bd205a095431b8e71287609247ee8a89087905ce02585290ece42bc81690bd216e1c7c06d977d001e4304339817303b62a24040862b1f32066410a84711ce216a43cb824b07ce0faa315ceef007e054c02c802d085a174c07f818882e742f486086730a523bbc02590af205a42dc38f977d01b600fc0a9800f08fe05cca20807d00aa266c01689710c563e640cc91bf099e4b2a315c055007e35b403a96370ace03d405b97652a3114a602580db2efa003c85e90b70bea40b438f803f08fe35b424b8495091e4294294862b03b62a2404082a727ee4f5c3458f991ce209340eb819929f654f409088e715f624ec40a83510d520b14861882985563b0a354d0991f32419c16e815320f60c04a198b170c325272315c5f5205a1c7c23f862b1f32066431385c51fba07dc46b462b807e35b402c946500ea11245584529a14a42f485b85f5205a1c7c860875f0ce618ac7cc81990d52076c544879711da20a416290c307d614a4196916290530204860902d1f32085485b81991ada41ec4148e7104c254f4a03834b0f8650cc25181d72b36368c9d44829a05a092c1f4972d17351aa610a86210ce61c7ca208677933619d64b886dc8c5700fc85e902d00b201d4214862b03b647f41f5462b8bea51044cf91811051012ebbe80db009651da018c45d0061171633c820926a25b9a06dd02d01b6250a2b9c42900e910f633c916b13910b7eb1b96ee82e7122c85740dba17a40b479b81eb0c025df4007847f1ad635bc24a90a5007605cc85b871f034a3b6c6a588df11c6232445889730b8a1aa4352864d0b2a19d433b928d13ba279c2b9896716ee036c07241739e6e00ec85e902d03d6180431f94e11f32063476d8d511a962364471854d233e22c435390c129b213040348d6b1ade0204b168e710426013cb46805302e618ac21e894712d20b8416f90992642419a33ec2532739189624c800e814b5b3c469963f284101bea748629042a24b2025c097001d) (q (ReplayFast.packedGroup 6 0x56dc810406f8cea23fa025c00f2b9602040a7876300960b540379023204e3524814870b0ce623b431281150b3e18ae2da8bfa80df003c0a7804b05aa04cc29486a900de17f606890a885ab076c16a90231e12409c814870b153e19cc300862911b2238c4b888b10bfa132436d42d585aa034485542d5a9d2239c46d80d11e5a2a7c854404b801e053cae582d51ede408c040804b0bef031472442d5829e0b542e8c0d10186399a16ac00f029e572c052817781a23e3a0a7c00f029e03347849027205200cc30081770bee18aa0bbd0290c52409c33991f120420fb47848601006605bc0a695cb03b605dc1a68a532022236446f82d105aa5c6c2e888c9200a1da41a28ea7057a1dee06b80e48d5342e40f58f328c57388472445f7a04e40a433987092b9655f42fb86258c52081c496942c8bef51f4b91953282ef47c40ed80cd1e124084813902900660d3430083ed0e1219cc46f88e3131a436446488b10ed220640bb860b0fda1e9c28a80ef1d4d01be339806e88031004770414f801e053c06685c581823922294c7230e2e42e2245c5d52252075a215ce4903d639aa200cf6f03d63e4a156ce651c9239b473181f182c6468410b4177a04e40a48158673103a1a8a0aec81d1cdd053eae58e97019a3dba0a5c0c31c550296040804b848e5a1c8ec400f82964a44052804b02961cec0078d6d1e6e053cbb9815d1bea3b7c7cc8193216e182450a8d1527a2117c2fb415d9e6e19fc39d806903225a8463c8f990c5e473c89792fe829f052c052804b001e053c6fa815d1fba3b7c7cc8f37040205dc73882ad216e189c0f896a3119d0ab639d946b2576550414d417784021cec121829a829f053c06790ae82bb052c052804b046e52520a7c62502970294025800f217a052c85b85f508fe0aec7ee814f0cf205dc79b81fd08020c5c8bd90c3214a0fb41568df51dbe3e64313815c855b45ec852819f0366234c7cc907b12724cbc15f82d91d86419cac182ac880305dc79b81fd05763f742fa847f080237d476f8f9922f6189c852842b052e0a6c3828747215e10bc8188e712d3e5782215c1fd22f6429418b90c31dbe3e6415d8fdd200e39c446788e7127620a2200c1771e6e07f423f84011f3210ac8579607132224ec469862a88570aec7ee847f092a42949a6821d1ce20406121874709662b4c14e939f020245b2200c23d04aa39c40629745053505de15d8fdd0cf211fc0f281771bea3b7c7cc81931dbe3e6431382bb1fba079433c85f51d3a39c41218055273e12cc857871d05c71a94a0e899e82ef17d423f87b111c2238c8d288b111a61a94852871d092a42ba0a5c0a50096003c0a58f990c5e1d0485e91991e6e0aec7ee867903ca0b8cbb981911bea10ac738899911ee100401d8176887b042421e442b8e82090c02a95112bc21e1c06c939f08ae4a9c239857b09410b8e8cc8f3705763f740f2862f0e820b8c7388a1911b22a7c0b18df50803429422b973085c71d04121967d053d0aee11b868b0661052e052804b0e82003c11e8097053503b6a8188d2814b029494880a52182003c79b80ed216e052c7cc8499093a07c485790a5234a1c44217899729dd07c62fd847f0932127485790a5007649d20a5d0c101da42dc3108f370bf60294025800f08fe052c7ee8499093a42bc8528711007610bc1fe8939234a25c44cb943d0c9e39c424596a0829707c405240ed9e6e03b405290c10096003c23f874d0c120b8c7cc814b13ea126424e849f215e42942008df5142a4a0c0df829b2666401c73884a50b820aea200c6070076064402684312d4a50621ffc80d0242441a171c6090e9a35b48e786351ce2126485780c51bea2854a2a80fb23b90aee5d984e9176107c60258231292906fe14d82a1200e0f64131414b809602943a680ed001e35b4342814b1bc105de8bb91b282973b3c48b40ed814a080402540a5a182012c007847f217a19cc0bb81db014a03b47ee814f03ca3cdc0219199062e054c7a99475216e430c8bd85d30be6188485283ed029606fc0ae8f98837f42f486090b70e0e0164245943b00ea062473882392c6e0c8493480fb20f6446ca19926319f9052e85283ed217a430485b8707107a430c23f81bf1f3227d40a58049009e01d47389637200e4e7a0dfc05900ea062493488c524c6458a076c1db217a19cc23f80ed28ee51d48b7917b216e17542f986191f3242943109103218605341f68e71009e08ac0a5815d833a41ec15f82bb1d85052e0a687070c4219cca0c8dcd11ce26144b6877b0d4103b60ed90bd0ce635b479b8601010216a408a8235046239c47cc814b216e1c1c0c981f101da42920a5cf370b52076c0408d6d022a08c47cc8629046a39c402782332132081c300867308fe35ac6b783ff02ba4ccc0df8109020e42bc9b4870b094a1b7c4d589a9232a46044c2817b0d420b8417182dd0296429472687ed1c59052e0a583ed08020ff44b6854d0efe10ac401876c87ff180433980ed214a07c424a870b215d03b601d8e20814b05dc0ed90c1217a19cc025800f08fe37d407683ff1fba053c8cc90b70bea18848bd90a52d9e029401a896f03660c5c83d90c3057e1dac83343ff9bea42f4339804b001e11fc8b78f9907fe42dc2fa8707033e02940f8cd6d03e10ffe8cc804a81db37d40bb81db218242f4339804b001e) (ReplayFast.packedGroup 6 0x53c77087cd0c5201bc281414f829e3cb2000c00f00a61db400082192156032c7364219801e014c3b680010a52086415680d312d23e3c314848a843300043b185292b960864156d0a9019639aa10cc2ad27c6034c10c45cb984a132426d8c292256308210cd0a71cce188410c848b8cea3b6c01b8eb8855b00f4156848b0b960864734842b1cc9172e5c182450dc6235a245d0a72136399c3108163043219d2156c0590c6a01d4a1d912b262209145d98ae701420ab2000c7630a52572c0408055000242e4855848b1f2a172c85093e321661f14214893f040e575c05c92890aee4cb468c47c5807a303a2e5c4830b9613949058cea891742ac0a7c2470915000601e95cb0ec614a43e2814f27c61f3400090b11f2624fc2148c0e8f9b085410bc0d31f1d000633993e3128e015404086751db6000401b8eb90a06092c3e680b709461b7c4d58971232a23fca0c82171f151f3605991671d223aec214893e8a07140c612414f829e07c606990a8829f053c3e68f8d213608540f8824b0a0745f428147cd82c6120c4708f8e8f8b3bbcae580810efe055c01e8055005a1a9e35392a88edb014c0258deb0eda032c6c2476d8096003c29480531bde37c40528dad0ec6572c1238deb091745f424546a7924e46b2281c4df1861122eb27976f170510ae21785ca814b180431482150cea0582029c00f014a229c00780a50a52012c353842b1b2e014c28142e18c5224b4a0f4053ab9602040ed8d3b119e081c79884951e5617fc1f686731a7a34e424b848f08fe092c16a93c51dc2122c0a686290dba3cbc4d589a92a8e46548b889850f9a1f143e3817500a61a8416e82e110361db2215c1db092e123c24a85292b9602040ab81eb1aca37bc84f803d0076181c49d88290802016489c8afb1026561a200c42b1c42100249dd5cb0102076c0f58d65092a427c24b848f08fe0b54200848b21620ff4354c4292a210ff6303803b07fa58fca7746a7801e228c052414f829e266c4cf919f22ee058c76d8f8d00020854a0c40a5814a1a9c0638e6c8d4f003c02580a51be2572c3548f330a521a9c7ca893b1c5210a422e8451216642844a194ee9277012c05286251be10296007804b2b960294465c1332afa00f41b5cd9703d637ba052c0a506d6140e0638e2a86d7029479886730096365c0ed800f0a52572c1b586a71dc218a410a893b00df092c794806f042d0dae02580a50c4a365a052c1db001e14a402595cb014a0dac3af8503120225a44a38675119525a610a82191c71232e0b18c051196114498b93b70a11251e31086291f21140eae581db06d6140c480c0c71cd5140e04981db0a06081c12286e302c6232c6918c048dc7236c33a89010c42085c84845038c02076c2818edb006e2e0c10c8e1e8a0719cc46c88e312e225cc5c182191cd21884a1184290a06128c36d436ba3e20dac37189471cd6427c4acd41f2336058a4a3c2150c5247c433a88d782c6232e0638e648dc73e3471c81630432236c48083d505190dae8f894e11bd236140b1821911b6240410b828d1bce0f4c122947b1bbd02960ed800f0a52012cae580a51bde232c46b8f93042a24ec1259093042e240c47f9177232a25c4a0c836b0dc524ee02a80930102055caeb840b005a048c908839b0b3e487a46bc1db2b9602043bf94e1216217ec908859f0a123af42148451006e508c1a6d3970699232e0258def0c4b015406c875e814b003cae5804b0126076c2948673014a1a9c3128207049607c41fb88cb0c5219d476d80012ec11896ae585290d4e180404981db0c4a167c28484291276235c7c888cb2846250e9cb8162927747c422e8eb71b5a0d34470c629042a19d2312d5cb0a521a9c04986251196235e10a8b8291973e346918dac8c4b19ccae581570c4a076c040816311b225c48f48dad2bae046c996977a8d4f0204123877f00be48442bc968729722162312d45d1a25029600785290096572c3af80a50c4907c60f886290cea058c76d908d0002085c46594188ceb19cc33a88d883e33e340f88f8a8c4b47c433981db1d6e0d3446c897123d236b4245c45d2a210296052875e8097003c025848b0d4e11fc78490272052408c38586731006076c6a495cb010217dc31288cf8b520452312d0270ce6572c12386251edd17de2fb9022914f1aa4451c09702651a9e24586a701a3034479646a78916003c0258097026607ac2fe448b819a003c025848f092e40a423f8f09204e19cc38488030d4e39243008033091638847b7448b801e012c2478497019a11fc7849027205219cc38488030d4e20a42454815848a0d2ca3e448b88fe3c2481390290ce61c2440181db1a92572c0408115048a122c40a482987e65bca40ac115048a055c90646a783b6409c38486731a92572c04082d50d4e3dba401c60127f22a7a3cbd17702c91a9e312811485ab35fc9fe877f024e229a0a7c6010d4d012e007804b05aa1e5c784902720524094019860110061884a108ea1085210d40a7902a900753944c847978266572c35487971006052a207c429081d200e7988f2f0bea55f40228f2b086a508c4c7919f29d2453c20047978266572c0f590b10bf607acabe80451d7a427c21a8e1d28451dfe12390d085ab003c02581db019a3c248139029204a27cc30090d9153e2074471902b12e650842148435029f))) (q (q (ReplayFast.packedGroup 6 0x2fb4777860f02a619b433392a10bba436c9d083992bae012c58347c59dde1f1495e87b30afe59e43e6c0750ad227823e2c66d08be170c2e5d6bf050a01720aecbc3173621a45e0405d909632ea029c0530002003c0ae805d0b9637b40cc8dac8b9706c40cb8f9080bb003c000805302ba010c25a852902a6183c8cb808f0f8a0fc421992fd22fe114c28685250ec62c7c33392b70ca209c42c1928900ba09742e885cb02d9017602e80b68f8b1f146d68de9032a377c16282bf0c070d0c6f98d890c0637623e2c197035a3e4c7c68f81006a17fc16282bf1f2e3a447be86758a3220744d2415d808612d40ae825d0096482c9e691ff23e90f4e162883c82bb010c25a807d0132076c0ae80cd0a5236f46f78df11bda36b433a821f0bea19e431096e7116225cc1b488690c9905760ae81530c1e0b1471a91ff07a50f56bad812c87a720f429483d317862e6c434832f17810f4e41e876307aa0f4a3cbc2f7177a21bc5e243d397260f4c5cf415d808601f404c81db096a14a40ae80cd0ce91db627980bf2cad1b8e6b48d5f0a3234c233acdbd1be236b4104828d120623fc8ca862ba31e001a1e9ca2107a63d1c5ce43d390ce2e6427a84fd1b462e545c88883172d057629483d31bbe41dc7c097631f89014e0298001001e057416f44019cd6399470f8e6f1cb20f1640e8602868737bc40e8df282fb05f41a1415d808601f404c83c52a3e0a141f3852902ba1d7ca8f8153152a09c4b62816924190f160ae831d863a37b40d69072863b06c40d78dde82bb017c31a945b2dae563a029c001001e14a4029875f02ba0b7e0668c0482bb0574162951f107a2f0c16f83c507ce2e6a16fd097103a424a0aec3e917360f141e9827520e209445c140538086465c04780531dde261c2e88d85019605b2029d19703b6010c30784b502a618d474a852900a60b1441e82df17de012c0ae831d0c6a1fcc52c431da622482c17b81430d8d0bde4348875177d057614688ff231e10048ff8b9f0186057473542df8c6a3a2c17b8323270d014e8cb808f0c6a010c18e80532dae0b7c1e29070863b465c04780430c1e12d40a983d305be012c1e981db0a520a344818919011e18d41f4831c880336f46f789c91b090f8eb2d8ad4863b288418e87c30cd6116459242df8c6a5b5c4c383e3144108666518cc109be5a4c65d4053ac7a377a025cf89041e08347364001801e572c000804b1e1218ac02982191ede4f4c0c79025202210048118d490102025c46782df0c4b032472442df8102544412582de8803352404b8624843318ac0298401001d014e02586752046003c315805303b6409c81487090ce63c2400082191ede4f4c81293e3204200ec2418e788433003c315803d2b96020433a8eef00963524784800102ae016410c8075005a44e481285672a3603d40d4951905de404233ac62b0096000433a8f6f27a64094245c0d900aa122a33ac04b0c563524784800104320b5481281a9202118ae0258dcb001e012cae58f09000206447b781ab204a3a5c2e2404b800209f402546258102233c2d481070212123c06c845d00b601542a382610fca0d2cb7f4401ab96016401e815700ea58dc05f930e842f3cc43158f2c829f07ac858404b801e04cc04b80010096085c0a78ee127a63cbc2008e2b0916188e0658f2c8803015406c839f81a63cb20a7c00f0096085c69d80012b96086479781af1e3e0b54796814f0102091c46e877f00120e7c0ec4217801e0004ae581a5031a085c2008e391f22122c281c0cb1f1d122e06c845d00b6482c280842baada12fa200c00f2b96000410b81a1034a0864734952520e60b5406590a685ab016401e86228433003cae594550c6a50ec122958e842f06340d081a50102544410c8f9108ba085a10cce9711ba1dfc83982f12551052e6c280cb1bd501be0378d9703623cba037c1a5034637b2025c04b00de052c6cb406f809600040d18c0480970004006800f2b960204123877f11ba017c0c381030bba47040ec400d97ea068c0c68dac8003003c0258001204e40a46e58709001a076c029806f0ec6408c10c8e492c9212945d9421980de3bbc0ed8053007a352424595ca80df076c029803d204e40a478486011a92572c0408157092a123c24b88cf204200ec03788290802016440a913906d501be784803b040e076c81387090c0219cc6a495cb01020b547b786290dba1e5c4d54053807a55f4ae5400d8002003c0258dcb0266014c3b19023012e409c81487091e12003481293e32042120c5d7400da04e40a438486010c4210ac810806f13220034a10902b085256da037d02711b63b6c01b8ea680a7003c02580011b9600f481390290e1219cc784806f00a6392410c875f204a18046918e29204210a45178162843347c4a70902112b23dba037c60108fe12543528a3d2041014e02580011b9600f481390291e121804691902102c6238c4b980531c5210a422e94212049014e000804b0c4a372a000c04b001e572c0298eef000201bc10c86751a763cb4281814e8ceb086400795cb0096014c000806f1dde07ac6b282ad0a07076c01e848b8102055c02a85a9119e44e4125836ba252562210cc00f11460002037c36b11450006007804b2b9600040ed88ca8003014c3b1800f0a52572c0008f311e6619cc796806f029f032c715406f9e5a) (ReplayFast.packedGroup 6 0xc5630c8314931b1f1c40e8c3b014633fa2b7d0250ade26341f480af058a1f1c815498780a60004007867511c2409c1f4848b91ae183c245496d819e372a33ac0010dea014c0008675001d25a64378cf28ceb25b44c390250ece4f343798e2311d219d47d6898d1c92523c11080a3203e25a499787cf2021263612a950f131119d64748e23131a392405189690f9e1f1c33a9010931b0954b1689899ede067c6e549878e7e408c37980cf1b960324a878e4892db0c3478488a111d21bcc0b3944709a23dbc05d81931c924094064873f204525a667f8caf10de33e24acccc9199a219c667492782a6055cae5430dab961a2cba14053a79a014a10cc219031a066479742199dc206947c840538002003c029830d043110ceb8b8b34861b0c342d4929f061a025c04a80910866249c9c086fb03ae2264ae54433812e025418693d72b9610cc44cd197085a0cb43ce87f6886704cc141916512850c36905830d012e04cc8fc828300b90c3604b813327ae572c186882908650c3613587c484330c344758218855b0ab413896c4855b5d4c5cd4219801e0004029830d0f860ab4ae5815312b21c0437f86fb017e1414319868911321db41428cc3043242a440e90ac855b003c0008053061a1f0c0ab868b12b20924126824f0e021bfc9ce8505113259043b68285055a330c10c881d1f1e42b40c6964a92b32fb42b895cf04f209c43b642099fa608247c74943ab9e30c2186c05300020c34007492d83b6074a186c92d105210cc905805d116220a4138830d0f8924b690595cb0d1624b41f489430e461cb42198d651e6242a421e85051bde1c040d19743071e583a4a1c92d116209c48fc87c49277032c71c818d1c5524b62b8805d109721dc425490390ca32fa470d5cb0d1647ecba1430d87ce095c129830c91331c8c39690a89053183c3c444338e461ca485840538002003c02984330de602fc37686e70dea025c09993d70832235c31987f7065a202697c916504fa2de23fac61b12051e5e29292fc8867000437980bf00a6003c3cb87670866054c98d44338cc6197437386f52b964f940ab808127ae204c04984330fda1fac93547978f2e1cfc37980bf0f661bb437384ff8c6613fa3cbc6f3017e1bb437395cb02ae1e5c4a092948f2f1cfc44c8f7e8c67054c4a0461fa56e45322e8c1f727ad050695b8140899756c44544053a3fa014a18ac6f3017e054c18a83e888671bcc05f86ed0dce460ca48892a80a7003c00086f52416014a18ac2bf058a58aa186c0c71cd2066471c426fa3020d9a106c20d1c7e082471c420d841a5a6a0aec24d07cd052e2e8814a80a7388c029826f0f2d014e13883148003482c0ae800100a61ecc46b881a80a705741868053001e0004219883d0c32010c04b842c8867409c81487090ab60fa446b902522c219d20aec00f0002014c186815d239a409ca6e8433065a0fa4219d0290e124af42ff843309960b1493344ff8ad21fd2265d2bd0b061ecc814815313121ff430f853527e110ce2c181530c1e59e489a84330c6640849f884ff2046132c2418cea8edb2e6c5dd886f1785187e81287c302a6262421984ff1d4e4084811803909064a8a2ffca95159a21bc55f415d861a014c007800102ba4094905902720521c242ad85cb07a70f4c1f445cba2c2510c815455ba79a017602e892d1a1621bc688415d861a0574950866c82bb014c18680010c1e003c81486670c6a3dbc3189027232e07dc7d6821f02ba122e24582c51c6a40820aed02720521c2480883e90b96487c9e688a72e660572186c0010ebe235c3af830d00021d8c0299027001e17fc808875f0cae198c3078763204e40a438481530086465c0fb855b1f5a372c7a38e9907ea20a4b6b88e11edd17fe8f885fe861b00043af88d700021d7c3b18053204e003c186861f089e17fa33ac2c52055187e00784330bff4084245c5ff1d4d0c361f4875f0002235c000875f0ec6014c813800f061a183c2458ea7001e113c81085ff8bfe00e416282bf205619d4802448ba6aa331a186d20b20221d7c3078763204e40a4339870902a60c3440c85ab1082465c8f888091016076c0fb90210eda14047d685ff0cd6128c88f861f0c6a266c7b78971043e1b7a186c75f0ec6409c81487091c620c3424548e98f2e0c565cc8797173e219c5ce430d8c1e054c32c844f226a2164af987b9061a40ac18a87a6861b1f2440e8cc5178a0c34632448b8ebe183c0a9892b0ec640a433592870a0218cc31a848b29823dbc7d6923d1b9623860cd97628a5318a4bb0405380a6238449d8927065a003c000805311c224ec2d4852911d214dc1ea45298a52010c04b8133180209f4458493b87d2014c4708926925b21d4baa4927812e0faa48cc27f1529240e02385250821238602980010ebe235e04b919691970e6474c48b1ad722eea453c3ab2b1d228e29a8537110718f4995477f810e1dfa40ac10707d1156e51a95bb00ea016c9058569065e1404b63940c8a47156c2d285228b97451402e44b59f2e3e3428c8e90891724ac42c94c12d02092cb9440538916014c000800f0ebe14a49e68043096a172c9058bed07d2041c8b6881507cd172e90585cb0f66206e2b487f5058a0b9a40ac3992bc2012c3e2cc371862219c61c448b80a60004007947703ee010c294808f09161d8c9e681530f8a)) (q (ReplayFast.packedGroup 6 0x1b744d589a9232a45c418c817b0ed2070415282bd1e3520764538239202e0622258c5c7061a013c4c288e90f8612c48588a031e61132e099823b200e08fc74c88e9103a132c186c30d1f25266e79781e51fa926668588f311ca23e4a4c6d20f1151261640e84cb8326067c6cb4343a17242c47988fd71bde3e4c2fd9036827b1fd4007815d068604f4265464b929a2c2a245c14515a904f604294a12d965b342459633030617fc09e864b007a44e49e383d90ffb04b4351d1d31f95192ea5096330306192c1ec83e3130e20740ce819f1bbd192e9aa885c8b8f0da4735448ba942122a265c15d06860a5a258c5ff06d20c34258804f0b8e17d429490b2896317fc1b4830d009e37348598ded2ec63f521b4ce2b03ca38fa1a1c7f5001e0574042875d0e0a076c14a8343217242c47988fd70c420da43e184b11bde250c73584cb044a3e4c0c991f4896317ec0d594850f610da64748e23035608946f789431cd50d0e049815d052a076c3fa800f010a1d7438286a30f8612c426585ff23ea4af474c87b306860da42b289070892041c88843698a0201d402d8fcc868717fc6c7881d0ce6251c2fa86dd135626a44c989850632192c1b4842906864abc4c884351b7a47446c244cb811e024c14a84cb0f6b49a4a1c44cbab764af474c94cd131a161c28084cb0aca1ff41d844cb8aca05540a092b70ffa002c0c2818308ce174c3da84ca8ffb1edc17887fc8963023c042875d296a4af474c87b3138212c427985651a2e4e7a258c501096215a48884997843e36b240ecf2f1bda06447c84343903a0d0c79a81ab2169264684e8de9033e3e32111c99104463e5410d8fd893233f3c84a821f1f151a8e047809302ba0a543fa800f010a1d747118e310d4617fc4c68501132252d42b395be93230554a5a87bf13b6159c7a6498d93020554a5a898d2be61efc4ed8fcd0a6a3d324c6c00b030a1ef4a604981a96a563c42f85372b7d1a8e007815d010a1d743518943aa2213cca8746a382ba0a5400787f5010a1d7404788e91c461a8c4a1898126aa298a4c3cf911dc206a47c04981823604b42bc928f10b11a8eac794450d46544427996ee8d47363c35182238452088c7b246a3a1223e2c0cf8de686d319cc35183690c023cba4a1ca492d02575c9474927897e501428047f58fea0572414c2330c6519d620e84210a0118ce99a838dab0e2172198ce0919d902163ac8705010a42e48548f3106623f5c33d838d052a0a4ca5094351f2618cc735974f031e0cac83a4633852a5284149848ba1b6570a1c6cfd70cf61d648548d650e0a0e3410382912942122c7c986331cd61294ba7940f031e37bc83a803d00ea112c22f81071caa151a319c207200e37bc0c8804d0a51122e6c5945a871b0a5c3ac90a91aca024c1c68f93043e388c8fa86630322063c6f7882920e90e368e78635287639ac0628dee866302147988759215242e4382808103e65654a50803d1bde122c1498981066251f49288f930ce20e340c8974f1cd5122e6f78759215219d411a80c51cd502163ac93550fea021414a8293026652842b795f310ba2dd4a3c95c30bfe0ba62da82e8810b1fd49aa87591dde021414881332d9615bc95e94b510b2217429b85410f7208fc25e83d32cae2be42bb858525a2104cab24085852e1fd49aa8759257a57cc42c885d1c4651e429b85410c6617fc042848b0cbe235c04984631e4a04b246bd50f29525782245d4791c4617fc47491e7250e544430588d702e2122c62a8c5710d2310a46bc0cf1b5920a603a87e50fe627823fac1f30fea0a4c40dc3fb28f90e36b1280b5096e150c1c647f5a6aa19d4119885c8ceb07cc14b45ff8bfe3e547b282251c7118ce8558fd3044a087c73391cf1f1d17fe2ff953b043e39b22ffcfd9045638fa2e5cf2b03ca3f422b7cfd303ca3cb2245c48b09063cac8508fd11bd2064410f91f4891742ac7e98deb1e5a42b410f8191103a2e1a1e9ccd112b213942678ce2861b3b840f28f6482bb482c0004053849a4832000c15d17da003c000805302ba0c343d9881b02ba003c0008053061a0f4c3d993cd204e249c317860f0cd2235c24585650a4a1fe497e878f204215bc28290230e42120c291456f8df22f8c24285fe8a4733c465144ff99e2328c653886b19410f4e007800100a605741e986f3017e1ecc37686e709fe0c32219c04f1b990f4e02980010e7e408c813815d001e0c3433187f52042120c46b852316861cfc8e386e70c5e18cc75a430d87a6572c18682491ede093c724804f049a081c8138f090c02020434587c3124e2f4c37f870103ae4e7404b850520461c848b383150cc240921e9c6f506190c569e98dcc861b572c813830d11420c544598bc702ce15bc812871b128610cc04f8e490efe0f4c7b7456fa7ae025c31794471ede0f4c39090230a1226fc22e8e490182372a1e9c76d128605c458b4315924e1bcc05f931a82bb014c0078001062a05742b783d302ba15bc81388290b9640920aec56f2b96057433a48e18322372a33ac8e10adf409c2ad871b204a20a4813855b0e36409431793cd0e42408cae58f09137e39242b7870104923dbc283845d1b960644474456fab964f342ad830d18324f5c91c8097013e5c5cbbf431580021bd4007800100a619d44709027130e40949e686f30ade392418a898d2055) (ReplayFast.packedGroup 6 0x1d1c15d86f307a622ac1c3951113310e1e152836b086e2e942698ba281db4f3400080030526003c03b80970266024438283fb28fa0e1c3ac849501da5444a6785ff278e132c1ec8432870f025c09980911156033c1b59511044103b623f836b01da233c6a38d3b1abe358c21a83fc8443266445540ed88fe0a94076836a800701dc0008003012e0f12001c077012e000400184f913761d7432f82970442055c119920c844301dc04b8001000613e43ae8297233258dc0078133012222ac06785cb1d0226620a6cdbd132e37c2076c3d3061a05744a08627086a03b2001c077012e02540008297000608e4aae928f10bd000e03b809700020a5c10380030eba1254007813301220254382822100ea544400e9311279a0e1c18b842d24ce17542eb88e9266a362c0eb82bd0802442c0a6909d0ade42c20a6c14d0f8e01e47ed456fa16a3aec8179060870f0e1c2b494b50f662782219c9870c0641cc0c78f2e870f01dc04b8001052e081c3ae8495001e04cc048847f0e0a23a441483d3061a05744a0862703263ccc7988eb70ce61b7488589ab0c922fc2110c077012e000414b820700061d7424a800f02661c141108433062e499c4748387021510ce0078001054a23a474c8233047e10ca110c00f026623b441e8317044205721b5cd13119e2692001c07700021d648cc800f012e04cc14b80030b960dac8e7823112910dae03b80010eb215bc04b82970006172c4dd9199001e04cc1b5860d0cba266c7a381571291266e474899b018a267a1b5c077012e000414b85cb0eb246642d484a10b060dac11f885c86d716a425085850afa025c0008297001e04cc4a4823306d5267e71581911c71266e79681911f1d25264558799818a171a2b7c9bb012202542d4934711f220f42c184a11d2615748e1856f2dc203e407a85e30059197611f8e99250e217a001c07700021d644dd809500ea544400f805901f2016c0018e930c1a3934286851f1e8e59fa2b7c50d0f3259fa001c077012e000414b8759137646640078133012216a4250857d0b0611d44a4865d11d24cd442c885d03ae000c2e3856f061a41d40c78f308cbb19742b48d068adf03242b749919e6607947ec45cb800246640078077012e04cc0488829134912c62e98186886705742ff82208687017c9cf422187a60c341108343086a37ba110cf05133e365a0aec5cb213d01de382815d001e01dc3a38741279a08842198295052612c22f9c99b139112c68bd81330576010ca508099113210b403e85d30be6061c4ac84b1214e05b48548f8f1fa6399c84d821d1e09256603a856727ea1182258c46509623f447c689911cca087426544b19336256425884831fae39ac7c990351bdd272684e84371bd10cc619884d3193a21d4673499b885e10c46f644b1a162120c84e4433844205740fe8077078b1bd414b4387a2f60afc2584221801e057403b93cd04420a4c14a94a128560a540998747057622ac14987410e0a0e1c4cd86f305860d341e28432933704cc01e809900fa266606485c688670c341e989410b8e0d34219438782660aec18683d3054a180c0c9803d07b2041c7798f2901320e1c10d807d0b6a171cbb38b048443003c0ae822100ed261673481931c5525062fa85fb1e610f4e4cd90b0869b0c342e3821d018a36f2110d3cd0e821bd41109447069a49a4474434d84421bd4376818700ca511c3df8edf0de64f343a087470fea4cbc42d857f044e0c8c55883d2844f429c79681ab1bd508869e687410442089c93388e8844f1bcc37a82bb0e821d1c152950f24ce2722110c7470de61bd415d93cd0e821c14113950f052e076c047847d128247d44748a09130a088498987b31332215447487c3007a280c2b489e1024201d49d28429260a194c75b834c92830aec4e487b312823cb40648e2a928300f450a93110ad2278403a8429143225045044a19946616d48538f8f1ca2399a50acd470326358a501d26915d927267118a09130a25060c98f8f019238e2113d3cd0e820a9447486f50e8e471c37686f30dce0aec14b8093011e089c2958940844f0a9447491f50442266442a92690ad22bb4b1192f7021908861108e39043638fa110c22704423d924d2cd971bde267e0f28dbc9333398c7c5821d1f9d26167798ee1043a38aa301c603130d22ae2b790a880ef4f3403b47f58fea3cbc6cb81b31e3d1fd63fa81a7035237b23fad0730356377a3b4d0b31faa089473446419f9e3ca40f290928c0706740c98f1e810b06140c185d3002210b203bc08502a605740fe80432d9a528489c807706561ff2265cb85078b2e044338b8680ef0214021815d03fa026403e807700465284b66959502ba07f414b815d2332003c0fe804302a61c14103881d0efa229c99a831722f610b42eb931b057a23a4200910b029a42c41e2909c829b1f1c32090bf21463e5c7ed906521763b041f6814d009e19e406e803911561b72258c9910c0612c40cf90b1078b42d475d83c520c112c67c98f971d220f147be422d9e6638ac1168f28854b2614a9741c1a99a5ca495e417b8306061400d9486827b44a4346885c810b003c0ae80850eba1c143fa813d040e0a4414981332d9a5b2ca5088a7266a132c2e3881d22960c34258804f007a348c04c8075004601dc21489990b96266c2fa83ed0c4e39447998ef30ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e0a585f71b95256622e803f2ab925263df939a8fbb1f74b4749418b6a089a49cc22b0ce614a2481ce6b03c238fa16fc2df18b923b642c96752305171637a8e2285bf0b7c2e248e1953e4e5cb0348c788521422458c0cf2151229631784b3228d212e109895b29f520a6084810726d10836106948e9037451447447dd8fba1fac40d47e58fca1fcc083881b927a1f323e2c06d19351e660c7818d20211db62bd8af68e4300344708f088b97172c3e24709abbe583c1cc829a8d431ecc95e824110b51a566538ca110ce3292174c1911be905760ae82e88d132e6c5cc88711739148e291876c8cf34c0c120924c8cc31244463465d8bda17a45308a4b10de295a301c0cf0299171eb89967b189115beae795dd182d148e291886d10ee2efa291cb9910d62e7a014c637277e00a40c343c5842e0a7a1c6cedf044358cca1c40298036059c891400385760fec4ce822080030004014809700060a6c00080030052025c150830d87324f1a110c3fb071900a61108029000207f4001829a844300a4021800103fa000c11085090a0a026420d95b484430004014800303fa45ec021919929420a844ac91fe80530f140148523044108b6387871b217108861e280010442000c11680290536023c18697010afa160cb1989d08a4708b44f89446878b00041108003005208f411d956d2e010886000800f005208b4110856e861b51141c98d4c84430a3c118823b044204ca116c00300020a7c0078003078a00a40008217847a08e474c4101807a5572014c0290002577c0808003053600020f2cfc520ea079478f417b818a2692080c00100520a3cb6696cb0d1200a4001800f0002085c0bd85230a12141420d81010732583a080c28f045a040415d828f02660c342e386032b920f4c38d81931e61180e06089a4845b53f490e822c82f705ec2b780288b97156c619886b187515be00080030a45156e4388865186905ee007821702f600040148241278d085e01480030002085c291850526aa2c9a10bc003005200042918003279a003c0148001051e0e6409996cb2d9a22c490685d50ade0c342ad83d30326085a2b7c2bb01020fec0eb455b801e0a3c09988ab0ab6090c4cc455b91560e64147885f133214dc2a0900729c5148eaef829a8053000c0008029053d0f162ad93cd06d7212c1b58cbd10da343a1b5c87312050d367c78fd3043e42aa198cd2f239105760ae886d10ee2b120aeca8f10d62a6a03dc4e7244100a6014800300021424282841b00f60d3400080030542024c047800f02ba4f3438096bf1c6252d4152843308b6041c228928500e253443de87b9066218741668159230644d434843318f4e0b042ed802d2272038a03dc0030a12141420d800100f60cc41a6c7011d324af411f8fcc86830d045358f8086830d040c894291e3d0d066cb818f1bbd0cc6001800f0ab64c8c4748701045b08b43848f311f2606446f7422d9f2a3ccc0c88df08053003c001820700524f3411685230ab61db4b9b84c909be2584076422d845a42a438d90a6845b1c8439390b081db4d5495e40298002003c001815d01da4f344f5833104821c0405f80290cc228fc0ac82e9045a13848548fd3211e417c34c834114f908b66788a828053000c00787010002090c2ad8789045a183401443318006003c777817b0ab6198432d971f05d32b2c55e886f152505ee0bd90ab0e1242a2116c4e1066105ee38a87212171057615d81f3010208cc42e91292b0d03b6001800f01da076c0bd93cd02ba1c048b390a9214e5cdc38d876c82bb000c0078001221e05742ad417b81da076c001800f0002479c336815d04861c048b380299e5a3e3c8548fd32136399c01d802882bb081c95e8e990b0608fc25d91671f1e42ac8548fd31cce1c24314867b114a4742076c0030542000203bce9911d1000e0ae815500ee03b427c89bb0002000c149817b0eba18dc76f944708ca1014912417b80ee03b427c815d02aa26ec00080030526197c32c922528f1057603b80ed09f2000c04b809502ba465c8bd846500e225620aec0770002000c1498097012205749ee881a82bb01dc07684f90002000c149800f012e04cc04888ab02ba26649ca95d682bb003c03b809702660c340ae83d30c4e250407684f90eba22ac4dd84290002000c14980910e0a11941b582a509221014327898f233e262c1a689a70dda02ec295913516e9057603b80ed09f2003c04b8133115600040018293012216a43a0963702ba0dac22b950f094217fc2c182e910b9057603b80ed00021d04b1b865f09f2003c04b8133115626ec001829302ba24ac174839b017617fa0aec52b0f3103b60008003052601dc04b85a901da0574042917b2c661d1c25087bf072a160cb0b415d80ee000400180ed0526025c1e2815d28fa05ec1c4935b05de0f920aec0970122003c09980952aba0a4c1b5815d0e8e09544a4415d87a62504149847f0e0a1d742778495068605742e388d3086a24e48d289711346172c3fa81ab07b23cc4799822d0ade1a544d945cb96f6028c5d1456f9e623bcc33c86a0878b000400180ed05261d04b19947881db00040018077012a025c2d480ed11320c5c8bd83c50e8e1006ab584a0878b10b42eb93cd07f658cc8ff8075065600745b78387857a4ce2076c00100060a4c0078077012e04cc04880ed0e82) (q (ReplayFast.packedGroup 6 0x1c540009291055a4c8c32982a104310ab600092910e2a032c33c83ed04321bfc43b94270bfe0ab45dd8f6f1e12408c81284df09ca0ff4b27849d20410fb600087150cf249343d99291100e032c33f862f1a2a1594254870308360fb403e89c1250a1fcc992856f10e50fb6a4a929110ee083400696c5007a0fb2254c00101961c5433c84a90c5e1824948867f0e0202fc2d0800d0e4200f41f685b50ae1168643985a089534a4424c93890a0a12a4380800d10ed1bfe38a8001252219e410c8873100e032c33f87010dfe02fcaed4877a92a08345c18b8110ee2de233cc2010cf20a62439ca1f145a21dc514481b8cfe27dc04b92ba80a71c0405f815700a51fce3f687f3167620fa40ac1fb0c99082610490228f3316ac08e85888e2b47f438a876b993e0002396cfd11d3614647ed47158002032caa083990e021bfc38a91f904860a3c95d872d299e1c244c588728e5b550400091f9051e126436847158cfe054c30a939c8d8b1264254465da14e37ac21a909a8bff17fc39687272049195e22f82188bff408c39490a68197000406585ff07f6245a2ffc00101961a140ab8657069a1974043824b120a456c4099681257a1ee43de805d130a1b142ff465d8cae0004065865d00ba1eccb4089168cbb56ec0ab9145130a1ee43de91150cb9195e00086570e2907060e0824b1d311c5600080cb0102241499a848c8cbb245c34286cf0c22469a1c4c5ab2979074e1c4839103a516862d08e028caf07ec065464d81024872301c05d228a1ef43dc861502a61acc4c285ff890a2abc54a4561896e3bac210932a8197032c22fd29100010f8e64a84c319550e6e8c1888286d7034c4b6434d9d32462402e42f78e4e1c548594295ae020a542bb858323c10a5636786832e0101761b5805c844712642b041bf87360f8a0a6c8f32289032e0a691fd019606fc0008201053605344658708837f032c0a682f7052a0a4c000803d037e088c2ff95112a1e01f4785422380021d4c77782930e9a117a0dfc293037e132c2ff82230736578217bc14d019600043a982f71dde0a4c3a6834d08bf117c1ec8b1288bf1fdc3088a1d11464a6a1a6c2930ea606fc26582f78c060d320dfc2950d7a5b2c7f440cb837e003401e821905ee053400088150c9a032c1f687e51a8e063469d40cb8432003429795c908be1c84a2e8d2501963522326c14d037e0fa222fc3850cda117c9b4456f9a8e34ec0c78d5c837f0bdc0008201037e18242b78de10bba17a42f3971f1d0515be00082f704020a6caa0814c837f0a940df843285ef053417b800d043200043a5856f102a19348b695e08c9b000417b82190e961c8449d86248adf097412d839728b201f4a8880b7089655b49b342f7800205343a6875305260a5415284332e6e0f6411185b514ae00f4777892b10be1ae429b854129424bb403a414d829a0bdc29193030ca50bde17b814d0ade01f4000800d0432182401e864d01b23bbca88845f0cae0574a2e802d01ea4da4b8f83848caf086498193228adf083412e856e8c9b0154a2c820d0add0fb610c800d1a923dbc78487e50f31053617b83ed0cae05322e6c76b0c9a287a0a6c81b23ea23a4106865d0b9a0d344a180cd0299206e00086bd0d561afc35b96cd2d964c0c3b5d1831035195e00082f704321d2c777860907da1dac32b82710cbb3dbc7d6821f2051195e71186570cba3d1a3b5c00105ee08643a58eef001a1af435586bf007a5b2ca5080752cae1ee48a243ed85ee0fb412d876b075e50544c3814315c9261e437963a8b9b52bc40784c10eca3bbc3318a230b991dae00086bd0d7e5b34b658ac087db0bdc00082190e960fb4390d0232e123e3a10cc2191ede4f4c81243ed85ee261c006825d00aa0004360951100fa1aec4c9825b040e1c148a584c10eca3bbc9f18663075e534405b84a30a3a05642f687a70e420a147b78f091f5a40a48109005205618a433d86e107da181c3b589b68e431a5426f8a8e801b1c840068f6e930f0bdc12e825b0266261c03e80552a2200f404c9637075e02da4c9c6bd0d7e04cc03e921d130f1c849b18ee085ef000417b8688930b1b14b92468984020a5a326ca2910ea28c217bc64d05ee08fc344925300ed1a2614880010e9a401c15242f78bfe0bdc344856fa43e3064981856e8d13000434491f5143a3fa2344c0010ea61d344c397370d121294439c9851c711a26000874d0ea65cdc2da8a57184e3fa425d970f1c45194e344865310e621dc5de4653977621d45e042f785ee193600082a184020a8217bc5ff00021c143a687530ca638e471f8e6d1c56399c73486290cf617ec0c98997133228a438286dd1fd226ac17b89930c99266643a84d30dc251cc326499793322e62329c0010ea61d3438285ff132e267c3298f9521663ccc855804f0bf639446e684e509b60bdc35e8bac8ca71c142ff86531f1e3f4c027899a8ca71c14252865317624cfc9208bad09b62e92329c4a510ea139437089ab13264654329941f1f21267e38285ff173226647c78fd3009e42ac4cdc67b0a51266626f84d317264cf45ca499780021d343a9898b81925cda4c3cf952166064c799496199ba337c4338cd692b718d49de402980520fecb19892280530924014404b8096383218ec31d204a40440d98dca80df01bc7848dcb035640922fbc7c71989) (ReplayFast.packedGroup 6 0x50cc83d4709a0fe0b5c86741bf828e06fc5244703832624fa37fc0411a451bb60218898800707cc001424f849e229235fc5130f31070644081c08d13076c404467d8bea50821a1c23b068519e624e91588cbb17bc9a24657a6ea597a329cb692aa118b60488d588c0702cc05f888c8bff205c97d42e586220b922e6c2792ccd172e43597108003000481645c590c60002088c567022116865498871152d166e2698c9c8b2b050c591456f82862d62295c7b3065e2204483852b0ad249aa295c01700324c6a265ceaf207e146482b44c5828a2c72261c7b32e8e1e3ca7944a9a8722442082c3a10209117e520825514cd06d6188931d0c9201b44ea88f1036910ee0a4811687fb213c3b34051875a585402843e3875e4b8c6d8436b90d60f8a08cc37f0232027c1b58f5e87c716449af9526878b22244f840038102000a193c4c9064d0e1604f82791ca50dae48f96aa869b21941394111864203ec0398110864f29dc4ec84aa862b153421d42f7832636e214ac4c30b5e253c89942279dee2ce2111c9ef1835088695b9108842f17549d141f591ca052a0dfd3f72721061e04a89ee829b4dbc4aa8a768297165494640cb8572038a04ec5fb145e1ec2014c4290cd5003e0078001813a032c014800104761a2404e8029019608ec12a96332889032e04e802900be09540a5814d286a032c0c381f5037e01720fac9430ec906fe0aa945d007a06fc07d87dd24d106fe0aa945d2bea0c547cf414b813a00a402f8155029605348d19445286a174c2f0818708be01bc29180512b85061e04e8029029a09541b5414d813a00a412a88a7013a00a412881552bea174c2f0920c8297027401480cb87d2547c1f340778be61972014c09d000201dc01480590196053476f93e928760024a1c94352b76174c0a5829703ea49a42e68e2307c61da44c081a905e2396a0a6c0cb005201dc04e943b287218dc31d814b029a388c02594b52d0e2ac4179414d813a00a403b8059286a1ed20a5c09d005201dca1d86370441032e04e802900ee0534a1d402980ee027400080cb030e06fc01491d71302327c3a98217292a4a44100829707b2089c26580af0f9e396a014c1bf030e032c03b80010052052ca4a92910e96012c03784ca805306fc0c380cb00ee02742e5805d0052012a0dfc077000206fc111874d0402533c14b428f8ba60ff2113c227019e03246c24223837e01dc3b541bf830e56ec0658077013a0554000822313023d1c2b79495009606fc8fa4187819601dc04e8001288e061c147873b193d0a3e9e8828f0e72052a147c05d0ade0e54b07418780ee027431b81870042511c0008155052a1ceca5f828f07890a5604e8077288e0004111873524d1088e0658222851f0c9c8fb42179cd237b406290a6819702740aa8001042e3fa400082170d561afc35e86b7019601dc04e828f25225b34a509435030e01bc31b85cc851f000410b86bf0d7a01dc04e94a1245e060a10bc0770002327c0008077019602744ad82170ade511c9178652842f000404e81552b760a52065c077013a000406586bd0d7e52840c3814d8c6e0daa065c077013a00040aa924d06d64e6c403867f0c6e1c0c99782f9030e3b143bb80210b3501de04e8077047a56ec11c815500020804065881d276a1ae4a5040cb80ee032c04e823d04720d32065c09d00ee08f4add81550196016440e40cb80ee0a3c149809d047a0e1400080cb0da24a4424e849908ca0534384822705ee17cc4b0414d842e0272065c0770526027411e838500024a442ff87090196127424c84650989032e03b838500024a4414985ff0e121fd4147809d063e3404a50818880ef0e14103809d02aa000403b91f9252212a4037852b00b200f4aae8567019601742e28d8b0eca546416a8cd30b0e1ff2065c38500024a4404e815500ee47e4254806f029a032a254c8e9029a194a065c09d000212a430a94750d66032c30142f585ea18b2295d5251a910ab630a82030da5053637a95bb029901de04e838500ee0ab4a5a88a70f660c5417342ad80b249a4a324077870a027400085a10a561d9432b9291093201bc15680771b1659bc00585831f9a249c28083c70f3e4a52156c5a10a5656ec1564657abaa14aa2ffc3852691168637a852a8adf4a44037452b80024a4425482238002088c0a54385813a00041c2874d0e6a1d2c0a588a728a90e16000809d0c6a0e1430481550a5656ecb8f42958296261424c82948a57182433f80ca89af126428444c5844e250417b85f319ad0c9e1938ec489530274aa0880719a612a4a5a88a72606451432993230a6e01bc02c95188953201caa0809d000219fc12980cb249a216c9a386530f7e519c0374209841232821fec5dd0da50f8e7998e2b044a3bca1b5c94922890c5602c8569180d0ab604e8155029a0002104c3e309ae131464840cb8c6e0554380867c813b000406582ad0dea1bcc04e82090d761ae4161420981960ab437986f5013a543c00087390e6a4e7c03e801126c202ec295873b08be0864a4a91c70dda19fc89a918326fe47d41b58208813b032c00082ad0e6a1cec22f82190dea525437987390e0a08345c08b7f09a6408c73390a71e5a3c4c7c7809d0bf6212c43a831487db132426f8caa855b000438a82ad05420fb2156c0cb055a206c00043ed8e2a0ab432b8522855b))) (q (ReplayFast.packedGroup 6 0x58c2106c42f1bf5062e0f78f18816b50c42f5802b031616a405a9375057902d605a818b077e48d410643bf817e13bc37b8eee841b02fc0c58097077e02d42b48a8b07e2534410680a9136602fc998820d028610b24d9c0190056009c0108a0b141e284ca7c89fb06d7152c1b54919850624622c6c9b315123ef40f39058831702fc00c818b1dde16342788569065e49aa2c6c0b5041a009c00c8099070a10b405a820d097f050c0a48a0e877f0cbc3cd82ca843b0f3c2e2420d803200ac2f786032621062e05a8701017d02d605f83f307ea00840138a07016a12fcaaf858d21ba0cbca18802f041a025c284818b109e2d2a0c5c3852abe0a7c3d985e10042062c10e959925b207dc16783bf0fce2444510421d8bc200840c5840b0bce009c0ec837d1f5e3dc410e8e4a841b281caaf858d0042009c05a8e330bc250c40c5840b0bce176405481d50d9a5b3445992c1053a0ec41be820d1f5e079c819458d88164e341c2826b015110b65398a90870f31b463383f918d1045e23a89c3094102a6054858d022e553444891ff06562ffcab189d900e200f432b8567087602643298023070e10b24ecd54d23fe0cacab1803d0cae280c03a443b8b524c3c09685eb2a124ce2054c0a9116610ea32bc5ab2b5e21fc8ff832b23fa4fa401e865693a31e74b7c82ce9383204c090931906b60e942df4955a9ee2822203c40705a64b92448c5a50aba53441958bff146e0fc40879695241d16360a480a88267152c2c68954815300bc099931106f24e5444880a9058504ce09989d9022d22469ca89c1013104ce099969f15e904ce19591d302662bbc4f5889124e104ce4e0832b13a228e451d81331032558c4598bfd04e62fcc9878a0381f21cd24e8c9d1071e280a504c095261d280e91a9375138255f49d549eb97fa04cc4f58bf304e604ec57a49eb8b56025491793290f420cac8ff94750cad22ce459832d23fe15a47d394750ca527060998095007a01145f991ff29a2045c4e089eb17c2042c1858321065e2f745fe82730f5e2bd4181811b138e2bba4f5c03d23fe27464e8811693b3050c57a49d182860ed457a424996d60abc1918249060127263bc882325650d760e6835c938327040178bf6938310ec0a2969f15e51c8e1328723130d26de0f681e11faa3f6c3e58fc493672a240ef81ed2001268e22284550a8d267e765899f1eba079c781499f83c607bc800499b9c2a06447d449999f4a06447084997932e3b641128e24932f08ac10f8e2693275ab482d90f70e5643b24c5c07520250c161829045209a1c2c8274305860a1c743889054860b0c1482349879c261c6439290f08e471c4c39590e68e2f1c5c39190f084131ed4104498583ce389a4b7d47d08311bee20c808128fa075cac386fb2bf1258611b82352b75256e14190fe929f2faca1c936c9277546ca0048f3813e5262466d0510f8e406a465d26f27590e161c2832b10fe0fa42d582012b5d01ee466807a914f591c9cc971c90e7191c670480982420d6203dc07b19ae136c6754769aada579a1c2d563005e0e1239cc8cb241d0e161c288b3110a0cac2b483e903fa194a1e0c5a52992555a1c2d1ff17fe0cacaa6893b242a578440494d307d2213cadd934f065647fcaa6880907d22224431893b242a578404b873907820e143b49439102e21cc45343859a1e342c6768c33070a2d6a453c9070622229a3b4c7691629229e7b690192a7e1a64ba04809865607f432994ff0ace1ff21e0c32b0e7224ec8ff92152a9a025c1d983e910c62224034943907822024453814515d22d7c5848b49051205c434c8f788e73080ca8543c1924e1ce44a7814515d60f045b047398aa6249c4798739162e13a42d6897d1372051456b8afd1622191434c85cc8e73154c49387391686275c9d8814512f65adc5714739900a154c3c081450e72275c4aac6990b9e4ec239cc739160523ce2a9892711e613a42d6897b130625d44608ad90512499406a96351619253e0a28b1a92935de40ec49418e3a409249fcd811aea146469a455189ca154244cc899164622646088383187d24f6b0482552475069e7ab9083034e385249dc32b073244da3bbc77716810f0632284e9078116c62c785b0924f163c2c68b4291e3275c5a347f5a7ce275447887f4923f05c413881b488d7490c04f846a9197101c465490796ba09cc67748f393ae31ea465d4f72271229e0a28b62914b051459448a38b8a42da44cc899162a0e04605489986fe567a446d06b06763f82441cc8310ca3212439c271051230c2425c87310965b4c6e043858d320e1243bce171c0a14646c64873909636940c68db89097375cb698f188ed3317c628876904e5206e5ae8cef04e6343a40bd3c915c920260a28b188ed31da4b5947ada92a128239ccb1115be09c439c47ab8f5a1eac4b747fd803a55223fac31104e205c4bab47f3a22221823f0c10b007e0b3a3eec28904f22de23dac4e52ca11e7e86783371fe91e662698cac8eef1f8449e476b8ed6219c4388c8a8ed732246464769962e21ac4388c648e6b48ac0858735003a53fca3a83878bae0e1a39cc17106223db239ac10f0ace01d400a803f29fd0c16383904885935114b8c95be820705642ed81530bda1e9c16440518206059c3df872100a106fe1d381be85670acc18247218baa05a435d94c48e2b) (q (ReplayFast.packedGroup 6 0x6dc1eb893111ca4dbc67585a9053a407c6a48fad205a21248af4909853a0eb480f48b3828632ea44ed1a71142184497894b525a9225e4318bc700b90ece1d98ef7076648549c583bf805e227a1d9c3b314222cd41df8b59112e2dc444e838523560cac8ff8a03121200f4441443b812a25ba1dfc3b3166a21fc2d983b310c62cd48ff803d065622441c28a112ac622ccaa683bf140610ea1d9c3b327162a22159c9d10566294a1d9c3b3151300bc0a48b5887670ecc0178ef7113d0496092802c950b210c04081f494ff495c39681e12352427a53ec46509f25c2c57d4a7b9a1e0d8c64244bf8242047425f4a79a0ea1f2c8584a7783ce3eba534ca7714d2413253bc1df03da3fda539c38514cd00860108a7303ce5934bac901094e73eec7d587cb1f6929c630c9475021529ae8c38b6894d3079c7da4a678b5604b494882db0c3249b2315d19f0c5529862e290bc94b342a479681eb2045255634585f0803300644aa435d80320d7239cc0190e7124ee00c893a9197006446540ab803202aa52bc019275d294e00c8d5280a30064028481d803220721cdc0190735158600c85608663006419848ed803223b20bec01902f9293e00c93b494970064697461f8032187a0a0c0190281290e00c971e947f00646db4a3d80324b3a51dc019185528e600c8ec6875300641d446b580321ad2519c0192c5d28c600c91b4945f0064923492b803224aa516c019241928ae00c8f82944700645ed4a2180324ada4b2c01912c9286e00c8bde926700644994a1980322f6250ac0192db9284e00c9400941f0064b714a0b8032595a504c0192add211600c8844940f0064af249fb8032444a47ac01911e927ae00c928a937b00644de451d803214724edc01925ed26ee00c9538936700644ed412b803204aa4d6c019227925be00c930e92c300645f1495b80324c6a490c0192549246600c918291e3006489a4883803244e2439c019227d20ae00c91408be300642f8402d803200b23c2c951126d1b3e3678d110c92337a367c64510e519a60ef89208043413401090188ccb176ca98465d8cba3d440f18ff68cbb07bc0f38efa834f069c32e81a90356379232ed25b1e4d053e32e8f2f029e409232ec65d03d207bc826465d9ea207b478845ef83be36422f0d0190bc241322f5c3851d61179e0f38fb08bc306747bc45d996a609cc681428f851e5a122e7cf351eb607b478b45cb870a25bc054456d962e313434c8c428a1f10a433444eba2521ecc44f44cd8ad21fea242c091012a0882216d0031d4614647f542218032088220cc01911360fa43d982e717fe422a205c01917a21b342f4867f2e3d0fd62b6882a87e700dc07743f18ed6220c64343bf91e22d7a1b5c3bf06d613242698cea877f135427084e919c50dae67b84df19c909d662580a884d3025c05442059026588a0fac205083202a209dc5b51589023e04780a8817f418c05440b5a0d202a204cc579272500ae00c81572695009e406868c80334f7c017813b016a02fc1fa80191c620264013802b153a2a645468a850f02258c53f89a7027600640158a9d016a2a645468781004e2a1471885eb0bb21e9c2f386cb113e46e454a41b98372172a015c1490131009e05f842d0bce176409d8aa7016a006409d889f1c6202fc2f085d903ea009c04b89bb015213ac332826900562b44b228a9884d302a448c90f520a642dc14e81e712c23fea0fac0b5003204ec44f8e310bd617643d390fd012e02a448c905d053a258480181e72185026605a813b003238c42f585d90f4e2b0c56384cd013207d455f889f04d2025c87e869b015109a605a813b003238c454881f5157e0a2c56184cd0bd617643d3889f20ba179c3c241f5803202642d480b5158604ec2668a91017e0fc404b83bf224a02a4205826906d5026605a813b003238c455b8ac3099a2a442f585d90f4e02fc1f883f50d9e2aac04c865d081609d41b581f507e6269c8e38aa31aee0fe482043f3817e0fc486f848307f243bc2798aa286d702d409d80191c6217ac2ec87a706d65d2c82e436b8e9e471a0fac0b50276006471885eb0bb21e9c87e90570eb6471a04ccaab016a2b0c09d84cd158e006471885eb0bb21e9c2f38abf0d96227c8dc40198276006404c80b5158613341c285eb0bb21e9c05f85e70bc227ac4d986cd137613ac5154099958e0e1405480bf07e61a6c34f8abf2c622aaa015c13b0c8626b2013c13b016a2a945644019870a179c2ec813b01321b3400c8485015202d405f89eb13764b0426084eb004e1a6c5648ab914f252ac402836303ea25e2013c591027602d40138ac9157229e455294ab100a173a013c0b5004e2aec1b58a7a804f16442a985ad12f22394a93895b14e100863e59056803304ec00c802b004e00840a2921529f102661c28019004e0262242c385015217ac2ec813b0032179c2f780270bc2121428789fb159a02664d9809893f70e1405a80bf00320fcc0138867159258c404c450f8bc217bc2f585d90bce121409d80b5017e0fd41f98ac3156e2b1c2668abf134e58c48e38aa315561304bb844bf863e0af209dc8070a1e0fd42d58589296e481409d8019004212fc5348bf88d9f02d45618a1b141d04ee964813b2a8221fc1c285e70bb24f34367849921b927ae00c8027070a02624ecc5ab179126ce05f842d87e6) (ReplayFast.packedGroup 6 0x79c76c4b85aeda407a5c1cb8303ce078c79e4b839dea07bc7ef4b7f807a042a013c5ab004e21025bec38529862aba5bdd49d0ebd2dde0d58d4096eb220c096408d811a4e9c0fa4b2990222ca2099c86b026506e643581b886bb055c1ae481d847a2072367c6cf17512c969f281f494e33864592439d858a29c2124c39d04911bb6376838496e300ec8d9495582aa25523dbc1570f6d074e0e98384849f1cfc1274a4f82b21dc42f8495d8332257240ec155103918ce37a86328ac31584527417d82aa05f25b5c6150c1e1d725b0c57922f12d7ea968d92968f064c6d7494d968e373a325c94d0c952d46038803d005925364a68b5080cf019c01641e583ca2d7c77881ef1f912d7e0f181e71e452d665ac8d371a7e07b469d4b5996b207a40f78d5496b335940f58d4889b7136c1fc8b89242d1f1664d8ca714be2e7c3e28dfc96ab2d548234b4b96b22d7c5a58d9296bf07ac0f68d9696b337546d081e91bdd2d560f78f0e969707bc6e54b4983d23d025a3c1e91b352d060f48f3e92ab01f402f802c8f6f18bc4aa44cd855e0c8416344ad8f6e133223ec4ad08f92cee305967e965344ec95e4b27a70257c2592cb250e321c9487d4b25a1d61c348764b1f91e2218258ec1a11ba52c6e5a184df099233d258cc4d919292c2e7908b0b03563c1a589c86b18dd2c4631588d895eb2bd412f4b0d8c5e18d412d4b0b83623c82583cb09160e580a584c4df09c20532583cb070f3258dc2748ca28f332bf43cc4b07829a3284b1b8afc96072464b384afd89d213546554afbaa0a2cc40a28cb295ef2cb434e8b3495eb0bc412e4af38ea21d349344af190d2317a275c4eb26292bbe071802c95d717d4313819f0c9d2ba634581d695cf18542424a7795ce29dc81981df1fbd29de0f68a7695cf424c7e781e1203d2a265448a48843740cc7bc821b1f6d2b7e34581d4930f18545624723944204e2182c3050e461c7c4c34ad98c7a17c256bc2bf23592b4e2e28d6c95a3218c9be8e22959b05240a649d78392024c110419b83363dba13dcca313ae33020edc1db04f522760ed889c9597076c7564a7d83b629f2564c1db2d7529c60ed8a70958f076cae24a6783b6299a013c1db004d2b160ed91b08f83076c3e0440b83b6102a332c1db0cc9101e0ed84069383076c4e0428f83b60a3a561c1db29051bee0ed86fa837f076c0df40a9a70a02a239ac1db0e690e161c280a89583076c97247218e4202a2028c05101512afe0ed8bd0827b076c09e4abd83b652820e9c1db03a519360ed864c85b7076c16d463383b618ca042c1db01092aee0ed977681e7076c07948cf83b6233a376c1db0dd92ae6ab980a88d6b1ad40544ab783b65cf2558d12d015124160ed8904955f076cb604aab83b63402553c1db2c412a96b0080a88e63076c3984aa383b6378254ec1db28f92a6e0ed92be9533076c8a743eb83b60faa056c1db015912360ed848c952b076c73a4a2b945602a2161c1db05852a4e0ed8afa9523076c9784a8d83b651d2545c1db200d104e0ed84128f4b076c3d2490b83b6242a544c1db2d6129160ed95868d1b076c3464a1183b65aba501c1db24a127ee0ed96ca9377076cb2c493193f602a2492c1db2af924260ed9588919726ec05448b383b651da3fcd42f01511f660ed94968f17076c9eb478783b64fda369c1db26e51b460ed8924854f076c15346cd83b645ea364c1db22e51b060ed91428d671acc0544203840602a20ffc1ff015107de0fb80a883fb07f40544201840202a20fdc1fb0151024e04980a883e707cc05441c7838e02a20e2c1c50151072e0e580a8852f076c14b429b83b60a6a0e8c1db03a10a760ed829c8d5f1abc0544291852202a235dc6c10151195e0ed86d08b7f076c36941d783b6075a0eac1db03a915be35d80a882d305a4054448583b61b3208ac1db0229070e0e180a88393072405443cb8d9202a214cc8cb015104660ac8153065e0b1a025c04b02322c5c431829902ce0e1468680a919060d8c2e2414d80960464ab18b168233012caa6804b02320e6414c8d0d00960e140548c8306c605345ac837f0b8a42640258bbb0656221483883111a15053614c8d0d00960e1405483630b8a046455e811b2412121467b814d19d504660258385015230c413582991a1a47fcb4f95e116b2046404f8c83246a1b445fd829b1ca50b262e28fdc8533012c917865684f755c412d404b809622cc9c58b58812f39c44278e628097343402580a9197609ec43185c5104201741b083cb0ad23bdc19787b319062d644e887f920d2025cb4094ad0f1e5d9c4538e5e84f732ec13d8ef70add09ee02580a919760efc13d814316b2046c04b920f262e33ac284807b0f16435213dc27b0ace2da42b38cbb2bd6050c5ac92a901ee4c443ff82c90f0e54fc7bd427b99760de42b7404b91662d64025827b148a320a13dccbb06be17144598b59009632ec9549311076608fc13d902c809732ec4848d0d06ca1f6409081db25a630c400783b710262c5c1bb82990b520a7480f8d49074e213c91b85bf0176012a14cccbb25a61b445fd8299204d242690387d99976076c9698c31190606dc1af88b316b2046c3ec85ab053a3524b648fac8fb322cc5ac8cbb19060d7c618837303b64b4c4848b170fb2076c65d92d31862320c1b9835f11662d6468685c50236)))) (q (q (ReplayFast.packedGroup 6 0x22acb0b858311e24fbca09811304c6002c0a8817b007a01d42b3898d08c105464fd8f430f82159c2308045078222a2074c3a5024217fc58140dd82061d141ea80dd074a584421240dd812202545ee810305221d6c7a1887b0eae1d1416d83d50a560a4c06e801f02b205540ab85ed11560b343d382d300ea03a4b29823f06d20544152899917cd054650f837513d903a60ab8155003e02dc3e0811313220a942528a2481bb16a404a810305221d6c7a1887b0eae1d1416d83d50526081c3c185dd0bca19c423a881114722be411982350462585c25d853d121204744418019057a012420885150f6a26d45c380dd11860b640a881ef21963b34074906c82a33a2479c8f1d01d30cd416e815081bb0fcc7448f1d01ba03a21f9c1ef07e63b325c3cee503de3e824dac7051592429c85589b51f1d1ed65ee87c10f692c8e7348e391c5626d473647b58f6a03240a481431cc62c8c1b88b14936b064c294478382060f543c1881d803a10ea3c1d3131232024404a875b0eae00b407c8401103a26d42b38782936b0254208855d021923b64248262903b00b45a889e10aba1042200c5a908011f063da867586be0d9463f84d3190d10964da8b0282070f5429587c102060a4416d82930dea2f441e98425002200f440e920b279a17140ad88e8884b23b437a875d05222f4416d82930cea13ecb1384f9091e171447494d1115a2be414883d30dea24ac47c8919047218f4212807502b7056c5ec8b8717392fb60cf8ed88ceb1bd43ae829117a227ec55e8281103a482c0418af911f219d41cd48ed8dea1d741488bd1092a01144fd8abd25d20a0440e844101062be41cd410387aa040c02288ed0b4636ca476c29105b60f54295874102062fb498980451e4a2fc424888ed02b2178c2f6866b2dee0b32476c8ed11f2161c32c920f08212fc602289fb25d211ec32c88f097db2f4414841038e820a445e882910a560f5408189fb17da08fc4954bed87aa0a4416d8759172322ac064811291f323c457c885d92322162081c7590e820a4404c88f917a2194442c885d29a223b433585370a8208fc0818e5508c51f0614883d505b6267c11b8bd087ab0a4416d852b0e761d44b0587c10d7a1ab424f849d29a20f54456c1590bda22b21eac91907a91f064fd8b891fd21f0415e82cd142a2e425f5cbeb1ed206446e14beb8356064c6d34b47968e3e6c0c88dfa968f06ac5a3499983de056c11889990356064c6da415b83de078c0ad83d3035637125f1c23504762f8a5f3c23b173a2f8e1e98bd9170f067c5c34be197c23cea572c14302922b925f0cee3033e3662564c5c51e5a1d6c79b499193222e6a450c5ab11422b224f5c5ab13d52f7e58781451891214e7ab8eed033e36923dac7b510a52f76954823f26212f6e545826297b33ba47a8819f1b412f4e858934d213d2f46040823310ba44a45224bc98bd60f9a2e0c4990b811f2638a8bc703ce3f1c7fc87c91ff52f1e5e39643210a1f1c8404bc7978e43f43e590f4978f1f3c3e490f297870b6c1c249a181f203d44d097350059066e6e5819b20212f068108dcb204a4d347b74bbd964a1a2e345867f03e92eee11989170ebd275e52483a7037e275a5dbc321176701f45bf810b176301540164baf8b02278444148958b560e1498989c716fe161c44a847a870f0cec1c34bad8d9a143413492fc9757023c016428597560a141448cb497572e5c1458bb69753314c5d48f610f9e3d525d4c7cb0f923d5a5d3c5c521852e8e77e8f130e4e4f622f7cb5f03d217ba5c1cd4103d2356a2dfc32b0b7d23ce9628c6090672efc1b18b8e8bdf17bc6c941dd83ba36f21f2c3e102020f922dfc5bf25220b3a2dfc5bf0b5604b408e8581240e20d41c2883308f6010c4f894fe91374a443d245bf8c220e142df889b1122566a44dc3850cae226c1f4938323a6550a452c1b329611e9644488f315ba0e1441a8657093a20e4a5d88850f491c46395871111492b7619582ce914b3ee44529028956f20e44e18ab71d1a20c488348a583c63c521a4c8a5190d0d1e1a48347220d20e641c849f0cad22ee04a88ba91e704040fa48bb812200b2080c3850202222414d487f91e62c140518b4c8e6b10d4469803511750f7e7088ded03ce370a1eec4c106d644ac03d410187be0e141ee887f110a553456e810107be0e14631948b0e6a037ca7f4add87be0b3a058c423016212e23f0c61505b50f761ce87e101b6183c8ea838507be0e743f080db0bae04041ee8a6b14e65534165c2cb0faf1f5c39a488b974a051456e453f948a1622033c53f0a76144c033464182424b1a1b4cb830c81044e722836903de2612080c29307be0e14118823d0476044c4458ba302022dfc14080832aaa5c041b588ab91562e9c0f381ef1df12e9e7f781e31e9504068ff838507be0e743f080db0ba604025d1cba323fd0406080956728a52e8e0aa8aaa973b36440f38da0930b26147224aab80b210ea4e9c831156d044e1ef8aab1da2044c8eb85c928b5044e1ef856705260e144e9900902252aae08083df0215274e555863b09321274230411382264c2c4e9806297373ff485c81e31eb127fe4ff865715221844b444b95847e570a32ed52b03ce07bc78043d38cba0f4a5c8c7c12af51c5638a943320e61f1c83c4b8b94061a348f281d09713008c00a8280970f) (q (ReplayFast.packedGroup 6 0x1c944a04985a14e1c7c8114669a04e42c438990b88043008444d89b70cd229e241bd64d106e415a44dd64d03da077c7ff483783ce3eea1a7c34f11351f863f08384869f245c9ab834f26311eb62d487ac8f4b017cae144b189620b6a2f5c1012ab10d3e948834e897f390472385191c350d3e0808add0ee21e940408385130a2d64070812d106e16941a782c107c10d3e56e85eb110a566a070c3850af603841a784bf022a517c15e4985870a16fc24f87310259256e48b8351220d1cc62c385810af60d3c39845cf8b9e56f24a3c813148924ee2d58a848b9f173c0f781eb205523b60ec912326e1230e29d851115b10fb61f68ca08f331e6457e814c91270524682488f9bc637246ca44ad865212b2445c4dd163115564ed810c8873190c2aa8438905f543c085481d824216a451f481b8c1a46da3dac88f02a11e0e48c88608ea71d5c3f8866c8d8f1b1c43a886916b9148629b8521123108de00582372db6227a113ccbf028a089a1aec1270746464c1ae83588e5b288451746b7849a1e2a33ac7e9113d014e02988588be7002c5bd459d94e2416482d870b2095095e95e825724950c264d98308852f0a5c005895e8a5b16742e04517886a2972262cb11153d12ee0a9815703e91006166877305790dd65a38be0852729645aa81ed03d23d2a148c9d1098502ae05595770059098e52b92c2822304b451b88828017002c08887e10521002e088829105b61754005808103ae48d4b2e40dd912620f2005c6f501ba362c5ee837505220444366800b0c32231413180dd052617141a4cba7214a3b0c28c8afa84c70a4408880dd02721094131829317ba0d241ea836328990f562628c6e86930d94155c35f0691098e06e920a82730c5c41e40dd8522044406e83d514ce04e206ec0dd21720a440888317217e1d6c85586cd2142120c7528ebe81bb221c0888291084a1b3418b88c505b6175c2e9804304c61d5c3ad8153040e1c1425d840117122af40be83c1057a062406e894716361cb433d86dd1356460415580c91cd6120c73242ab819239bc73282ab1c3d12ee9aa852c84c7098c1eac3d502220a4436687570eb6119454685d7007e220421281530976008c07f811d12760afc3eb44bb822200fc0a989ef253a0a443668a8d0c322acc2128293078212ec0488b5089772bec25d90e903ce3a7c7f185191fe512ee33a944d06c631ac2648c6887ab0a4408886cd0eae1d6c2328a8d0c32376a131c26302710f0605594f082730a4c440813922ea486c2c3829322ea4a6490d413982220a443ad83c126261b34200813907a910961d2959887ab0b6c2e98043157a05f423d818911d90f0618b811084c7044418b8dda82fb010c560411187aa2204088417b973626440f381ef1dfd0446088817b04c60254048817c84c70a440bd842507aa1d141e083ab04c51096190823b047e2a2c8c387d282f704441e0800b0bae176c0bd86170922126c2129599059a207415e44258016175c1ea931310920e942c4811d27b505ee08883d50ea21d6c200411187820f543a882910eae0f4c3ad88ab06ea2af4088800b0ba606240bd8a8b15821094022843708ca17cc152899917c505ee14883d50ea20f043ad8b9082230a4c1ba811126aa486a088c29107820f543a8875707a64c4c3ad88ab06ea05ec2d5832103ca0b3c417847b007a04441f981b3086e17ca1eac29109761d3439d87530a2e03ec57986b706421ed44fd918b0fa61e0c1ea86ab14651ed628b84bb15e6127c35e849d29761e0a35bc51709762bcc35b861116de1e0e190950a8ea712ec3c187530016184416747538f060b3c163877109761844aa28af301f61d4c91587a68ea700f43a9873b0e9a1af4355936114663b5c45482f307aa59ca3c1c3210a2f12ec39d82910016175c35c86112c16145a25dc3c106ea0a44149899f0b8a12ec545821d1b16002c0bd85db0dea582c3be895b22165134433836318dd12ee6c583c10522267c00585db12b605ec1e0829107e60dd42e2829311d212ec4cc8be30182261225dc7590975145e5c493da87830f04b1483c1046e002c2ea8517251e59c21e0c3c1046608c41908a6a87830a441198231046e0f042d4800b0baa4dd428b45ff901a29122f9cba509be2e8225dc0cf1155109611a8a8b07e726945ce81ef03c637121eac5370a6a48b21bacf430eb6482a104c3bb0b8904e62d486f50016175c1488b8902721d4430a960b27b504e614885a917121bd400585d70272187416687572c160af209cc3d50af604e414885a9157a504c00585d303122dbc37a85db143600bc0bd8293040e183c5b580432cba218c03a826302160e9415f910b15f60fcc06e82090be6222c1ba87810292206a06ec0dd20bd0fce3e0816d21d2079c7f18fed1e0a3d9a1eac5790aee1bd425b84bb0a8208fcb0b413981ee04e411f92a685b3079c8018ffb0f960b621e0c64d17b50dd685a8df3033e3e5a16cc1e7104610b4684417b801621ec93e415182ae073c58140dd81ba3ae2081c5770af2194447c40dda152426c81790ac80170f54081875b001608cc11f829105b62e42005c1030e8a0a443ad80dd13f6054448c800b0b0e585a0a8c291157a2f742ee88110312585c2a092cd2826098c326928e8017040c3a282910eb603744fd80e9157a2f7443d875705b60f541498ac71232) (ReplayFast.packedGroup 6 0x50dc3148f9287bb135c36b8269005e0f7226bc3f3052d12260348e6b018237ba1f9c10107c7482c530438788ae4fb43a9838687a3218c2e185c4879b29540fb43a18c16293a1c6cb0303ad0e1e4ef8a60864b00fca2985d301b50b8639d875110b1099e1a783e880ff01fc989910684c714f446141e38b56271c2c086810d661ac423d803d25de16ac4e385810d021acc358847b007a01140f186ab2b9a00bc10bc4d70ace4bd20f1d2ab03c61a0c35885bf0cfe4a2435986850d56175416d836b12be3c4a0f1d291064a1ac4355867f0d021a0c2df86b30d0a1afc03d8f130cf219c42f285ab04c6218c41f8bd70f36085c44e94b52be621648c489c329fe0af4368811b14a20874103823f03c63be47f88fed1ece390c387819305c1078e0f18f3f070e3c72131c6b10d561a0434185d50d661a1435f807b0bca098c41a826726262ada133c2cf059a048413343258d621aac34086830d7e01ec2f285c5215e358441a8389059a0b3c133c3210579098e7a790af03c63fd2115c5b51155088e44f805d1df906ce43183e710c624ac30a860f0c32175c41e8a77132200bc0d940e1982603843254209920639220d9c5c5041229a440f85f682f712ec3af81f50c1e23e20b9c7c9178e1f3c0f38fc682b71e2c4cf413d8c4e05cc32740b9997a046c9868ca5241e32dc26f938b262204b4662807d0aee04f443185c50276208440f83e312a63264a7b89a7017104f69c58cc501ee046c9868ca509be483c65b94ab12f2260c4a888c1027a024c5378bcf091104f6988809b152e02bc09e806900da109c2b38c98827b035413882228277442c9c5805c81bb04ec06e883d00ba1ecc42c86b70e51037641e805d0b8a04f42eb881f01ba044c65f8cc30a4a33a414181f50d9a2954534871b0995037609e883d00ba1ecc42c85c50e5203741d085c72892148c93d826702e2079c7bc413d907a0174350829c8277171441e87290af215fc2c3885510262424089895f03ea175c52a881f0e2e330a089c5c506be266206ecb2700b9008e10e83d0802b005414b8023002a29e40fa85cf1276020408980dd027a16942d481bf0502011409d413da6ea044e0fa808109761bec1668ad91509020e089808303ea12ec99a8d8b158e17941668ad9057904ee8858afb0f020f34a264113810607d43c58a9d027a03761a282cc8107005414b4023910e300c27d859f110e2d9c9db9317157a484c06e801514f2020c00581132b86008c5a1815b115613d409d415b81020454371893f104234ca089c59f0016044c45585bb010214cc08a4113a42613ec55e800b2b86167c27a87470c96044c04081151a3e34946948d2b1a4222bc696402389f6167c4438015157a484c53c869f004613d4a09808300161d1c09d8081296a045209dc113133e304c070c869169d020e2cf888709f62e240fa8b590102045416682cf151618ca011c59f052622ac6bc800b0102045200ac023002a249401285a916b202041668083158e14fc2f280e08107008c00a9235124900560118081069e009400a82cf059a2a2c1f3402580460d3c0014023810607d490c8759020222ac41e899f0b8a197440f80250276008a012c1f501061d64455803d019e0fca011c08303ea002c3ac8741020220f490c899f0b8a197440f8023050200940ad8a2122d9056e0ad81132cca192a0add27908e602ea012c08303ea002c3ac8741020220f490c899f0b8a197440f802308760a02011c17b1156006c0098023004a01f4a1a94f1022612946168997045608940f78f6a810729e456e81f507a6002c080883d133e48642e2815b0cba006c0098023004a01f404187c7103e044c61d8bc5013e028c5b18cff04c601d4670806d07e5056e56e81f50202267c41e83d314f21714579865d0f8e207c5678bc502b616a455581b303de064c0f18f6a836707d40058c3b036606dc646838f137506ce0fa8bc5001630ec080838d1db206740b881e5064a31920adc3f303ea04044cf85c507a606cc0f2815b07b2040400589f125ad056e0ad83d295e72b740fa810113f60a04022861d059e0f644954add869e000c040875f0f164cdc5744a79865e220453c4ad9803a00544b78b88956715ec2c08121171529e653c87f695270cbc1674a8b85da0d14542c2bd0bca075a53cca55059d29c6286928f202615744ed854694d7157451b8932911f2c2c4474a5d80164df22dbd2390b6e5c8a52cc03d00fa2ec2522c123280527ce11291d1094a39dc37047299322017238bc9f30e521c5a519ca3321ee43d4386905288fb123c23e4a33a6764164383871f20b5289681196fd2051286e2ed85e90d9612ea4f6c495008a24924dbd74d01711216342848490b7216c8a28253285526d691887cc934b36ac76e42e7865e0b9a4ccd7152e7d26464319355249508361068df9218a10d4864420d841a37dc21b90c6841b10c4106453f8d9214fa44dc5372ce117ae5ac88ce87c302041edc94715250d5e1ab86c8869f0d3c1ed810129a50d3e08083e1069e0e142f5889a931b175416d489b871e2a72442cd1b03da344a41bcfb303ce408a1a7c88502020d3c0fa8385073a0d3c6ed8101069e0cacad5838503ea56a416545d7913620da165c2db073a175c165402183ea0b6c52a8619004126160ef8dc492831c9453481ed03ce1c747d94725930a))) (q (q (ReplayFast.packedGroup 6 0x354484f403f823a00b201bc297006e3e4c01590b9007e37bc03c90a9019239ac02a8243273e021c3a2951108122982043c0371f2600ac85c803f1bde01e485480c91cd6090c14f407983fa3cc401590b905763f5c6b2874700f239ac0438e5d213e0f8c940408788ba114485893bb213d01e602a824309664e7a01fc02b2172359406780c1215239ac3a382692712584c75592a0806f00ac85c8edf1bde00dc5328488806f00ac85c8edf116237ba015c037204e07c40158def006e0334813402b806e409c48086d7005601e41c2803f02a6296403e817d2a2258dca0196c3072e088203cc1231f2601e402a8037204e03ac7eb820f0cf600ac01f80870dae28d406c842908a242c4334909f0bf204f44ae847f02f9048e0158153006e03ac03c8a5900aa00fc81380871aca557416a856701ea112483a95192cc6151c12882fb21260d4c7e083bd171901e601b80eb1fae00ac01f9027010e3594735807902463e4caae895905aa10a422890b120ea427c2fc9423131e26548c7891b284a0c9401082d10635048e73590271fae083c33d808700561b5c314968d1d3a23bc459892f0cd21b72075c02b03ee00ac01b902702a6031c0b08e6a810f021c01bc0370055021e0438e6b204e170c01580eb20ea0b1485d8ebd024607dcb2e86cd08fe3a9484f412381d641d40848107204e021c36b8d651fae048c85881991f260164b318af52a31048e07590751d7a04240158043020e0b1485d80871cd635943078a5510521f948e88e2d2cfe23dc84f842904dd03ae0158043204e021c36b8d65035e06b40ca90b11bde3e4c1e694550c6a5574a1d825f0ace03ec22582ff0a8d021e01580871bde03ac01b902681d7010c0d8819721623e4c02f945b01fe2552043c02b006e409c03e815314b2048c85883cd1fae083c52a83850dae03ac0434123807e03d402a80750ace35940d7819920ea3e4ca8f951902460bd420d940281d700ac01b803f02a6296407a805500ea159c6b2844b0a8e1b5c01780ff14c22fbc426825a810f015401f80752d8a5784a878a01264d00de1f9829703f900ae7988225005600dc0438def00aa359406c90b1032606a41ee8f92810f06ac0d1819101d500de01b81f5044a05940ba80871f260684049895483431a9c3d2408782ea059411281a11bde021caf041a1806e409c0158f3129d2466c2524087806e05940ba82250976409c0d09093042a18a40fa802b1e62359452c950f094612bc04384970dfe427c8d68163068a2364b5a89710ce21b920d0c36f019a37bc52c81232bc105d60b2803703ea409c25d802b044a3cc436b8207048e092c0e18f9321260f0c0668def14b2048c0ba88e7233e236c47f8163051a427c8f8866882eb409c1e1838502ea2b6c0a2837f005e31ba0b2c225006e07d481384bb026a058602a843b0c9904d60668dee810f021c09a834b129100de0b080371bde00ac1128f3103420e1425281f311b23f5c3158f9306860a7c8a8816483430fcc14e890b14c213ec27a82c282c33cc401b8def006600ac112820704763e4ca1688e711b61294291815f892a01145604037844a00dc83a816102be002c11d823f1f26424c16b8b1715fe0c041588a5882bf089402a802b02be4e7c3ad816589ea29820afc02b07e60594858829d02bd05963ac829e82c3089402a802b02c2036485841618e0a1b5c1f9802b045a42f4565815f9e6217ec11283f302c2236414f823b046a3e4c3158fd6806f0fcc01582251e62359414b8ebd006e057c382829f047608d47c98fd70c5610f446c92592161057e79882251d7a00dc1f9829700565444214845d216217ec3108f768057089479886d72152135c6f78055005605940c783f302be0a5c75e90b1221e00dc2fd862124b2238c4b9864f085210bc03a8041213d063e85480d3204d05967988165204e07d40d2818d21623a5c7c941659e62057c85881931f26055411d944505de28620afcf311d7a00dc1f982971aca04241c3909f0c0e00f4a8888290fca10a41e890bd0eae0aa485d8be906cd00ae1128f3120ea00ac0d081a9031e03ae81390b1239e3e4a015c22509ae37bc02a8f311d7a551401b815f01d6171cb7581652176181c84f93ed0082147c01580f5021d171e26b8def044a3cc475e803711be232452c877b1d7903ae0af8f311d7a00dc11284d71bde015485486d72162443c2fd86212dd2237c47182cf119225cc3278429085e427c0208617082200ac28a80d701d5057e7988ebd006e551411284d71bde42a436b803d14b2035c0af90b1221e17ec31096e911be238c16788c912e6193c214842f213e185c208851501d5057e0fa83f30b8e236414b815e8b8f463c8cf82251fae07d41f991cf1f260a5c003415f82be3cc226bcf3109ae171c85486d72162443c2fd93fe8b8f135c2fe9027044a3cc48e78f930b8e07cc7eb45c7832200cc31588d902bd135e2fe84d7204d170e0618dee8a475d4484f44a58f62058c85891f1213d0f7616a9074844b08944809026844b39ac7988d65091237bc01e84d703e63f5c8e888f722ee465411290a907ba12947c994e12aba0b54858845120ea17ec84f81a900764402252cd65283e0f8e0c7819320ea10f485843dd8eb60f8a112c4d71cd607cc7eb91d111f624bc112867b091237bc252943d21620f74382800b0dbe) (ReplayFast.packedGroup 6 0x12ec0b780070b8a1c1401580011ce205941098bbd170204840b0848a813b05bc0038037005e1714382802b013a05d47388165216e056c31382bb08da0b220bac09d000e00dc01785c50e0a00ac3a2887b111222048058049027a189c06881751cda07cc2368fd882eb013c73381f31c7e087c5c084e50e050346715804f1e6501e601785c500f202740688745005e171404e80d1110221ec00380370e0a01241c2900b027a064c0a3cac91c563ccc4f981c0827b39a485990a713e607cc7ea40d198463cda04ec007006e00bc2e287050eae1d643a090c11ce242bc02489f3034101e6017806100f21cf4030802f00f21d5401b812302de001c382802b013a3c24a9b9029204618040ba847f09064f8c810409d831a188c71540798b8a5da40004061a7a640940c68f2e800f00dc017800700f205bc04e806103ea01f409e800c80c300bc01b800700f202742e28705005601241c280d12a1e128c0308f372182051c4d594571d8503460b782a50eae0ba479b409d82de1714379809d0e8a1d0479b8193114501e60038037005e171403c86f304aa3e643a2809daa1e003203cc007006e01e40fa807d027a003474b806e80f3001c01b802f0b8a0124068838500c345443ab813502ee0a92003c037005e1714015806100f201241c2800701a245443ab813502ee3b847ca8f8f1f2236b421b809c82ef01f4a228e871a9a0d0c9f7858325b903467cc944500be26045208b9480930a5c444899f07f62a72003c07900c200bc2e287050056034400384c10eb61d6456490c11bea228c3398a9f10062364471847f12e225cc0a381bd15d5001e068807900c200bc2e287050056068c3ab8177000e19cc0248529043e06b40e0c1f31de506b63398529043e06b40d8c1f31b7906b63398529043e2a7c40188d912e2051c26481f31fa5068e8608df52ec606860f98fdc800f034403c8061006e1c14015939f03e6128c0bb8147135626a48ca8319000e3f4c7798fd511c236f20bbcf33215642cc4708df0828f19cc0d140d1806e250c0b7807900c200dc01780d10eae04d6a8795e12a22159c4d3841b08c203dc2be89a3109a4aa2068c5c515a61d74a8781f32bc254444fa85670dd2197c07b8a1d12324a1203cc061006e00bc2e2802b0de61d143a0874704aa3cdc0ad88a3215e3e64470885680c300dc03086f3177a0ed405d4061806e07d40bb807d005e048c2e28705005604f406880610176570c251804900f240a40668df080f319cc31480790db6372c55a89aa80c3051c01b81f5005600bc2e2812302ee01f409e80d103821c140ec867103421d84a8e85670dd24e7c09a801100c211fcb4e9514834301f40fa803703b219c4015802f0b8a048c0bb813d01a2070438281a1273e04d423f94f70a01068633885d50e0a00ac25186e909de5474974961d11b225c40d081a38c521b6a0d0cdf121664284026851682ef01f4017803703ea17140bb81a1027b12ec4a1950f2bae54443b086e90cbe04f20bbc6f304aa543c7cc8f6f1b5a1d0c0bb41a1834251143bf893d2e524b720d0cf6f019a36b2068c7051e6e3c246cb804d00f23ccc3a180d080f319cc03c419589761d8c3af8a0b0a0100de9aa803682eb19cc31486770d4900de37a95f9295e002c0fa81750386071c04084bb04ea09a40498195006e1d844f78a150342068c01694f725ce4b7c9ed41a38dea57e450a94af0016007408e951b016e516c8ae8261109a57ec50587fd05bd068637a83c1023a04b42bb95f7251206820cac1750016024c0fa808109761bd4103802f0e0a00ac0ca853d0a262b4c6a48d6710c200b43aa8673049609140249525164624e46a3419582ea002c04984bb13de05d4005809304d207d40e38081097628540ca81a30ace0b3416794f7124200b46c181070892036415c85470c3a1ef42f841a38dea00bc0ba83850016024c13481f5038e12ec2808c0f0346297430e891910c2092c0cbc1970ed1068e2e287550691065601781750016024c134827503ea070c37a94af001607d404084bb032a14040cb92e714ba1da40d0d511049640e20cbc423131506562b394f70ca6220c01682c12a3505d600581f5010212ec37a8015128e52bc0ba8195074a075c2ea85e5032e27b4a6889bd0f4d065e2ee800b09761bd401b876110f6528c39c959a832b1bd404089472bf2002c13088610f7a514c94741758dea002c0fa8081128e52bc5ac80150496494c319876f10c21ef40ba876113da1bd40408947049621842a285370ede494cafc88dd295e002c0c785d503b60484b90864d0219063ea5987a682eb182ca5184070f4d05968608e711f32013e027893882c30e9c0a0413d83b2246470541358c020b8a091c1f5010200545ac878b14062a740ea86c1299a17542f28ab307124e943d340eb925a021e34681d12b36022c9d24079842a14a201bc6f500161d8a018c0bb169e39c2015c037204e240401590b9010e03ac5308743006e12cc9c4850708fe10a40188f3103ea2994127962d0f0e12541528078806300ac85c8471010e00ac85c80eb14c21d0c9c48037092a29947c9807d204e213c8498fd7041612cc23f84bb00622f4c6f78a4514b100c6043802b217200dc8138031026903ae01b90271202484c043802b217212cc01b902700fa500c09a4087831e00de1f9803680f3)) (q (ReplayFast.packedGroup 6 0x480c2b38b690f26481c50388a715d905ce00180830b56218c403883f279a1844547885903c6246209dd4b510b2270c48c4101a716020a025c00301da04ec001886301064f3440385ab107e1de4349804b020208744388cb5192e57bc65141018106201c43192008097000c025821d0106201c4318101240232ca080c003279a201c2d5883f0ef21a4c64a8ca11116254a076ce3301070874001808300ba1ecc27f815d0b8a218c2b4970301da05cc410886b1dee0cbc58489d123be1e3c5b6896110fe04020b9c003044e01720b7c003025e51320b2c003289903b6001805d10c603b2080c5690f660cbc4e891df0f1e258445385051cf5020e001814d00ba051477b8b3480070404041834f2432000c1ec959905760fea04ec09d010f05940b780871e6d05be0bb856a82cb00040bb9058820304041f2413982de3922080d219071e000a043c1eb0055009654e899e8007000c3f08003122e000c2df81650656224432985692a15000e1958083000604049e78385004a1bb41e282ca804b020c00193cf233204041c291d32a860a6c5f282ca800700941958083000604e41c28101133e17149e788910ca60b3c16385690ace45743b583d306c61b3a012c38502720cac04180030202267c11593cf004a1d648e99543078a021a09cc083020226749e34083869e47f2013c027130a3752013c1e703da36ea001c083000616ac1a78b7c8007000c013814d070a04e41968267070a020c013814d000604e4196899d07c9020e0018027029a0e140b98101010604e48f1878f2916172495c4083810605ce001838503ea099c1a78a73065a067a09ccd0f14f600c634d802a8007009c001803102720d3c0a683850b1a17141c28a7314aa20cc3228a68827300c40018027029a0e140808a7323320c5c19587150f92191441940f3931a2b1a018c38502ea000e1a780310f86009c0a68003070a2b1c34595cd01d71c5c5194003800600c601881f502020c32041c101279900c601885cb02024f34013814d0062172c08083850f8603ac4cf88650b8a156c1f890db16ba0e041b483d9072a07946308311106500c6013838505360e143ec8021069e063a013c34f001e03cc1c2818b0016009c01887d9069e04e404188330622466418b832b02e6590a079c0270316002c1c2834f027203cc3768a7a81e70e143ec82c90dda03ca0cfc58d14f617120c7c385058a0b6c52a85d5179216342eb85c50f8e29a20c5c34f07d2009c1a783e70732054c4de8385058a0cb43ec858d0bae29542e2881f14d21f1c6874027869e00c41c28027065a062c0fa800b07b20da486d889883170e140ab80eb00162b1c04085d50bba179434588a10be619ac3b18459089e063c00a40eb953a0e12013c419004d020e6308363187d009e1c280830062009c0fa8895010f0e14a4587710fad009e1c2808307d2002c01386c901d500c61c290f9069e0e440188083033e021c87c8031033e062c18f834f070a07944cf83d30f9e1714642889506c6343a0cfc31f0831062e1c8834f063e062a043c6c9004e021c0e9418b8b960e140418895291622448ae4031863e0d3c1f48153063e43e41a78391072603fc1c281390d9a1f6402182db0c1e18643fb88c523fe2da452c856705e60a042d491250062062c0b98bc705b2590a0c5c0f3169e12fc68140318fee171438a803082ef07b40c54175958e17545e1416f9ca6079c71e416594e6056e0ad812304d20d3c1f481650d7a0a6c091815b07320f920b2c1230b4e56ba0adc32b024701fc3cd8a9280ff0594b13816f02b620c441a826909261afc14b849d09324c4c03f91070236048c78980951426580c33693d90286454a0b7c16502b61b0cb1382690b4e1264403883f0f2605bc2e282971e260f3c2da8799160e2a3c4b0416f82b6589c13482a11df9059643e852d02b5058623b95d282b709a414b81f481a32db4068414781ea00b209ec49903e9048e0ac82cc81a32464b9340c586de0d4c1be40a5833e1cd204ecefd122e4cd4b7a40978e62256a03ccb8315a5013e82581df1fe9012640796fa806f2e147b74009805e00ac0038009006e012443d888905be1c14a90874520160a5c0a38297027a013c6f88d851bd627cc0d8404f852e06ac3d888e312e6013c7368e67086e19f2027c04f018a42aa027c2970f6223644b886730c421b7405186da809300bc0074037805e22040074009806e00bc2e2804f00f201244408f99014a50e40049669164901e6403887b2e5e3e643df805910b5012601b804900b20274a158078809301240278007005e17147cc8ee11c72222404b8f6f034a3e443aa8502812f17147cc87050e8a402c14b80d08093013c0038037005e17143828097014a1d1443d88891102402c024809d1c7203467ca8f8f13e607cc7b2409da87250ec3df863b013a585c2bf925f0aba4ac491940a58b8a3e6476f94391302027617882f9058d025e0278037005e171404b8f99287200240b38b24812f00dc01e804f000e025c03c8e39018e3dba03cd43900125824592404f800e00dc382802b00f20274091803d02b6025c06880a5009e031c81440a59cda02947244097805e00dc091838503ea020425d80070b8a1bcc5de87430242058413481651c92399c04b83c328150596609814315aa028c570415b805e027401b81f50102) (ReplayFast.packedGroup 6 0x3cb481190ab214e069406685fb1bd654442149423026b263c4b8805500fa1c1409a820706f246bc37044898ea21d3c1cfc39f01a6031c733439f8c4a408a0d2c74f0e920e7c0d280d3214d0e7e948874f073d075e8119025085e408208fc11f024226340eb44838e1a1c1c81244779b5a3e3421a8f9088e340842f3903e80ef119403b819e824b4a5c092408d83ea0234418858888db04b4a7b8a6f1105112e2d58932880f49240cf43299daa272c07c81a0860f106c0cf41cb942223b40e596b485670eac19480fb060e15a43df82b281572dbc3ca85a508960b142ae8a37241e047408f858529a2185c5b68a71142a1ce40558d8304d2127420381db0525112e2ae85a5146e551439c926a887f2c840cf420b8d36082a21ec55f033d10665b2819e86572c2418e84e9065502e61998b248007000c05c40e180060382024c0030091034600180d0818b000c06242238006088a11bc003046d102e00187dc850b000c1424409800650521eac00307a9101e00187c08807000c5ef43fb800619d21f9c0030f890fc60018ad087db000c57b43bf80060efa1f5c00314f90fa600184ea84f7000c13d43e780061e621f2c00315f50f8e00183ea87bb000c2b643d98006297a1e9c0030d290f460019774878b000c34443c1800623a21dec0032efd0ec60018c1e8733000c2b8428780060a1a1cbc003142d0e56001972686fb000c1be43938006298a1c8c0031c450e3e0018aec871b000ca4d4387800656421c2c0032a190e060018a8686ff000c5cc4369800627f21b3c003143d0d3e0018a8e853f000c14f434b800631321a4c00317250d0e0018b2c865b000c652432b8006328a18fc00315010c760018ca08637000c541431980062cba18bc00318890c360018caa8603000c63642ff8006311a17dc00319650bce0018cb685df000c44f42e9800632c2171c003197d0b660018cb885af000c66242cb8006329a164c00315b50b0e0018b968577000c5cf42b9800631ca15ac00318790ac60018c688557000c63742a1800629b214ec00318390a660018b78852f000c60a42918006305a147c00318110a360018c1a84eb000c59b426f80062cca133c0031669097e0018b0e849f000c598424780062c02121c003167108b600183b08457000c65e4227800631d2112c003189107765af85ef03ba365a107c6ef2039022e00182972c4e083c2c382150d9a12740fa849501161b9ca5787612a3a100cacd80148117161c2c0857b154e022c37a9660842b127425d408b8b0e16042bd8aa701161bd41c642138aca57fa107c6cd041e12740ed81f50102251a107c003093a19845d6829716b104462d2811084170d94015415d82ba07c6232819e83d704640b941e5823624a40f2803d261a2b020f2c11b254e24a454d8021261a000cb4e829703ea0f1c08d892901ee2b045379211084e4a3c0cf85790b5615a414795d102b90086010811b12524e540be4021800603cc94881db05b6186452a802f03ca0c8425680212215079600181db01e64a440f2837d076229da0f2c52b02a600bc4f5808901e64a440ed82db0c321b34a68802f0006175c57d878114fe0aaca2641db80060a5a0b9c5db02a622b206fc0df02e50766b958a4883a70b4c0cf41d18dea07020e1c4732512067a0e0d1f3074a582455c41bd89ce56b20cfc02f037a067a018c269093200c20dec149000600bc0cf81c1000606f49ca8c8e837b000c017819f09be5a7464981bd1932488c62087af242216ac64d88670f0210fc2d841c1828a2caa0dec003037a3bdc59541bd805e05140cf41b186c600aa054c3a32c220e8c09080a9056a024c047872c833f067c63b8aa10362275c59e41b18006050c64a419f800632540cf81431679067e55081a300064e2c66d8333192a5a7477b819f19b106b61b094df04ee48fa0d1c0ff176e4c420d0c0931755067e63b8c4f2d5233520c7c003113e003a0c5d0231b9610c48104177a04a404418e819d03523dbc1928f0882eb01847b781a51dc105ce16687e9058d057678993d9086e17bc03b413b8242571a091cac703e9044e8538f2d0e063e3a080d0a51bea10c485740ed8006513410e81492a52129a06ec88315dd0296090882a8107000c1f684df0b3501fe3d9829080bb04642b4855480a70134052404b8006020c025805d00a6048c403886325224912029c00310c6020c02e804b100e377492286b100fe2464029949480ff000c0a9815700fd020e001886301da04ec041879d0c120372041c003027603b4041815d00961714431840b01ba1e3c0ba811302020d8c0b941758b5204844098651262628fa0b9c003162631c2080c003010604ec0768863081603743f5872902ba012c0808173296a290c31a936900064af42c394b50b52257c04a8909134105ce001808301da218c20580dd0f1e012c2d4813b02ba18bc2f893131652046c0b241018006020c080413b90c61ecc1734101912e5132076c2690095020e025826910c6012ca6e966b0d86169c04a80db155e056a025c21d020203b4025808910e2020a044c0032215020e0018101167e012e00180830b56218c403883f0f262f5c08080ed0b424f34308804b023604ec54889610532024c282841d0c5e455c23085330a720222080c003151e020c2d5804b10c6201c9e6883f0c2204040b9867f1232))))) (q (q (q (ReplayFast.packedGroup 6 0x1b607a80fb020e068413e817680c300f425d80711106159c030812d043215d4b3140618ace4c4cb31819d03360b1425a819924ad002601781970a01001e01a8135097628540178053000e023403080092bc202ec3d280ad001a1d5427992fd033e01b423b8dcb033237b2030c0f501f229640d080ad02fa1d540374009806a04d425d80092ab62eca004c03500a6002403e802f006a04d425d8a15000e0f9404680530086597497e82c524ae034c0308199096a255408e82bf2a35034e3aa873d161a069412d832128a501f60178035026a12ec50a800707ca02340298251049607d497e82c524ae12d4069819900c21d5475c909b0a3242b2030c0611d75001e1bc8035026a12ec017805300fa02b40ba8dcb02c60f14280809314ae042c56b800682eb014c09a8035097601f40568755142a03348128163033e4c5c06c41638ace109a03ed2a900fa00f4a88950f28ba159c20d884d066104d6029803503b607f4004411381a61892064c01b00fa0492056c1a50915018684e85192169017e6e59021019e408c27c8755033e10d4812405380c24bbc056802f00c2014c0aa8153031628a2029c3bf006a00bc40389c500a602b41cc807b00c200ac50a930527160234064866d2b9a467430582a90ace246431a89c724ee0e540b194f70b0a5c045ca82c50019014e01780ad0732018401a847f04d216a404a809103b60b7c25d8dcb1a9210ec4ed80cf00be408c7b78495091e014c81040ad805e01ec030803509d2044c23f82690b52025404881db07c60b7c25d90231b9635240af843b13b6123c810805f1ede014e029902514aa04d43378447001a07d4320884d015a0232089c149005e01ec030803502260efc0ba815502a60d9c0c5c52f054905d62d58145029200bc015938b011a0fb40648093011e19b44ed846c82270184977407b87860532030c03d006a218c0ba802f031601841df85ab00f612ec5ba805500b24c4410c808c80f7201c4e287790b5600bc01e806904ca076c14f8269040e2f74046808900f6159c0388b7502aa55144e39261249e0c2c08385810b0a0f942a781130982112428285470e021ea4aaa87d5013622fc4ea411380f610a4230841b06d6429c322811280f7067c284807b0c92429a030c18b005e05d408c806103b60a7c1348bdd142a02341f281db04d215a408c802f007a06bc21981070fd21f8c5d7812d0aea151c4da87cd083611141b584b5214e064c79641af83b6023c01e8059110600b428980f51cae556a030c18b005e00d40ba81f5035e02341f382190efe01820d7c18b006a07d40408569023205d401e802b025e4c4407b83b314b2517402a89650e4a556c3f189b6831700bc0a9818b011a4c4407b811b14b2546c15f955a831708840a9802f006a05d401e83e7204a062c1df85ab100e112c4e282c508da4044aae819c831708840a9803d035e01d439c818a8443076c0fe418b82a610ec3cb802f03162b041ce931124ae0f920c5c153031506be02b8ed4835340940638e68833b06bc0ce8f6e833741cc80881991f0105d601e8175077e14bc33685ab00e22dd20bac1190fe21f9c0ba8071059e29540c5c9cb034105d63f887ef007a49aa0b1c19b23320d0209ac7f106a90326144813505be409438380c904aa40a209ac1db053e07f4152823b047a04d43838df1018239b209acded018239a2064c71f131100d601a83a901920b7a06cc435204103261d4802f006a4c4409a9291011a0f9c724806101921b14811406180c23c246a48e49204a3dbc06481a902c6408a01ac035075204d4948802f03160154a8883e71a9203641958221029205341fa9025144a09540ba43f5aa22159c01e802f0c120fd417794630a5e20c4225936887eb54442b38777023203d452c43e787320a241e1c14507650cae06c90228443159c017832b07ce127421d8e01023214ba0c5c06f001a017ca2d912128d103666a48f0900aa036481281a902ea058e16a9010806b04d43498863006a0154017808d025e046cb4e83b302c60d9c1bf82c30876249cb2794ab069204b44bc85ab12a223941fa82ba82c700d4017808d2d3a0f1c09a812f076603dc08d83a9051605245148bb514b2546c92b82c12ab502365728408806b04d401a83c7005e2dbc085883507f500d61d4807d026a4a440c584990912024c0fd8035019a344c6cb8de91b7a058c46c82210b5620c41e1811b2b4e02321e1c02f081205241cc4221819a286c73084a30442379c1e1802f0811128eb6b884f1b5a18ac6f840358316126424481fb012604d41d4807d25223c246e590211f5a058c46c88df1192128c50d8e61006a129451091092dae213c7b7862b205100d609a8e610c12199c3f38034894b40846e59025086a067c25295fd0b72569405b44a5ada20bba251c835006b408401a8ea724ae03ba244c3a9026a20e432b83e3106a04b4703925702360b0c0a18ae283170ea403e81350316067c23286090911122e4b690228913062c0cf84650ace118c20e841b083e199c05b87f126110ea60ed82008317062c0d2c0d3019a37aa09ac48900fa1d443a787490e6e4a440d280d3019e3c246a490251b9600f402a95110ace04d40d481752022055408395192cc60ea497982f4826b544421490250bf640a43108705026a193a0d2c4890ea21d3c3a487372522) (q (ReplayFast.packedGroup 6 0x68419381450619020e1da801f843a020c02581e50106007c08d80090096218c134809301ce5a74096928f084e15e42b38859181e1d1c1f940e7826a0f0400f80830012012c134809324460de4988969d00ea0d2c1c88721288a109c454827102e2159c1ec8f72803f020c2e2881f003e04d4115800924460de411283910782109c3fa80e18ace067a00fc135003e020a062c135018a090a041c08310c6012c6c5800901c10316062827481c3012c431928f26aa0e1a041c1350b8a0e441e7816501120f54433826f0642100c23583c080eb0f4c03a8cef10d233b203ac87512d1007e43380028013007c01e8107026a0f04025886302120c84004805500e201d4070838f135a020a070c071076a020e10e81350722067c09a85c508060594044881f0fe901d602c8055003a002c37a933528b252d41308bbb13c22cec1e6840080130c84084801f007a041c025886300ea002400586f5266a27bc28e94b52826546412e8261122e039c5dd4009807a01d4034804b11ae012c00496050876087409a80e107820e44138808301aa22f4486840302ca022492180c590ce09ba00fc03d020e04d4025801f02b2055c03a832102e60b4c298920f28365a742c289a72826031400586f51229031609a85c5018a0e3c0708e73079e020a09ac52b009504c61af8365190d03be2f286af0be503b610e82e280f70b8c1b182aa80bb177402e807b28a6057c09a85dd0bd217940fa80ef14561a2c02e81310d0251640d085130d06078c35a85890b3e012c04985d51e4a162c9d2808f02c6500c1f28561295a095c26087a923a655ec044830b094e0e6455680ec82c7057c09a85dd0bd217940fa80ef14561a2c02e81310d0251640d085130d061ad42c4859f0096024c2ea8f2501660dac2828ff5209643b486a8f4f1f462dc40c68b1082bf17a4345805d026207d434080ef28b20684289868303c617742f28a2b0b12167c4e582ee826b1774345805d00f604d2063ce7f018e412a02ec5dd0bd217940fa80ef1456024c2ea808f0d6a078c02e928f077e52b20a7c05d05dd03be01780ee826300f4a2c888281df177403d868b0bd203bc0988a59026b514c12e413181de07d421281e300f653fc09886ad065e088a098c42500f6179407782bd03ea078c16685e9142a4bbcabd40ef8bd22b62072c1f50d021a0c989858880f717942ee85d50bd2294a029c1f5002a071a00cc88f114a3c8458e8d9e802b2d640fa8081097600bc00c8b4b002a16ac42188a10f421e6c08a8053024614fc2ee80c102360224947808d13d61b4c333963900f5014e0fa808116b200542d58115108612ec0e791f3144500560298019005e2d640fa80810a624bbc94780ef070a1a2cacd80e5002a0d141f4405380322d2c01781f50246033c977829313da5344acd801500a6012c043412582360204467809514420e8c1ae8a2f06a2038a00cc01903ea48d4326401983ea19342d4803d005e2d6404084bb024614fc08d888300ae006476a808d2a3a067c0448649029d03be0fa808102460e140ea40e594062acc54e81d5241e0e24acd82cc81b327e40f38a4d21a5035e708843121ad034621b842f1bfe079c6df40cd877204c412340c3841a07c2056d681045a217a03ed405033d01be81d8435208900360ed800c80db181ca444033940a5734068400f8afe161c4e9400d801a00cc309849d006e02b400680330cf21274007406188ce067a019c0ad001a1264019806d01b20184810819f001e003403690251e12372c03784990cae078c746861120560e2c753406d893218243a580379d1a078c32b4033801a12640218615050200cc3a593130c5900ce006849900860a0430a80d900c235240cf862d001f1d3c27e807c801b0b7c061800d006e00cc52a80cd00c2067c810802b204a17d46e58043015a05f44aa8a6508fe125c27b811d205201b4469800f07d618848d287c31d510336056815f05bd030e0068a55015a03640af849513da08240618134806f352406688848067003401580d7024a0b7c0668a551ede3eb4006817d08fe02b40af80610066067c01b821f09ee40a4427800081af003402180ad010259742d4811f02420f6a019c0d9178100365a580cd03ea003454c82de801b02b40fa89ed02c6067c0308b4b1ede00340408ea7009a3c2401981f50056587c46c88df233e232407796d501ca495c80280d70c161dc43db90290c5250b40bc820704520b444d793c482c72d2c7b7804d001a00ac78480330852296cb0f41259b9607846de40d980ee03640668d13024a125c24c802b169607840218dbd023e04841f0411f8102047c29f4125824a04d60158b4b03c259746de41258cae078c9038e8d122e18540ee40d981b213ec9ac9213157a504c16f40d98b8a03340038df481a713e40cf407d8b8a00046fa809d018605f4738406d890640a438f90b280c3372c06c902480bf15bc0ca40539bb60bba01ac53913663a12004c0f70249001e0298035005e001c134809503b6022c25d843b003a002402f82df078a09f4301808c8013001c01a826903b612ec21d802f00a60154038805926220e7c0cf808d0eaa06a40ce864903360cbc0444007805e014c01a81350976285400382df26220e7c01e808d07ca1d543a18d73035200242b3807100da0184087846d0aea0b5410c965d04b9) (ReplayFast.packedGroup 6 0x826043808e83cf021c33241e5810e2afa0f1c0871575078604383ca83bb10a428341d5885210420e7c4290819071e214866c833f11a40cf41b388c2067a0d7c463033d06a6279819e834b113c0cf419d88a2067a0cdc453033d0666222819e832f110c0cf41958882067a0c9c663033d063632c819e831710140cf41838cbe067a0bec65b033d05ee22c819e82f3115c0cf417788ba067a0bac44d033d05be22d819e82cb11540cf407180e2067a039c073033d058e2ac819e82bf107c0cf415d883a067a0adc565033d04ee40f89c8826b00242ec4037806e2a52098c26700bb00bc566405380ba1a1402940a7814e383a097c853133606ac17b41058e0a0bba081c53b2b4103f627e819e81df13dc0cf40ed8e4a00aa073c7bd0a8d03162d5812d0b0e4984927408783b600dc533801480f329a4015902503c23f52028c28324a900de01b8051122e205424986c30d0a52540ab81210b5647cc47a405180a24a440ad405193f600dc01e8abd1106271a01bc05110fa299c0ed85ab006e21040fa80810bfd00de0288a67108a16ac01b8aaf02b627fa01bc051108a16ac406883f0c22170401b405194ce21140ed85ab0012014477e8aaf010e01e4406883f0c220ffc01b405194ce21140ed85ab01da03bc41a81e3018a01440ad86c3092652548f987b50e6223d2062c0370c12184c0739495018a141497a85372e19039e01b86130c12039a077c0ed14ce076c5ac81f501de1a3c1c440ef94ce076c0fa808116b203b42d59127101a211455380ef0712048420980c5091e11f444d92f481df2d640fa8aa723e60e941d0931881db299c0ed80ed101620c409140ed94ce21140ed8015122e03b40ad8609006d03b6533884503b616ac48b815b262611ec02280e7842e057206cc57d175a128204ec0090139035e4fc842f086e36fa068cfed1fca10c46e1406f88ca067c06880d700de374206bc42f086e373a068c46501a2067a062c465033e003406b80c501b210c46e981e91b3d03665a4903c81af11940cf800d01ae036421b8b4100dd03664a6800c81af10bc21a800481a341146e98431207903167a481e9208902b678993d9085e075cabc8f0c8157002c0458a030f59029e872843521a9022606c800c81073fb487081e7214d01d600680d107be035c21881e71fc9017e1af800c80a3054c0ab815a809f013c857404b906e536a00fc1672c120bbc191824902090076278819e8037071c02e4011aa0e0592004c009108a012a004c011003621bc00481350006022200dc009026a087416b40098012012c00d800b003a007c4179310803f0074004804b10c61bcc3519210803b004443a886702c9006e0049545003e006c00e804b0dea218c028807501061a0c342856100ba1d2c02f4083945a4cd46c580490dea17c448c8421070e53042c182510ac21d2c1cd4075826a012c431801d00a2006c6c59335003e28b402486f5040e0fc403a85f126aa194203ac8110d2211e442c824b25d5014600f805105b601d4041804b003a1bd443185dd026a081c1f8801f038e05ec081956a8107012c00e807500a2007c43193351b16006c02486f50096218c16d8269032901d6948805080bf007c00e88630096017c16d80ee80bf012c00e86f510c61d9424c82ac80a3218c00e801f00964cd46c5801b0092002409a82cf0f4e0b1c09d920e803f012c00e8207001204d400f82cf0c22182c1f8401f803a081c09a804b0c1e18541f8401b803a218c02586f5296a4cd4004813502360ebc6d896d9027e1df4ac287b90f7a15e42c18811014e28ec290801b0a7e06cca85817a8037012c431801a803b087400e8009003e01442f693111432042a028c01f001204d4b4e9338803f218c025801f09a2002402f83ad00a20af407e955a80a3203c43187b910b2007c02584d10ee2002402f83ad026a014403a821d072200441e0827109be000c43388cd06961cfc188901480bf0564390892a80a309a400fc863003e2a240f2804a803f087400ec0c5028a004610e85c5003e01ec00e80830096218c1a780110dea36c4b6c813f14761ee4408801b84d2017a008c8630096020c2e2801f00f60074028834f023602aca2281830022006c39140ab826a08ac431804b0106171400f807b003a014411283c106220a1c1c8800904e23db2028cd8b00a101ee098807a803b020c0048863003a117c71b401d843a04d402583c100160e442e2801f001208ac1718225050e208440f83110fea067c055801d0a1a1564adf82011f0902ae00585df101e1ee40c282e11f09007699c82bd003a060c7c3957b1f09020e00f821d05560314041822510c6012c02481350b8a08ac1a78009078211ac14880ab2672446415e4083803e087409a82e30b8a03fc155881f10420d8c1a7800904d2068493980751da20beca63819e803f04d4041801f0d8e09ba00fc0ed10c62a240258813024e524c1d3892b0ade059c2db80ad026a0f0400485c51042007c7ce8f8507760c4411540ad826a0f040258863266a0e440b38171003e23ca041c13510c6059c076801f00964cd41c8812f00120f040449243122623f41c1812f02ce027c11786d723a602b200fcaf10449002610e8083018a05bc09a804b10c6007c99a83910106031404f8167040a04a40049235251e404c03a96810dae1bcca2380bb2a2e))) (q (ReplayFast.packedGroup 6 0x6c45b8155078e251431d85f10f1a291a031c175033a0e2c0ba8017033a018c2ef82f90036019c0bf80e70c72060431d85e30106151a073c2f90a2614343fc81a480cf05d403385e3033a246206bc1e10189019e0ba82d5033a18f40ae849d081d018e0ba801705aa02940ce82f90036018c45b891100ce0e2c08382b10a1a098c10e817280cf0b540ce87730be22f3410a9585109a031476990e280c705d400b82d5033a0be400d81550be2018c2a087bb28a62512031c2f902ea029400b8067033a006c0aa85f10a22035c0ea80630552091417e82f10646151c00c840f0331035e02e82d5033a00241ca8993048a0bbc0d287910b46381a033c175033a0be400d81550be2005c16a86bb1152103c0b180670a821eeca29819e80cf05d400b82d50d7600d40ce88a9081e058c17c801b02aa17c428880a50a8e018c0cc801905e20aa201ac175033a22a4207816305f2006c0aa85f10a22151407d8062802f02940ba819d05f2006c00b8009008a019c13493e31152103c28680d701ce05542f8877301fa3a2c01a936d038a51a40fa40fd8a1a0842073c1970336002417c801b1096518c25d81f5038a039c48c854681cf1514156814681af01140ba819d04d222a4286840f27c6019c00b8009014a0be42f18635031a212c8a4803305de21242d18a6a80cf09a40228175033a084c17c801b1152103c286817d0326019c0aa8a310be21e3406b8e8b1035035e0aa80d7011e00d2033c04502ea067445493e3002e002405282f910961f9c5234049831a017200bc175033a23ac02485e3002e12ec29780290496518c07e404991d607040ba819d05f2006c02280e700ce18d415485f10cce0eac1d788870091039e0e384fb081d019e0ba819d05f2006c48c835d008a07544758179032e0d141a8885d0496221c333806701cd092e24d85991151039e0fa83232d79019e0e2824b00ce24cc07343518af221242dd434582ea06740ea82f900365cec3c140a5868a5a740ba819d008a02921a2c02f01190cae31a835085eb071419142a992322c7a0cec6130c1a0b520cac247068622d418c4175805e05d40ca808c82eb0aa40ba819d084d0a960fa8345164906961e381f4832b002415481a5033a0be417a88b7025e1d6c14f8195092a1c042824195855206940ce82f905ea22dc004812f0eb60a7c1528195046a08fc1ba832b17d636445f68efa832b0aa40d2819d05f20bd40ca88b7001204bc3ad82690856141217ac2a902aa06740ba83550219069e0d382f51afa2ddc68e42f585ea56fa154c33505522dba1c9c5870242046c1c942a98c2e01141544335808a09a40e743318c2e085c2074311873a28943958719216506a60d4805c85f309a497e81531429094e5b0822682d30e9c11340d78ff6065c2a340d1865e4752061c00b00b9029613488a880eb03440f84065814a089a023c04702aa4a4416a863700ea07dc061806528920c44343877502d217c2032c1f101a201dc17c80648187011c94882d500ea07dc03780d704a608bc1fe805c80eb07c4153807480cb0cc4061404782aa011c5d6861b1e4a1b34948826905aa4bf420786372a961e540b185f1033e44ec0328882862307c406880770186202418840d786a60cd411340d181ae03421d0c74529490e7e05e875500c107360e6822687370e6c169439d944a429c38990aa866b07c40618077066e0cd406b8fbe8737223419b83351f850e6602e8b0909d22aa21c8d08721061c1c84441d5887a155c0ea438f8c8e139c872438b81c215740ea43899a9e35543858d56870b01cc1c24387876a089a1c2c07100590e0e2618226855b03e415643678c2a2a321aec87d22890d5607c80828113231c282815b060e292a041c0f5034101d603a808901050d460ae819e814f002402e806109ce231c05340eb81d61d7c02e43418a72150c0d9433186de0cae19b8327ab32089a191c49d03e90c4619b822680830114020840f0bb62852182c6011046513c30243018ece017217bc74909f60272170c59f087a16f216fc361044d0b56182876100b90b4e1a9822685a30c1c0d4918c81fb03f420c42b9818a06ca13dc43d01de16f20a6c4730299010602081ce844f089c017827a856b01642b942b389f60172158c9e11362151a150c3212a89089e2d9814907aa5a7415080092716068c77b8227056a0ae41e893950f5e0ac415984df01c21f6c18587fe858f1bdc02e42bd8d760172159c30105620f444b142ad82be151a155c84500b90aa6134840e84f72e3c155859527160de46089223187e5a7464092a906de03dc9888a750012321c76a8c8528fe247c4e680e1121a109c17282a31431095e0d48307036504c618384bc80bb01740984237833e544c0d74131805e08dc0988ef704ad08de2d492110261053618384b8826300bc0a68145026106b61b981ac80ff551403f4233846608da133c9050bd5098608c82b2803f497400f41d18016074204bc09703f5096e3498940835706aca384257801209ea12ac009120d094600488168193021c498400f8af2003a009c0130191009e013800c82c316a40b040e9840a03a206cc57501b101ee043807a8493059c2db40f381e607da11ec087090908be145840a8453021c4c34223810e2b9a110c087158908760438aa48433021c5514217810e09a2106c0870cad) (q (ReplayFast.packedGroup 6 0x84134828303b6353c1138f130096054c30781e303ca0b32113c269044e08f6304823c844f055c13482830042076c6a78217208e1a6c092802680bb10f40d94021804209a2019c033044d006e00d805c85ef0bdc02e42fd87420172044c70501110bd638288c685e30e7c02e42ef8e0a1412170d68b00b90b46168805c85bf1c141cc41c78e0a071a08fc333023d060e0c1805c814f1c1405340ab8156017212bc25700b9007e1138705003d01ee199807a801f1c1400741cb8666072a166c81d044d0ade5e58226824b049411342b58a560172107c20f00b9048e19981228117022c02e409d813a01720c7c705031d01fe03f822685630d1c11341d1844e074402e40a98152089a012c33300490926124822681e70ccc07942af866623b211ec70504790ab63828a1a850b1c14142415182a2089a154c425044d03a60748226853f133411342298e0a08a2111c70504450a6e1998ac284cf1c141df42639562089a12cc809044d092e1998a9c848b0ccc574423b86662b1a106c705041908d69ba8226840b0814113422d8e0a0f72110c7050441079e38281e6843b2704113421bae1a089a0ecc2270e0a07620dfc1bf044d079638281e484331c1414f41e38e0a078a10ac7050761084e38289be842328f402e41f9947201720f6d723044d0786382839483bf1c143c441dd86660df20eac3330ca5073e382955283931c1410c41c586665ad20e0c705177106ee99f805c83630ccc24641a58e0a07e201bc705006d068657c805c833b2924113419b8e0a27da0ccd2db044d065e507805c832701745048226832326ec113418d995201720c5c8f5044d0626966805c830f4cf402e41818e0a39820bfc70527e505f6382959282f31c14ac541298252089a0b9c7052525059e2988226816b02d41134165905a089a0aed12500b905661db822682ab0ccc48b414f8666248a0a3c167044d05064398226827b203411341399026089a098c705053504ae356805c824f1d6402e41218eae0172088c74100b9043e39b805c81fb1bd402e40f58dd60172077c6f100b903ae3b1805c81cf1ae402e40df8e9a017206bc74900b9034e1ac8226819b0d6c11340c58242089a05fc2b7044d028e1578226813f0ccc11640838146027c18c4021818a00bc0048083012a076c24c84bb0042021c0c380bf005625bc066858d28b2009c3a1869b00b903360798014817f089c1b180be818b020c1138087001a0d8c0138497242102fe0438026814b57a452c40678d36009a031c363004d00c634d81b0804f00bc008402183b6009c0108043004f04f4040806280434d7424c8021001a009c01880668107048498988132e4100c624a828303be07b402e80311fcd019e24a8021004e11c4018802f0122021c004814f0b1900c627d80d3001210d42c6875500f1008624c809100c622cc01880eb097602542d480870042034c077816f05de1ecc5d7812c8043126425d80310106019c0488063005e077491a802080cf599421d40318122018c03388b309322b7c03c80310966543a018c49901222b7c25d80950c3e00c427d80ef09da0174321828311d62d3c09c403181222b7c24c8087001200442c6874300ba0a0c34d8031109e04e410d80cd14ed020e2d492112bc1019e02c84b080c7099c09e4041a472089a01ac00d00de077c03a40338746049c12c814080371d9c1b3809c802f0724113400b84d20014022817500161b540e7400b80ce001600b80050016017400d84e709c213a4019818b06d60c7405992ac806705d400b800b00ba006c27384e109d2001411f8045006609a41b588a9063a0c1c0b184b7057208042c18cef221e02fc16f4033806a005c0058005047e5b6c0194035802e002c02e801b09ce065c0ba8583096e018a019c52f0065006e05a8227002e001411a823f001601740ba935504025b6c43080350c625832002c005003609a4020401b82ea005c01780a5016a089c002800900160be40b2817900e2006c0ac8157023241bc16682ef04d21e8c982401b82ea005c01780a5011e0014004804500160174088843b005a53d406280f5021e0dec19782ee800b006c0ba82f90106029400280d7018238ec7178e7d1cf6390c0c884c481af07cc00b40a5805e005c005805d02ea139c27084d509d204c41348ce28107080400b401b802e08ec0ba800b00ba006c273813100c60174273806782ea0b82031c26906d5006e00b823104720554022800b00ba05d4100801b00b20ad40708179033200d4113835302560d642bf806328a603ec48e406382aa0d540dd401b802e08041188239001601740ba80b5044e00d430686350a1e05d400b800b00ba08e41188201016a089c01a8155008a006c33388f12db500d688790cd066e3fbc7f687071fe1006e31c832b03aa056c1ca4017808a05d400b82d5033a0be400d803500c6455410a826280c705d417c801b002e018c16a80d7014a00d44888067033a28c43f182150eca286a033c08302ea019c0ce806304260ac2041c2f9002e029401a8911020e019a01ac175002e0b5403380d7033a018c10982f90036055402c80350bbe05fc073951903f60c8c365876501be068201ac175033a018c109806705f2006c0aa8a31010601642f881890a22151c01a82f51365020e2a1853b0561019e0ba819d00c6005c16a80a505f2) (ReplayFast.packedGroup 6 0x5a7401782fb069e0c7495480f72622006c213921100aa15dc2d58013007a0b8c06e82ed044a27bc3d7950f27d60b42002c037056a001c01d8005005e4ab40028143000e00bc5068033002e00bc5ad87810a9e001400d8c0d13ce278c4b38975242e57b40708b691629005e003802f16b61e042a78a0d000a006c062812902b204e458a95ed061e1ebc4e689cf27d6243447280e1104e0744582825106ee05c417282eb054603c4066810d002e0e1201dc007005e0aac15a82551a1d00de0a48004806b021c062813d053e028c0fb80cc8067285409a4005805e001415a800e80430cbc1678ed501a2042c4598354800b051401a800706d228540038819007625ec4ba89790caa0d0c00d824f056a09d41cb85632b660fdc002803704bd001600380e1006600ec4bb89570686137c002824706d200bc07d8021063202ec04183ef0956105436b925f0a2652d4693808f070a0bc2010c25703520c1c0c18049031208440104033800e00ca01dc0070686137c1b4801b295628541274005800e05140028033810e090c1a184df0b1e006c15a82750aa616b44bc88e52a9e4dbc0b38396800b001c0a2834309be006c00294d1049e52ac4bd8975056a09d4019825f0556090c01bd47f059100ce0a28033006b0aac1214033800e051400294d1049e006c1a184df295625e415a82750caa158c018c0e116d1001601780fd0009009619c85ae80433d142f8401b805e0022007c26f001b001c004831d04e608aa003c26903b60084007808b0b52003400d8007004a075c1b18234800f003c04880070066039c48281b102a2001c0078091006606c406289050256039c01885a901de124c0c54033800e0084007800d05aa03f43c540078042003c045800d003601bc018803b004a001c16a83010096213c07e950f064e0d8c0894007801e022c0068021003601bc1b3800f004a0acc04e9313000e0d8c0628139220d00c6010800f0116003400d821702a6055c05681d303d5006e00782b3004209fc00d815302ae12ec1a7809d1e26043c27284d303860e0200dc27f0b520094007808b05660034010801b03e201dc01a81e906c603140c9803100661394267830c8067008400681f11b3a35c40924031801e09f4159808c8037006c018809100aa00dc05b401b878a09f4010800f01220acc0068095003600fc019808c807f00941b18006806309fc1358021001e022c2d482b308e60b840fc809500620a440dd80b1058e02944418775031900c62d4800f0116008423982e103f2144401d815d01220acc00484e5006206ec0c38115021e013a01dc0210b52003c0458473012a0b840fc800d0682053402a8a591106032a01bc031262100969ca80248063015421d4025842e009a007c283004a139c010800f0526010c0258081042e003416a82450f161e1c0198067208d0096010800d001e0b5410b8025008a00c4040878b0f0e0914019806700620084006800f05aa02041228025008a03143c3814d0f1609341538491093612ec0768283042e411c6aa8f7920660adc2c484d5201a214416e830918b20d9418b40318042003400782d5004a126c141804b00f21c9c12d905900620aa4427819080630084141800f00961354006825b1f6e009424880ed042e00c41af81b7066e0ba414e9033060e4d9a012c021001a003c16a80ed0506085c04c876d006e01e4025825b0e4e135482c8025060e00ec018835f05d100ee42780d2806f003c0108283001a01bc01e82d509761e1c4b78021001a01bc02d805d004a002482990590e3a031a007c283001a008424e806f001e0554a4a803700b600fc0108283001a1274037803700b201540079495040e085c0d284e700a23c3c81d8e4f17aa3dd401d806d282100de0108283001a1274037803d001e02040f38037005900fe0d980250a6e059201bc513001e055424f80970439003e0108283001a1274037803d093e079c0078ba3015a4c4c78993d90e2200940af8847220a00fc8834025801a085c010805d0366056c082400f8042003424e849f03c6079c0f28217044608a430a9313022e0c44166811b00c5003613481db001a00940328269004245f414180210012000482584e900f500360068025015609a42d4800f006e139c13d4037847a0a0c0108036801f02ac0128269047a00341418021001e00de7898e4f116603040b6400f804a09a403284e900f6001a006d313015600943048269001e079c11085a900ca008401b8161023a046c0069283084622ea006c217016e0154031800c815709a401282830b520194010809101ca09141c4811f0029009603280210b52009405580d704d2022c250847514aa048a055c0250566002401080bf01d602ac07a82690476163205fc02525220362055c2b30012008407582690f161632012c2b30012037c061812123320094134406584d202ac03280bf01ae295400a40bf8b520acc04e929105660274307808b001200842c684a101d617443db80bf049a0d5a055c0650566002401080df0242466413480ab133d036617b82bc80cb09a4113806503b608f401080e9002a183c06c87b70b5202fc10e40e9810208f414180210712005430780e9119d019603281db01cb29540fa406583b618240f381e502820724249849f093a139c01080c500ca09640729451056222cc29d81ae844f)))) (q (q (ReplayFast.packedGroup 6 0x20640028051015e00942cb80cd002e0bec03196910aa625ec4ba8321071a040417f40178b2e0c2c5b985a502c6019400b9691018625ea066cb6f05e500964028597013a430c41289dd13ce25fc0128063276652acb48854916e60bca05ec207024d02be185817900a5029e87e80e920b9023636b81ec8107014408d920f061602dc05f8083100a0dfc1c681330585020e05b803f017a017c2cb80a9051a0a4414b8781019e1ea40cc4001800a014402f800120960d8c0ba818f2086417475984a7117100a601480ef21d500961488025065e003a012c13f075e017c0c4830d219e35ec0124053829200dc02980b502860e1c5824053816e0c2c1b080d113ca27a44dc893501a60f5c0a186d706de0dc402985450f7e442458a4053865e047a01ec145010500b629394a7031e058a005c6cd05f10016002860b035a00b40bf80d7022e058ca5981db0016049a016c0050c1606b416282c1011a002402880a70f2a16940578151021607ec066802d00a600f2057c009002a07d401487b70325029e00281ad01ad023600281ad01ae00146d191f10da900f61c981a88053063c0ba8028805b1844076850d0225001601781ad005a05b4028800905820b14809808d025e001405f80e1007a029a046c009015e023421380e1031e05ca01ec005034e067c0d281a102e900b60d682c102a6042401685410a8a0b140d6802f001200f406e81b301e205540b38157030641ba06ec18d02e602ba01ec02f001200f40c78d8300e252cc07681eb01ba02044cf808e805b06b40168127030e054c017935500120b040d4824110b100b60af8107007a0b14160931313c2220c071802d010207d40a8808e835b1fa43f687df05cd06a61cd958305a506961188239073506860d08f1880fb063c03e41a1a05a05440f7905883371ecc10d407d831205d4183807c832f0c1c0c44075805e01d2002d66d000906561c88004800f00140038194832716740024191800e4c1a044c005000e02220c7c00705ea00120c6c38f0009062e00382808313001400382ee830f001cacb4183800e0b7c0024181800e0ae20bfc1c7000905f60038236814f001c0538004803f007c0024179835a00120b9c1bd000905b60c7800482c310e4002415f800a001c156415d845e00120acc285000905560038a1482a7099c0024151800e08340024133826600120a6c005000e08b20a5c1b9000905063c28004827704ec002413d8626001209ac1d9000904c6b338004825717340024129869a0012093c2190009049600383bd0009048e10a80048243084c002411f83c2001208ec9370009045e0ef8004822b001400381ce8227001400381c08223001c97e410f86da0012085c00703360012082d1bd00090406932800481fb43fc00240fb800a001c0c040f5800a001c0bf40f1800e4c12077c0072b8103b6003817d000903ae00280072a0103a600381790009039e003919081cb563400240df916a001206cd5350009035e0b9800481a74ad400240d1a9be0012067d3c1000903360028007282d032e9bc8004818f47b400240c389c60012060c645000902fe1448004817b0a0c00240b785160012056c26d000902ae0988004814b1a7400240a38d2e001204ec6990009026600388a8812f001c1a44095800e33b2048c00719dd022e0038b428107001c1a1407b800e2d1203cc007065901de003831e80eb001c628406f800e0c72036c007155101ae003831a80cf131c002406589b20012031c4dd0009017e270800480bb13a400240598e5e001202ac86d000901460828004809f001c165404b8db20012024c277000900fe13c800480771ccc0024037800e0014106820a8053058ca59401b85b6005200bd69d001d004e85781c50f3d001600980052d3a03dc9888017003648449c58ef703d615dc16b81a306f200a41a5829d123e0aea009c017007600141c3880506f20ad491180132d3a03dc988802f003648440018577005215444bc88e5029600da01dc007000a0de415a92232d3a03dc9888013005e006c90880030aee00a4272855112f225ec4a8865512ea252c01b878109b6472c1a4403780360bfc14b891f058500a607082d12dbd005e0a48013800a0ad400b8013006e00a402f8386805300dc08580e12d3a48442d581eb0346004c988801b01260cd401f80c3040207f40f9803b005201240908127022221dc216883b0202033c035867b21d243bc1828f4e80934c44b4e801301c248442d581eb006e042c0d18093066a00fc06181fd03e600a401d94450402162c2bb85350c3a012417e81a1041e065a024c0070a1600bc05e807700ea0e1c1b0833f067a33bc67d83f9052900a600394450b5600bc95882c1235a094c52b80bd005201dc03a836106762efc47989a4807f001cb4e8335012648442d5810b03d60124988802f007e4ac416091ad14ae02f403780298c1600a2024c013005e0de4b9c403fad3a48442d581eb0346004c017801b070e0de401d925706c22efc6878c6111e606d201dc02f0036340c5da8c2f123e316a01bd3110d52038200bc005084e00f498880550ae6005c1bc950e802f48442bb82d0802700bc1158013002e00ce07087fe802f00bc11580132622042c5bf80550ae5004e003969d005e0bec18e801b0616484400985ab01c20b8c9f587af24460892009c0070616) (q (ReplayFast.packedGroup 6 0x2c1308e3302be001c76a802113964bbc01181d50086296402b878f064a0a6c5b6825c802b0514123401380060274031858f12f225f447289b9104a04ecb2a400b801a1724001800d002a23ac004828700c6001c00587b30036007c0098613249a0454a6a8019295625e44a88609002e04740ad832f0ff5007e0fa8081055d006e0018015001a23ac14380630f66002c003809f02ba003c0af8017003607d48238d550496020404980888037000c0af81510d26001c04f815d002a0034475828700c60024005808f0126187cb4e809b003252ac4bc898312fa050446089b901aa04c4034804d035618fc03e8f0e802b000c0058007001a005404f87b311d6017c0ae800900363dd46a18f7b031e013c0c4804110f2213c0ad9131026e057c52596c70126054405c401b8016001c006814f288e06140fa930301f500560058007001a00540a7818503ea174c009401582ba00343d980071ede3dc40ee83371ec6072cb4140138f66493407a400b801a4a4400589d911d6005c001800900160a1c0318015003252ac4be89b902ba4a4400380f3002600ac7db805900760cec10f863f201a0a6415f85e080330a5c161817105fd005e001809d029a0a740b882ba802b1494006400b82ba4a4400380f30026002c00689d911d614940018009000e3dcc7b18f791a8a3dbc19f833d013a120416c804905c5004e0069479010a50e402388eb00f9001e001800d11d6004c05a80070246007c14380150522003c171809d0a4a0bec00b815b003603ac197801880373554adf8f78803300344758007002602d400a837f003e00244a780190fce0b3a00cc4a90031005e00183f90006019419a803f031e40ea00ac013016a049a009c0130156000c003800d11d6004c14880ad02a2003c171809d0a4a0bec00a81110086036c0a8879d0995004e0a8800f001a23ac3d98205002e0aa41c18015039a05ac0c5400f9c660032003c00702a200341978022800f001c007819b0019003e003800d0026056c06282050f6604b42ba843f065e0d544e880ab0035001e2d9800f00120514006801302b60e1c0088007065e01fa009c0030b1e16cc00480c712f2003c0628145002605041c3920f049d004e1c38124801f2764006c02f001a00bc004800f04ea4e2c012400f800600bc009800f00c600242c7969112f6252c4ba80010486021c2a99261049e00e4035825e8073000c1b48321027a03fc018c0e100721f4a009c003001200049c582e30aa6017c2c7969112f625d4018805100260d2c08082ba8027000c09f805f028e29041d692e10df212cc0094031805e000c004800100620b8c9c5800e8063000c02f80090002163c030803127160b5c98883792d22026c14e897712ae0362018c0030b1e017c01880090806051413a96910aa625ec4ba806b82020b22030c061028a0c62030c003001200049c582e8806300c4006806b05420554029806080d7488c18c4061a446093a029c003082e11bc03285930a9a0fe49bd8486801b0514006404f831e065a024c00300c652ac4b589788083063c21f8188807b04ec4124039811e0e12019c19f02ea0182012c00300020b5a001c025005e01bc01e802500064e2c027402580060094017814927160242014c0e102f900960a18149005e01ea001c025000600bc0368155011600a404a814300f600cc0d180748067000c18787af06060e1a014c02f00da000c01b8328804b0524001402382320d54487401782720aa41198164800700bc035815501160024037805d295625f44dc897b129625d44bc86550a96164403b8097017e000c03c91c50f020304087851b239604c43e886730072028c3d540039dee00f2000c00300022064028809d002e003c02f802321d6063c0194023801e20640a8969d01da080c16740178002027440c8051004603a484383c90055000e0a2800110320144012800300a6005c014859700c65a444bc88e5013a2094400855312fa26e40248263008202dc046814a808307b409a80410492051c0b4819d0dfa04847d18709051d00a602980170b2e018c001969112fa26e44bc802500022064028809d0ef21e040248149015200a414b40178b2e018c001969112f2239440c809d100a03449b788250f021de4028969112fa26e401482c302b2005a029c59700c6000cb48897911ca000404e881900a6201406888250ef20e5c2d280e680a7165c03180032d2225f44dc8979004a000440c80510092052405a8246809302740a881052a9e1f2c8434025804a000e0248149000501260a48274804b027403185972d2225f44dc8025000220640288049007e034c09580fd0dae07b431f859700c65a444bc88e5013a20149b788250ef21e043e5819501ca41fc0ff81751752568c83e4049813a018c2cb969112fa26e40128149059100961388017818200ea000c0170292009400b881900a601240008387018a0014028809d0252483c51380a6804b005c0008387221a052400bc001070e003c0b380170106165c031969112f20274a6b401780020e1c007814504e9000640c8005015e000401280cd103202bc0008025001e001400b8083828a093a012c00f100a00943c08132804b145440288190456033c0994001804a206404180bd0001009640c80af000a014401280c30a2a1e04115828d06f2033e0a283968187) (ReplayFast.packedGroup 4 0x38495480f7242215d42bb8eeb0a8d006e00b85ab000e00bc0a48a0d16e90066000801501c20c1c00c8111008a0f1c0c88029013206042ea85db004e4c4495480b31432049c152401980025a740138407002b0054043809300320cd41988b6e8033001c00194d1002a021c049938b0b5600bc02f80b7002605240968a0d16a6161444183f90162049c81d4015800e0004001802f0012017c00b93112d3a03dc0598ed5002a05240a983352ac2341200bc001004d0056003800300be02dc0a880a50156411a009c143000d00060178000801f0f24003400d960a012c5a64001800e000c02a8001065e000c0038055000200dc011400b8292001e0068ef7000600bc004800d0ad2046402f800b04ca001c0078805065e005413787b3002652ac0aa824e802b000c007800d065e00bc00a8009000e051418687b301be028400b82912d560984112400f801e009a00ac00b017a005200bc003000e20142cb809d005e0024006856900be002c1328016802b00bc00c801505210066380802f0032063c00f801b0042009402d80930ae500965ab800c804300342b484b70afa476a00fc1db0015006600581db0032006e006811906a900661838701001a1ecc2b4800b087e1fcc11f8102802f234446a88e5137200f4065400b801a1ecc197856913a2))) (q (q (ReplayFast.packedGroup 3 0x1c40864005810e000600b80012d3a00bc0c780150016007c029801c800300049098016800300140938bdd0001001600280110012001c0c490232096003c028832f2029004602e8023003d0006000801080070c54001402587f2000a003c0b7000d008e03380028043017c001401f800233ea00ec0011a09006e1b9800680330c3c00340058002009c0008007002a007c0ba801b003202dc00e8009060e3bdc028802102de1ffc002802d094e224a010c0e10065007e001800702a20294015835f037e005a00dc001004e2f740934019802a05dc0bd8427002d005600a83070026038400c81af00e601c400d8015060e) (ReplayFast.packedGroup 2 0x105c00c87af02c1001e000802f00164e2c506818f000d003e000802f00164e2c5068006801b0004002802f00164e2c50680ff001e000401a802f2716002c0088b0500360084004801510fe02ec0068e7f1ce6213c73e4011800200bc005938b141a16ac064400f831e00c2003c001000a03842d588cb01f2)) (q (ReplayFast.packedGroup 1 0x140348003001d0016000800500424e2c005802f24c22d4c0068b15000e00545a68009141a0824086809313b50026005802f001215a40708b5b004a) (ReplayFast.packedGroup 0 0x130002002c017926127162d4c0038015169a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42104 : (runProg 6 (evenMask 217) (s42104,get4 s42104 0) p42104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h76 h78 h84 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s42104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,Z7629,(R u1 Z3 1)⟩,⟨(R u70 Z1137 70),Z4220,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6866,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u127 Z3295 127),Z7759,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1216,Z4557,Z1216,Z1216⟩,⟨Z1949,Z5738,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z7171,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3546,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,Z5225,Z1407,Z1407⟩,⟨(R Z2097 u72 72),Z5853,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 Z2833 127),Z7421,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z981,Z3763,Z981,Z981⟩,⟨Z1586,(R Z5335 u84 84),Z1586,Z1586⟩,⟨(R u109 Z2324 109),Z6710,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2958,(R Z7522 u94 94),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3173,(R Z7653 u94 94),(R u65 Z27 65)⟩,⟨Z1162,(R Z4276 u84 84),Z1162,Z1162⟩,⟨(R u107 Z1827 107),Z5555,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z7046 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3317,(R Z7779 u94 94),(R u8 Z309 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4602,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1990,Z5763,Z1990,Z1990⟩,⟨Z2755,(R Z7223 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3596,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u76 Z1442 76) 90),Z5262,(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨Z2202,Z6110,Z2202,Z2202⟩,⟨Z2854,Z7448,Z2854,Z2854⟩⟩,⟨⟨Z1000,Z3814,Z1000,Z1000⟩,⟨(R u127 Z1611 127),(R Z5382 u84 84),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2360 109),Z6789,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u90 Z2990 90),Z7553,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3208 u94 94),Z7671,(R u65 Z65 65)⟩,⟨Z1183,Z4358,Z1183,Z1183⟩,⟨Z1864,Z5663,Z1864,Z1864⟩,⟨Z2637,Z7100,Z2637,Z2637⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3399,(R Z7795 u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1337 90),Z4698,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2049,Z5783,Z2049,Z2049⟩,⟨Z2776,(R (R Z7263 u74 74) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z776 u111 111),Z3639,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1477,Z5282,Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z6346,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2873,Z7469,Z2873,Z2873⟩⟩,⟨⟨Z1068,Z3842,Z1068,Z1068⟩,⟨Z1632,(R Z5412 u84 84),Z1632,Z1632⟩,⟨(R (R Z2485 u80 80) u111 111),Z6812,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R u107 Z3045 107),Z7584,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R Z3263 u111 111) 127),(R Z7700 u94 94),(R u65 Z127 65)⟩,⟨Z1199,Z4414,Z1199,Z1199⟩,⟨Z1884,Z5700,Z1884,Z1884⟩,⟨Z2668,Z7136,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z449 65),Z3495,Z7833,(R u65 Z449 65)⟩,⟨Z1377,(R Z5201 u84 84),Z1377,Z1377⟩,⟨(R u8 Z2065 8),Z5814,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2811 u63 63),(R Z7402 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z905 u26 26),Z3707,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1523,Z5308,Z1523,Z1523⟩,⟨(R u107 Z2274 107),(R Z6578 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2889,Z7488,Z2889,Z2889⟩⟩,⟨⟨Z1099,Z3875,Z1099,Z1099⟩,⟨(R (R Z1672 u80 80) u94 94),Z5459,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3083,Z7611,Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3137 109),Z7636,(R u1 Z9 1)⟩,⟨Z1149,Z4230,Z1149,Z1149⟩,⟨Z1775,Z5522,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z3299 127),Z7767,(R u65 Z233 65)⟩,⟨(R u8 Z1220 8),Z4564,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z1966 u6 6),Z5747,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2719 113),(R Z7196 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z611 76),Z3557,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1412,Z5232,Z1412,Z1412⟩,⟨(R Z2101 u72 72),Z5860,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2842,(R Z7425 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R Z986 u84 84),Z3769,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1599,(R Z5352 u84 84),Z1599,Z1599⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6755 u74 74) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z2972 u26 26),Z7530,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3181,(R Z7657 u94 94),(R u65 Z31 65)⟩,⟨Z1166,(R Z4294 u84 84),Z1166,Z1166⟩,⟨Z1837,Z5568,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7070,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z3324,(R Z7783 u94 94),Z341⟩,⟨(R Z1276 u26 26),Z4630,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2018,Z5768,Z2018,Z2018⟩,⟨Z2760,(R Z7230 u74 74),Z2760,Z2760⟩⟩,⟨⟨(R u109 Z663 109),Z3603,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u76 Z1449 76),Z5266,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2206 u74 74),Z6154,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2858,(R Z7453 u94 94),Z2858,Z2858⟩⟩,⟨⟨Z1004,Z3820,Z1004,Z1004⟩,⟨Z1615,(R Z5388 u84 84),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6794,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2999,Z7560,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3241 127),Z7675,Z88⟩,⟨Z1187,Z4376,Z1187,Z1187⟩,⟨Z1870,Z5667,Z1870,Z1870⟩,⟨Z2648,(R Z7109 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3417,Z7803,(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4712,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2053 8),Z5791,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2780,(R Z7275 u74 74),Z2780,Z2780⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3653,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1505,Z5289,Z1505,Z1505⟩,⟨Z2242,(R Z6458 u94 94),Z2242,Z2242⟩,⟨Z2877,Z7474,Z2877,Z2877⟩⟩,⟨⟨Z1076,Z3848,Z1076,Z1076⟩,⟨(R u16 Z1637 16),Z5420,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2492 49),Z6819,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3065,Z7593,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z141,Z3277,Z7708,Z141⟩,⟨Z1203,Z4496,Z1203,Z1203⟩,⟨Z1888,Z5709,Z1888,Z1888⟩,⟨(R Z2677 u84 84),(R Z7140 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z3501,Z7838,(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1383,(R Z5205 u84 84),Z1383,Z1383⟩,⟨(R u8 Z2069 8),Z5823,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2816,Z7407,Z2816,Z2816⟩⟩,⟨⟨(R u90 Z927 90),Z3716,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1541 u26 26),(R Z5317 u84 84),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6594 u94 94),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2893,Z7496,Z2893,Z2893⟩⟩,⟨⟨Z1106,Z3879,Z1106,Z1106⟩,⟨(R (R Z1677 u80 80) u94 94),Z5467,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6849 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3091,Z7615,Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u109 Z3145 109) 127),(R Z7643 u94 94),(R u65 Z19 65)⟩,⟨Z1153,Z4238,Z1153,Z1153⟩,⟨Z1781,Z5537,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6874,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3303,(R Z7771 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1231,Z4572,Z1231,Z1231⟩,⟨(R u70 Z1976 70),Z5754,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(R (R Z7206 u74 74) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z3575,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1422,Z5250,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5869,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z7429,Z2846,Z2846⟩⟩,⟨⟨Z992,Z3794,Z992,Z992⟩,⟨Z1603,(R Z5373 u84 84),Z1603,Z1603⟩,⟨(R u45 Z2332 45),Z6780,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2978,(R Z7534 u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3186,Z7662,(R u1 Z37 1)⟩,⟨Z1175,(R Z4302 u84 84),Z1175,Z1175⟩,⟨Z1850,Z5577,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7078,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z3328,(R Z7787 u94 94),Z345⟩,⟨(R u90 Z1283 90),Z4660,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2029,Z5772,Z2029,Z2029⟩,⟨Z2768,(R Z7235 u74 74),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z732 16),Z3615,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u76 Z1458 76),Z5271,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2225 43),(R (R Z6198 u74 74) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2865,(R Z7457 u94 94),Z2865,Z2865⟩⟩,⟨⟨Z1008,Z3824,Z1008,Z1008⟩,⟨Z1619,(R Z5398 u84 84),Z1619,Z1619⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6800,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u107 Z3028 107),Z7571,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3248 127),Z7680,(R u1 Z102 1)⟩,⟨Z1191,Z4392,Z1191,Z1191⟩,⟨Z1876,Z5682,Z1876,Z1876⟩,⟨Z2652,Z7113,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z372 8),Z3462,Z7818,(R u8 Z372 8)⟩,⟨Z1360,Z4724,Z1360,Z1360⟩,⟨Z2057,Z5797,Z2057,Z2057⟩,⟨Z2784,(R Z7282 u74 74),Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3672,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z6474,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2881,Z7479,Z2881,Z2881⟩⟩,⟨⟨Z1089,Z3860,Z1089,Z1089⟩,⟨(R u16 Z1642 16),Z5425,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3073,(R Z7598 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3281,(R Z7733 u94 94),(R u76 Z176 76)⟩,⟨(R u8 Z1207 8),Z4520,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u45 Z1899 45),Z5713,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2681,(R Z7144 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z512,Z3512,Z7843,Z512⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨Z2080,Z5833,Z2080,Z2080⟩,⟨Z2820,Z7413,Z2820,Z2820⟩⟩,⟨⟨Z941,Z3733,Z941,Z941⟩,⟨Z1573,(R Z5322 u84 84),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z6630,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2928 113),Z7504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1122,Z4196,Z1122,Z1122⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5471,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6853 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3096,Z7620,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,Z7648,(R u65 Z23 65)⟩,⟨Z1158,Z4246,Z1158,Z1158⟩,⟨Z1807,Z5547,Z1807,Z1807⟩,⟨(R u113 Z2557 113),(R Z7038 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3307,(R Z7775 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1249 u84 84),Z4580,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u70 Z1985 70),Z5758,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2748,(R Z7214 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u45 Z634 45),Z3583,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1436 u12 12) u26 26),Z5255,(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨Z2175,Z6007,Z2175,Z2175⟩,⟨Z2850,Z7433,Z2850,Z2850⟩⟩,⟨⟨Z996,Z3800,Z996,Z996⟩,⟨(R u127 Z1607 127),(R Z5377 u84 84),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2356 109),Z6785,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2984,(R Z7538 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3198,Z7666,(R u1 Z44 1)⟩,⟨Z1179,Z4350,Z1179,Z1179⟩,⟨Z1858,Z5582,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7086 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3357,(R Z7791 u94 94),(R Z349 u72 72)⟩,⟨(R u90 Z1290 90),Z4680,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2044 u111 111),Z5777,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2772,(R (R Z7259 u74 74) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3632,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1469,Z5275,Z1469,Z1469⟩,⟨(R u107 Z2230 107),(R Z6313 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2869,Z7462,Z2869,Z2869⟩⟩,⟨⟨Z1063,Z3829,Z1063,Z1063⟩,⟨(R u16 Z1628 16),(R Z5405 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2478,Z6805,Z2478,Z2478⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7575,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R Z3258 u111 111) 127),Z7684,(R u65 Z117 65)⟩,⟨Z1195,Z4403,Z1195,Z1195⟩,⟨Z1880,Z5691,Z1880,Z1880⟩,⟨Z2660,(R Z7119 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3488,Z7827,(R u1 Z408 1)⟩,⟨Z1368,(R Z5197 u84 84),Z1368,Z1368⟩,⟨Z2061,Z5808,Z2061,Z2061⟩,⟨Z2797,Z7398,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3682,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1516 u94 94),Z5303,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),Z6486,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2885,Z7483,Z2885,Z2885⟩⟩,⟨⟨Z1094,Z3866,Z1094,Z1094⟩,⟨Z1656,Z5429,Z1656,Z1656⟩,⟨(R u113 Z2509 113),(R Z6830 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3077,(R Z7602 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u127 Z3291 127),(R Z7739 u94 94),(R u1 Z206 1)⟩,⟨(R u8 Z1211 8),Z4540,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1930 109),Z5727,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7154,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3522,Z7848,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1397,Z5219,Z1397,Z1397⟩,⟨Z2087,Z5844,Z2087,Z2087⟩,⟨(R u127 Z2827 127),Z7417,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z960,Z3759,Z960,Z960⟩,⟨Z1578,(R Z5330 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩,⟨⟨Z1128,Z4210,Z1128,Z1128⟩,⟨Z1742,Z5497,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3101,Z7625,Z3101,Z3101⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3111 45),Z7632,(R u1 Z4 1)⟩,⟨(R u70 Z1140 70),Z4222,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1768,Z5504,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6867,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R u127 Z3296 127),Z7762,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1217 8),Z4558,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7172,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3547,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z5227,Z1408,Z1408⟩,⟨(R Z2098 u72 72),Z5854,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2836,Z7422,Z2836,Z2836⟩⟩,⟨⟨(R Z983 u84 84),Z3764,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1589,(R Z5336 u84 84),Z1589,Z1589⟩,⟨(R u109 Z2325 109),Z6736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2968 u26 26),Z7526,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3176,(R Z7654 u94 94),(R u65 Z28 65)⟩,⟨Z1163,(R Z4278 u84 84),Z1163,Z1163⟩,⟨(R u107 Z1828 107),Z5561,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2577 49),(R Z7049 u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3318,(R Z7780 u94 94),(R u8 Z310 8)⟩,⟨Z1254,Z4604,Z1254,Z1254⟩,⟨Z1996,Z5764,Z1996,Z1996⟩,⟨Z2756,(R Z7226 u74 74),Z2756,Z2756⟩⟩,⟨⟨(R u109 Z657 109),Z3598,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 Z1443 90),Z5263,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R Z2203 u74 74),Z6122,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2855,Z7449,Z2855,Z2855⟩⟩,⟨⟨Z1001,Z3816,Z1001,Z1001⟩,⟨Z1612,(R Z5383 u84 84),Z1612,Z1612⟩,⟨(R u109 Z2361 109),Z6790,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u90 Z2991 90),Z7556,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3209 u94 94),Z7672,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1184,Z4360,Z1184,Z1184⟩,⟨Z1866,Z5664,Z1866,Z1866⟩,⟨Z2645,Z7101,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z359 8),Z3412,(R Z7796 u94 94),(R u8 Z359 8)⟩,⟨(R u90 Z1342 90),Z4700,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2050,Z5784,Z2050,Z2050⟩,⟨Z2777,(R (R Z7264 u74 74) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3641,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1490,Z5286,Z1490,Z1490⟩,⟨(R u107 Z2239 107),Z6354,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2874,Z7470,Z2874,Z2874⟩⟩,⟨⟨Z1070,Z3843,Z1070,Z1070⟩,⟨(R u16 Z1633 16),(R Z5413 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6813,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3052,Z7587,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3264,(R Z7701 u94 94),(R u65 Z128 65)⟩,⟨Z1200,Z4416,Z1200,Z1200⟩,⟨Z1885,Z5702,Z1885,Z1885⟩,⟨Z2671,(R Z7137 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R Z455 u74 74),Z3496,Z7834,(R Z455 u74 74)⟩,⟨Z1378,(R Z5202 u84 84),Z1378,Z1378⟩,⟨Z2066,Z5818,Z2066,Z2066⟩,⟨(R Z2812 u63 63),Z7403,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z906,Z3708,Z906,Z906⟩,⟨Z1528,Z5310,Z1528,Z1528⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6582 u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2890,Z7489,Z2890,Z2890⟩⟩,⟨⟨Z1100,Z3876,Z1100,Z1100⟩,⟨(R Z1673 u94 94),Z5464,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3085,Z7612,Z3085,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3139 109),Z7638,(R u1 Z12 1)⟩,⟨Z1150,Z4232,Z1150,Z1150⟩,⟨Z1778,Z5527,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u127 Z3300 127),Z7768,(R u65 Z237 65)⟩,⟨(R u8 Z1221 8),Z4566,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1967 u6 6),Z5748,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2720 113),(R Z7198 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z3559,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨Z1413,Z5233,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5863,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,Z7426,Z2843,Z2843⟩⟩,⟨⟨Z988,Z3773,Z988,Z988⟩,⟨Z1600,(R Z5353 u84 84),Z1600,Z1600⟩,⟨Z2329,(R Z6758 u74 74),Z2329,Z2329⟩,⟨Z2973,(R Z7531 u94 94),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3182,(R Z7658 u94 94),(R u65 Z32 65)⟩,⟨Z1167,(R Z4296 u84 84),Z1167,Z1167⟩,⟨Z1838,Z5569,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R Z7073 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z342,Z3325,(R Z7784 u94 94),Z342⟩,⟨(R Z1278 u26 26),Z4632,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2020,Z5769,Z2020,Z2020⟩,⟨Z2762,(R Z7231 u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u109 Z664 109),Z3608,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u76 Z1451 76) 90),Z5268,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2213 43),Z6158,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2859,(R Z7454 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z1005,Z3821,Z1005,Z1005⟩,⟨(R u127 Z1616 127),(R Z5390 u84 84),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6795,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u43 Z3002 43),Z7568,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3242 127),Z7677,(R u1 Z89 1)⟩,⟨Z1188,Z4382,Z1188,Z1188⟩,⟨Z1873,Z5668,Z1873,Z1873⟩,⟨Z2649,Z7110,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z363 8),Z3418,Z7804,(R u8 Z363 8)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),Z4714,(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2054,Z5792,Z2054,Z2054⟩,⟨Z2781,(R Z7277 u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z6462,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2878,Z7475,Z2878,Z2878⟩⟩,⟨⟨Z1078,Z3854,Z1078,Z1078⟩,⟨Z1638,Z5422,Z1638,Z1638⟩,⟨(R u49 Z2495 49),(R Z6820 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3067,Z7595,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3278,Z7711,(R u8 Z154 8)⟩,⟨(R u8 Z1204 8),Z4500,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1889,Z5710,Z1889,Z1889⟩,⟨(R Z2678 u84 84),(R Z7141 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3503,Z7839,(R (R Z483 u12 12) u26 26)⟩,⟨Z1385,(R Z5206 u84 84),Z1385,Z1385⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨Z2817,Z7408,Z2817,Z2817⟩⟩,⟨⟨(R u90 Z929 90),Z3718,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5318 u84 84),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),(R Z6597 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2902 49),Z7497,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1108,Z3881,Z1108,Z1108⟩,⟨Z1678,Z5468,Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z6850 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3092,Z7617,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u109 Z3147 109) 127),Z7644,(R u65 Z20 65)⟩,⟨Z1154,Z4240,Z1154,Z1154⟩,⟨Z1782,Z5544,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6875,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3304,(R Z7772 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1236,Z4574,Z1236,Z1236⟩,⟨(R u70 Z1979 70),Z5755,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,(R Z7208 u74 74),Z2734,Z2734⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3577,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1431,Z5252,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5994 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,Z7430,Z2847,Z2847⟩⟩,⟨⟨Z993,Z3795,Z993,Z993⟩,⟨Z1604,(R Z5374 u84 84),Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6781,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2979 90),(R Z7535 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3189,Z7663,(R u1 Z38 1)⟩,⟨Z1176,(R Z4304 u84 84),Z1176,Z1176⟩,⟨Z1851,Z5578,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z7082,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3333,(R Z7788 u94 94),Z346⟩,⟨(R u90 Z1284 90),Z4664,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2032,Z5774,Z2032,Z2032⟩,⟨Z2769,(R Z7237 u74 74),Z2769,Z2769⟩⟩,⟨⟨Z750,Z3616,Z750,Z750⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z6218 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2866,(R Z7458 u94 94),Z2866,Z2866⟩⟩,⟨⟨Z1009,Z3825,Z1009,Z1009⟩,⟨Z1625,(R Z5399 u84 84),Z1625,Z1625⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7572,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3250 127),Z7681,(R u1 Z104 1)⟩,⟨Z1192,Z4400,Z1192,Z1192⟩,⟨Z1877,Z5683,Z1877,Z1877⟩,⟨Z2653,Z7114,Z2653,Z2653⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3463,Z7819,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1361,(R Z5193 u84 84),Z1361,Z1361⟩,⟨(R u8 Z2058 8),Z5798,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2785,(R Z7287 u74 74),Z2785,Z2785⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1513 u94 94),Z5298,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),Z6477,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2882,Z7480,Z2882,Z2882⟩⟩,⟨⟨Z1090,Z3861,Z1090,Z1090⟩,⟨Z1643,Z5426,Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z6824,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3074,(R Z7599 u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3282,(R Z7736 u94 94),(R u76 Z182 76)⟩,⟨Z1208,Z4528,Z1208,Z1208⟩,⟨(R u109 Z1918 109),Z5714,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7146,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3517,Z7844,(R u43 Z531 43)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2081,Z5835,Z2081,Z2081⟩,⟨(R u127 Z2821 127),(R Z7414 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z957,Z3735,Z957,Z957⟩,⟨Z1574,(R Z5323 u84 84),Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z6638,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2934 113),Z7505,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u70 Z1124 70),Z4200,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5483,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6854 u94 94),Z2522,Z2522⟩,⟨Z3098,Z7621,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3160,Z7650,(R u65 Z24 65)⟩,⟨Z1159,Z4248,Z1159,Z1159⟩,⟨(R u107 Z1815 107),Z5548,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z7040 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3308,(R Z7776 u94 94),Z300⟩,⟨(R (R Z1250 u72 72) u84 84),Z4582,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u70 Z1987 70),Z5759,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,(R (R Z7218 u74 74) u94 94),Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3585,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5256,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨Z2176,Z6014,Z2176,Z2176⟩,⟨Z2851,(R Z7435 u94 94),Z2851,Z2851⟩⟩,⟨⟨Z997,Z3810,Z997,Z997⟩,⟨(R u127 Z1608 127),(R Z5378 u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2357 109),Z6786,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u90 Z2985 90),Z7541,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3205,Z7667,(R u1 Z45 1)⟩,⟨Z1180,Z4352,Z1180,Z1180⟩,⟨Z1859,Z5584,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7089,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3359,(R Z7792 u94 94),(R Z350 u72 72)⟩,⟨Z1293,Z4684,Z1293,Z1293⟩,⟨(R Z2046 u111 111),Z5779,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2773,(R (R Z7260 u74 74) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3633,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1471,Z5277,Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R Z6314 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2870,Z7463,Z2870,Z2870⟩⟩,⟨⟨Z1064,Z3830,Z1064,Z1064⟩,⟨Z1629,(R Z5408 u84 84),Z1629,Z1629⟩,⟨(R Z2482 u111 111),Z6806,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u107 Z3041 107),Z7576,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R Z3260 u111 111) 127),Z7686,(R u65 Z118 65)⟩,⟨Z1196,Z4404,Z1196,Z1196⟩,⟨Z1881,Z5693,Z1881,Z1881⟩,⟨Z2662,(R Z7128 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z411 1),Z3489,Z7829,(R u1 Z411 1)⟩,⟨Z1369,(R Z5198 u84 84),Z1369,Z1369⟩,⟨(R u8 Z2062 8),Z5809,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2808 u63 63),Z7399,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z883,Z3683,Z883,Z883⟩,⟨(R Z1517 u94 94),Z5304,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2271 107),Z6490,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2886,Z7484,Z2886,Z2886⟩⟩,⟨⟨Z1095,Z3868,Z1095,Z1095⟩,⟨Z1658,Z5444,Z1658,Z1658⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3078,(R Z7603 u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u127 Z3292 127),(R Z7740 u94 94),(R u1 Z211 1)⟩,⟨Z1212,Z4544,Z1212,Z1212⟩,⟨(R u109 Z1931 109),Z5728,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7159,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3525,Z7850,(R u107 (R u76 Z548 76) 107)⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨Z2089,Z5845,Z2089,Z2089⟩,⟨(R u127 Z2828 127),Z7418,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z962,Z3760,Z962,Z962⟩,⟨Z1580,(R Z5331 u84 84),Z1580,Z1580⟩,⟨(R u109 Z2317 109),Z6669,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2947,Z7511,Z2947,Z2947⟩⟩,⟨⟨(R u70 Z1131 70),Z4212,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1749,Z5499,Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3102,Z7626,Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3115 45),(R Z7634 u94 94),(R u1 Z5 1)⟩,⟨(R Z1143 u94 94),Z4224,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1769,Z5506,Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z6868,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),(R u127 Z3297 127),Z7764,(R u65 Z231 65)⟩,⟨(R u8 Z1218 8),Z4560,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1960,Z5744,Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z7189 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3553,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨(R Z2099 u72 72),Z5855,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,Z7423,Z2840,Z2840⟩⟩,⟨⟨(R Z984 u84 84),Z3765,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1593,(R Z5337 u84 84),Z1593,Z1593⟩,⟨(R u109 Z2326 109),(R Z6739 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z2970 u26 26),Z7527,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3179,(R Z7655 u94 94),(R u65 Z29 65)⟩,⟨Z1164,(R Z4286 u84 84),Z1164,Z1164⟩,⟨(R u107 Z1830 107),Z5562,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2578 49),Z7068,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,Z3320,(R Z7781 u94 94),Z320⟩,⟨Z1267,Z4616,Z1267,Z1267⟩,⟨Z2006,Z5765,Z2006,Z2006⟩,⟨Z2757,(R Z7227 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z659 109),Z3601,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u76 Z1445 76),Z5264,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2204 u74 74),(R Z6134 u94 94),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2856,Z7451,Z2856,Z2856⟩⟩,⟨⟨Z1002,Z3817,Z1002,Z1002⟩,⟨(R u127 Z1613 127),(R Z5385 u84 84),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6792,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u90 Z2992 90),Z7557,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3210 u94 94),Z7673,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1185,Z4362,Z1185,Z1185⟩,⟨Z1867,Z5665,Z1867,Z1867⟩,⟨Z2646,Z7103,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z360 8),Z3413,Z7797,(R u8 Z360 8)⟩,⟨(R u90 Z1348 90),Z4702,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2051,Z5786,Z2051,Z2051⟩,⟨Z2778,(R Z7272 u74 74),Z2778,Z2778⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3644,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1503,Z5287,Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z6355,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2875,Z7471,Z2875,Z2875⟩⟩,⟨⟨Z1071,Z3845,Z1071,Z1071⟩,⟨Z1634,(R Z5415 u84 84),Z1634,Z1634⟩,⟨(R u49 Z2490 49),Z6814,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3057,(R Z7588 u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3275,(R Z7703 u94 94),(R u65 Z130 65)⟩,⟨Z1201,Z4476,Z1201,Z1201⟩,⟨Z1886,Z5705,Z1886,Z1886⟩,⟨Z2675,(R Z7138 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3498,Z7836,(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1381,(R Z5203 u84 84),Z1381,Z1381⟩,⟨(R u8 Z2067 8),Z5819,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2813 u63 63),Z7405,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z907 u26 26),Z3712,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1534,(R Z5315 u84 84),Z1534,Z1534⟩,⟨(R u107 Z2276 107),(R Z6586 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2891,(R Z7492 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z1102,Z3877,Z1102,Z1102⟩,⟨(R (R Z1674 u80 80) u94 94),Z5465,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),Z6847,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3087,Z7613,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3141 109),Z7639,(R u1 Z16 1)⟩,⟨Z1151,Z4234,Z1151,Z1151⟩,⟨Z1779,Z5530,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3301,(R Z7769 u94 94),(R u65 Z239 65)⟩,⟨Z1223,Z4568,Z1223,Z1223⟩,⟨(R Z1969 u6 6),Z5750,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2725 113),(R Z7199 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z3572,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5864,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z7427,Z2844,Z2844⟩⟩,⟨⟨Z990,Z3774,Z990,Z990⟩,⟨Z1601,(R Z5363 u84 84),Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6763 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2975,(R Z7532 u94 94),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3184,(R Z7659 u94 94),(R u65 Z34 65)⟩,⟨Z1168,(R Z4298 u84 84),Z1168,Z1168⟩,⟨Z1840,Z5570,Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z7075,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3326,(R Z7785 u94 94),Z343⟩,⟨(R Z1279 u26 26),Z4652,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2025,Z5770,Z2025,Z2025⟩,⟨Z2763,(R Z7233 u74 74),Z2763,Z2763⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),Z3609,(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94)⟩,⟨(R u90 Z1452 90),Z5269,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2222 43),Z6166,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2860,(R Z7455 u94 94),Z2860,Z2860⟩⟩,⟨⟨Z1006,Z3822,Z1006,Z1006⟩,⟨(R u127 Z1617 127),(R Z5392 u84 84),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u43 Z3007 43),(R Z7569 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3244 127),Z7678,(R u1 Z91 1)⟩,⟨Z1189,Z4384,Z1189,Z1189⟩,⟨Z1874,Z5670,Z1874,Z1874⟩,⟨Z2650,Z7111,Z2650,Z2650⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3420,Z7805,(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z4716,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2055,Z5793,Z2055,Z2055⟩,⟨Z2782,(R Z7279 u74 74),Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1507,Z5293,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z6466,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2879,Z7477,Z2879,Z2879⟩⟩,⟨⟨Z1082,Z3858,Z1082,Z1082⟩,⟨(R u16 Z1639 16),Z5423,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),Z6821,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3069,Z7596,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3279,Z7719,(R u8 Z160 8)⟩,⟨Z1205,Z4514,Z1205,Z1205⟩,⟨Z1890,Z5711,Z1890,Z1890⟩,⟨(R Z2679 u84 84),(R Z7142 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3505,Z7841,(R (R Z484 u14 14) u26 26)⟩,⟨Z1387,Z5208,Z1387,Z1387⟩,⟨Z2077,Z5829,Z2077,Z2077⟩,⟨(R u127 Z2818 127),Z7410,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z932 u84 84),Z3719,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5319 u84 84),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2300 45),(R Z6598 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2916,Z7502,Z2916,Z2916⟩⟩,⟨⟨Z1110,(R Z4190 u84 84),Z1110,Z1110⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5469,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6851 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3093,Z7618,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),Z7646,(R u65 Z21 65)⟩,⟨Z1155,Z4242,Z1155,Z1155⟩,⟨Z1784,Z5545,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6877,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3305,(R Z7773 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1242,Z4576,Z1242,Z1242⟩,⟨(R u70 Z1982 70),Z5756,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2743,(R Z7211 u74 74),Z2743,Z2743⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z3578,(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5253,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2155,Z6005,Z2155,Z2155⟩,⟨Z2848,Z7431,Z2848,Z2848⟩⟩,⟨⟨Z994,Z3797,Z994,Z994⟩,⟨(R u127 Z1605 127),(R Z5375 u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2335 45),Z6783,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2982 90),(R Z7536 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3195,Z7664,(R u1 Z39 1)⟩,⟨Z1177,Z4330,Z1177,Z1177⟩,⟨Z1853,Z5579,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7083,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3337,(R Z7789 u94 94),(R Z347 u72 72)⟩,⟨(R u90 Z1286 90),Z4668,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,Z5775,Z2038,Z2038⟩,⟨Z2770,(R (R Z7257 u74 74) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z764,Z3619,Z764,Z764⟩,⟨Z1467,Z5273,Z1467,Z1467⟩,⟨(R u107 Z2228 107),(R Z6230 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2867,(R Z7459 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z1014,Z3826,Z1014,Z1014⟩,⟨Z1626,(R Z5403 u84 84),Z1626,Z1626⟩,⟨(R u16 Z2455 16),Z6802,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u107 Z3033 107),Z7573,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3252 127),Z7682,(R u65 Z115 65)⟩,⟨Z1193,Z4401,Z1193,Z1193⟩,⟨Z1878,Z5684,Z1878,Z1878⟩,⟨Z2654,Z7115,Z2654,Z2654⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3464,Z7822,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1362,(R Z5194 u84 84),Z1362,Z1362⟩,⟨(R u8 Z2059 8),Z5802,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2786,(R Z7289 u74 74),Z2786,Z2786⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3677,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1514 u94 94),Z5299,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2250 43),Z6478,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2883,Z7481,Z2883,Z2883⟩⟩,⟨⟨Z1091,Z3862,Z1091,Z1091⟩,⟨(R u16 Z1645 16),Z5427,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2507 113),Z6825,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3075,(R Z7600 u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3283,(R Z7737 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1209 8),Z4534,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1924 109),Z5715,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2686 49),Z7147,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3519,Z7845,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u127 Z2822 127),Z7415,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z958,Z3756,Z958,Z958⟩,⟨Z1575,(R Z5324 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6650,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2937 113),Z7506,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1125,Z4206,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5489,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6855 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3099,Z7622,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3169,Z7651,(R u65 Z25 65)⟩,⟨Z1160,(R Z4258 u84 84),Z1160,Z1160⟩,⟨(R u107 Z1818 107),Z5549,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,(R Z7041 u74 74),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z307 8),Z3309,(R Z7777 u94 94),(R u8 Z307 8)⟩,⟨(R Z1251 u72 72),Z4584,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u70 Z1988 70),Z5761,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,(R Z7220 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3586,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1439 u12 12) u26 26),Z5258,(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨Z2178,Z6026,Z2178,Z2178⟩,⟨Z2852,Z7438,Z2852,Z2852⟩⟩,⟨⟨Z998,Z3811,Z998,Z998⟩,⟨Z1609,(R Z5379 u84 84),Z1609,Z1609⟩,⟨(R u109 Z2358 109),Z6787,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u90 Z2987 90),Z7542,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3206 u94 94),Z7668,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1181,Z4354,Z1181,Z1181⟩,⟨Z1862,Z5653,Z1862,Z1862⟩,⟨Z2626,Z7095,Z2626,Z2626⟩⟩,⟨⟨(R Z351 u72 72),Z3392,(R Z7793 u94 94),(R Z351 u72 72)⟩,⟨Z1306,Z4694,Z1306,Z1306⟩,⟨(R Z2047 u111 111),Z5780,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2774,(R (R Z7261 u74 74) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3635,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1474,Z5280,Z1474,Z1474⟩,⟨(R u107 Z2233 107),(R Z6315 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2871,Z7464,Z2871,Z2871⟩⟩,⟨⟨Z1065,Z3831,Z1065,Z1065⟩,⟨Z1630,(R Z5409 u84 84),Z1630,Z1630⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6809 u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7577,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R Z3261 u111 111) 127),Z7687,(R u65 Z125 65)⟩,⟨Z1197,Z4408,Z1197,Z1197⟩,⟨Z1882,Z5698,Z1882,Z1882⟩,⟨Z2665,Z7129,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z414 1),Z3491,Z7831,(R u1 Z414 1)⟩,⟨Z1371,(R Z5199 u84 84),Z1371,Z1371⟩,⟨Z2063,Z5811,Z2063,Z2063⟩,⟨(R Z2809 u63 63),Z7400,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z895,Z3684,Z895,Z895⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6534 u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2887,Z7485,Z2887,Z2887⟩⟩,⟨⟨Z1096,Z3873,Z1096,Z1096⟩,⟨Z1660,Z5449,Z1660,Z1660⟩,⟨(R u113 Z2511 113),Z6834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,(R Z7604 u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R u127 Z3293 127),Z7753,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1213 8),Z4546,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1939,Z5733,Z1939,Z1939⟩,⟨(R u49 Z2700 49),Z7160,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3540,Z7851,(R u107 Z551 107)⟩,⟨Z1403,Z5223,Z1403,Z1403⟩,⟨Z2092,Z5847,Z2092,Z2092⟩,⟨(R u127 Z2830 127),Z7419,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z979,Z3761,Z979,Z979⟩,⟨Z1583,(R Z5332 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2322 109),Z6686,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2949,(R Z7513 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u70 Z1133 70),Z4214,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6863,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3103,Z7627,Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u109 Z3134 109) 127),Z7635,(R u1 Z8 1)⟩,⟨Z1148,Z4228,Z1148,Z1148⟩,⟨Z1772,Z5521,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z3298 127),Z7765,(R u65 Z232 65)⟩,⟨Z1219,Z4562,Z1219,Z1219⟩,⟨(R Z1965 u6 6),Z5745,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2718 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3555,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1411,Z5231,Z1411,Z1411⟩,⟨(R Z2100 u72 72),Z5858,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7424,Z2841,Z2841⟩⟩,⟨⟨(R Z985 u84 84),Z3767,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1594 u63 63),(R Z5338 u84 84),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 Z2327 109),Z6742,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z2971 u26 26),Z7529,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3180,(R Z7656 u94 94),(R u65 Z30 65)⟩,⟨Z1165,(R Z4288 u84 84),Z1165,Z1165⟩,⟨Z1833,Z5567,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7069,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3322,(R Z7782 u94 94),Z340⟩,⟨(R Z1275 u26 26),Z4624,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2017,Z5766,Z2017,Z2017⟩,⟨Z2759,(R (R Z7229 u74 74) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u109 Z660 109),Z3602,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1446,Z5265,Z1446,Z1446⟩,⟨(R Z2205 u74 74),Z6146,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2857,Z7452,Z2857,Z2857⟩⟩,⟨⟨Z1003,Z3818,Z1003,Z1003⟩,⟨(R u127 Z1614 127),(R Z5386 u84 84),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2993,Z7558,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3239 127),Z7674,(R u65 Z71 65)⟩,⟨Z1186,Z4364,Z1186,Z1186⟩,⟨Z1869,Z5666,Z1869,Z1869⟩,⟨Z2647,Z7105,Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3415,Z7798,(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z4704,(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2052,Z5789,Z2052,Z2052⟩,⟨Z2779,(R Z7274 u74 74),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z787 16),Z3652,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1504,Z5288,Z1504,Z1504⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6366 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2876,Z7473,Z2876,Z2876⟩⟩,⟨⟨Z1072,Z3847,Z1072,Z1072⟩,⟨Z1636,Z5419,Z1636,Z1636⟩,⟨(R u49 Z2491 49),Z6818,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3063,Z7592,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z139,Z3276,(R Z7704 u94 94),Z139⟩,⟨Z1202,Z4488,Z1202,Z1202⟩,⟨Z1887,Z5708,Z1887,Z1887⟩,⟨(R Z2676 u84 84),(R Z7139 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3500,Z7837,(R (R Z481 u12 12) u14 14)⟩,⟨Z1382,(R Z5204 u84 84),Z1382,Z1382⟩,⟨(R u8 Z2068 8),Z5820,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u127 Z2815 127),Z7406,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z908 u26 26),Z3713,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5316 u84 84),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6590 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2892,Z7495,Z2892,Z2892⟩⟩,⟨⟨Z1104,Z3878,Z1104,Z1104⟩,⟨(R (R Z1675 u80 80) u94 94),Z5466,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),(R Z6848 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3089,Z7614,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u109 Z3143 109) 127),Z7641,(R u1 Z18 1)⟩,⟨Z1152,Z4236,Z1152,Z1152⟩,⟨Z1780,Z5532,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6873,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3302,(R Z7770 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1229,Z4570,Z1229,Z1229⟩,⟨(R u70 Z1973 70),Z5753,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2726 113),(R Z7201 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z3574,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨Z1420,Z5248,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5866,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2845,Z7428,Z2845,Z2845⟩⟩,⟨⟨Z991,Z3793,Z991,Z991⟩,⟨(R u127 Z1602 127),(R Z5368 u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2331 45),Z6779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2976 90),(R Z7533 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨Z35,Z3185,Z7660,Z35⟩,⟨Z1173,(R Z4300 u84 84),Z1173,Z1173⟩,⟨Z1849,Z5572,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7076,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3327,(R Z7786 u94 94),Z344⟩,⟨(R u90 Z1281 90),Z4656,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,Z5771,Z2026,Z2026⟩,⟨Z2764,(R Z7234 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z724,Z3613,Z724,Z724⟩,⟨(R u90 (R u76 Z1455 76) 90),Z5270,(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u43 Z2224 43),(R Z6186 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2864,(R Z7456 u94 94),Z2864,Z2864⟩⟩,⟨⟨Z1007,Z3823,Z1007,Z1007⟩,⟨(R u127 Z1618 127),(R Z5393 u84 84),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6798,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u43 Z3009 43),Z7570,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3246 127),Z7679,(R u1 Z100 1)⟩,⟨Z1190,Z4388,Z1190,Z1190⟩,⟨Z1875,Z5675,Z1875,Z1875⟩,⟨Z2651,Z7112,Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3460,Z7807,(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z4722,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u8 Z2056 8),Z5794,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2783,(R Z7280 u74 74),Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3671,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1509,Z5295,Z1509,Z1509⟩,⟨(R u43 Z2245 43),Z6470,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2880,Z7478,Z2880,Z2880⟩⟩,⟨⟨Z1083,Z3859,Z1083,Z1083⟩,⟨(R u16 Z1641 16),Z5424,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2499 49),Z6822,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3070,(R Z7597 u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3280,Z7722,(R Z165 u12 12)⟩,⟨Z1206,Z4516,Z1206,Z1206⟩,⟨(R u45 Z1892 45),Z5712,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2680 u84 84),(R Z7143 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3506,Z7842,(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨Z2078,Z5830,Z2078,Z2078⟩,⟨Z2819,Z7411,Z2819,Z2819⟩⟩,⟨⟨Z936,Z3722,Z936,Z936⟩,⟨Z1572,(R Z5321 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z6599 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2921 113),(R Z7503 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1113,(R Z4192 u84 84),Z1113,Z1113⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5470,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6852 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3095,Z7619,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3151 109),Z7647,(R u65 Z22 65)⟩,⟨Z1157,Z4244,Z1157,Z1157⟩,⟨(R u43 Z1789 43),Z5546,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6883,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3306,(R Z7774 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4578,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u70 Z1984 70),Z5757,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2745,(R Z7212 u74 74),Z2745,Z2745⟩⟩,⟨⟨Z618,Z3582,Z618,Z618⟩,⟨(R Z1435 u26 26),Z5254,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2174,Z6006,Z2174,Z2174⟩,⟨Z2849,Z7432,Z2849,Z2849⟩⟩,⟨⟨Z995,Z3799,Z995,Z995⟩,⟨Z1606,(R Z5376 u84 84),Z1606,Z1606⟩,⟨(R u45 Z2337 45),(R Z6784 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2983,(R Z7537 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3196,Z7665,(R u1 Z43 1)⟩,⟨Z1178,Z4332,Z1178,Z1178⟩,⟨Z1856,Z5581,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7084,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3341,(R Z7790 u94 94),(R Z348 u72 72)⟩,⟨(R u90 Z1287 90),Z4676,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),Z5776,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2771,(R (R Z7258 u74 74) u94 94),Z2771,Z2771⟩⟩,⟨⟨Z767,Z3620,Z767,Z767⟩,⟨Z1468,Z5274,Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z6302,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2868,(R Z7460 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z1044,Z3828,Z1044,Z1044⟩,⟨Z1627,(R Z5404 u84 84),Z1627,Z1627⟩,⟨Z2456,Z6803,Z2456,Z2456⟩,⟨(R u107 Z3035 107),Z7574,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3255 127),Z7683,(R u65 Z116 65)⟩,⟨Z1194,Z4402,Z1194,Z1194⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨Z2659,Z7116,Z2659,Z2659⟩⟩,⟨⟨Z406,Z3465,Z7823,Z406⟩,⟨Z1365,(R Z5196 u84 84),Z1365,Z1365⟩,⟨Z2060,Z5807,Z2060,Z2060⟩,⟨Z2787,(R Z7291 u74 74),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1515 u94 94),Z5300,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),Z6482,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2884,Z7482,Z2884,Z2884⟩⟩,⟨⟨Z1093,Z3863,Z1093,Z1093⟩,⟨Z1647,Z5428,Z1647,Z1647⟩,⟨(R u113 Z2508 113),Z6828,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3076,(R Z7601 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z194,Z3284,(R Z7738 u94 94),Z194⟩,⟨Z1210,Z4536,Z1210,Z1210⟩,⟨(R u109 Z1925 109),Z5720,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),Z7150,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3521,Z7847,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨Z2086,Z5843,Z2086,Z2086⟩,⟨Z2823,Z7416,Z2823,Z2823⟩⟩,⟨⟨Z959,Z3758,Z959,Z959⟩,⟨Z1577,(R Z5325 u84 84),Z1577,Z1577⟩,⟨(R u109 Z2315 109),Z6654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2942,Z7507,Z2942,Z2942⟩⟩,⟨⟨(R u70 Z1127 70),Z4208,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1731,Z5494,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3100,Z7623,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3171,(R Z7652 u94 94),(R u65 Z26 65)⟩,⟨Z1161,(R Z4274 u84 84),Z1161,Z1161⟩,⟨(R u107 Z1819 107),Z5554,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R (R Z7044 u74 74) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z3316,(R Z7778 u94 94),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4600,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u70 Z1989 70),Z5762,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2754,(R Z7221 u74 74),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3591,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1440 90),Z5260,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2195,(R Z6102 u74 74),Z2195,Z2195⟩,⟨Z2853,(R Z7444 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z999,Z3813,Z999,Z999⟩,⟨Z1610,(R Z5380 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6788,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u90 Z2988 90),Z7552,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3207 u94 94),Z7669,(R u65 Z64 65)⟩,⟨Z1182,Z4356,Z1182,Z1182⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨Z2628,(R Z7098 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z352,Z3395,(R Z7794 u94 94),Z352⟩,⟨(R u90 Z1335 90),Z4696,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2048 u111 111),Z5781,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2775,(R (R Z7262 u74 74) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3637,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1475,Z5281,Z1475,Z1475⟩,⟨(R u107 Z2234 107),Z6334,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2872,Z7468,Z2872,Z2872⟩⟩,⟨⟨Z1067,Z3835,Z1067,Z1067⟩,⟨(R u16 Z1631 16),(R Z5410 u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6811,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7583,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R Z3262 u111 111) 127),(R Z7699 u94 94),(R u65 Z126 65)⟩,⟨Z1198,Z4412,Z1198,Z1198⟩,⟨Z1883,Z5699,Z1883,Z1883⟩,⟨Z2666,Z7133,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z446 65),Z3493,Z7832,(R u65 Z446 65)⟩,⟨Z1374,(R Z5200 u84 84),Z1374,Z1374⟩,⟨(R u8 Z2064 8),Z5812,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2810,Z7401,Z2810,Z2810⟩⟩,⟨⟨(R Z904 u26 26),Z3686,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1521,Z5307,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z6574 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2888,Z7486,Z2888,Z2888⟩⟩,⟨⟨Z1097,Z3874,Z1097,Z1097⟩,⟨Z1669,Z5454,Z1669,Z1669⟩,⟨(R u113 Z2512 113),(R Z6839 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3082,Z7608,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R u127 Z3294 127),Z7758,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1215 8),Z4556,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7162,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3545,Z7852,(R u107 Z554 107)⟩,⟨Z1404,Z5224,Z1404,Z1404⟩,⟨Z2096,Z5850,Z2096,Z2096⟩,⟨(R u127 Z2831 127),Z7420,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z980,Z3762,Z980,Z980⟩,⟨Z1584,(R Z5333 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2952,Z7517,Z2952,Z2952⟩⟩,⟨⟨Z1134,Z4216,Z1134,Z1134⟩,⟨Z1755,Z5501,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6865,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3104,Z7628,Z3104,Z3104⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42104 ok42104)
