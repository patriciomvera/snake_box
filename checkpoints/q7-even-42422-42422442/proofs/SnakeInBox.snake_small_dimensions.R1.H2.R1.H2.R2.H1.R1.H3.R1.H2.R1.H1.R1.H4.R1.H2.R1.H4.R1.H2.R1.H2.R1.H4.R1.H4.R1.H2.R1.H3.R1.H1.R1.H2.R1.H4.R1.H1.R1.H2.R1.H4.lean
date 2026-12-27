import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s23908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 10994736874783047434250) (lf 136351656640566) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119310502109321) (lf 855777398426681386) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873101)) (node (node (lf 1171595) (lf 1117015863829921888) (lf 1171595) (lf 1171595)) (node (lf 16443187379) (lf 131955220676686) (lf 16443187379) (lf 16443187379)) (node (lf 9003002017000365523092) (lf 9003074060844199149628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093)) (node (node (lf 2080563219) (lf 9150666008041444212760) (lf 2080563219) (lf 2080563219)) (node (lf 1531963) (lf 122607895838776) (lf 1531963) (lf 1531963)) (lf 6510321741) (lf 141304224751857)) (node (node (lf 106113677910169) (lf 14228488276) (lf 106113677910169) (lf 106113677910169)) (node (lf 105565935550622) (lf 1004406083345154104) (lf 105565935550622) (lf 105565935550622)) (lf 16443613413) (lf 3359031))) (node (node (node (lf 1335435) (lf 954870333990141982) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 1062950677867495480) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140)) (node (node (lf 3154370575) (lf 94568200912920) (lf 3154370575) (lf 3154370575)) (node (lf 1098981675520901268) (lf 9298276037806919712880) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1827015) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 7084387480700872769566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010609527555859234970) (lf 1004399485067329574) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 778271) (lf 3162371)) (node (node (lf 160531180961796) (lf 1008908577555300398) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197728441) (lf 1062977070374420584) (lf 141300197728441) (lf 141300197728441)) (lf 15638257863) (lf 3522881))) (node (node (node (lf 1613957) (lf 13087719478) (lf 1613957) (lf 1613957)) (node (lf 61026049810447) (lf 9298113881832055013440) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 8707709969688055742500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584210993)) (node (node (lf 149536802717704) (lf 6863008534118911098904) (lf 149536802717704) (lf 149536802717704)) (node (lf 7010591510958326464662) (lf 1071979315988381704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5973286937) (lf 13872496542763149099064)) (node (node (lf 3959676955) (lf 9298113863140357341214) (lf 3959676955) (lf 3959676955)) (node (lf 16980091067) (lf 950362886877184042) (lf 16980091067) (lf 16980091067)) (lf 942183) (lf 3408153)) (node (node (lf 15503646887) (lf 1135023662652096558) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 1153022668803866632) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803301) (lf 3490135))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 138551887888456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925793) (lf 8781713125362212110384) (lf 925793) (lf 925793)) (lf 1085498367919587504)) (node (node (lf 10268876947) (lf 7600977376260437671960) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 1044957718626762766) (lf 16711622839) (lf 16711622839)) (lf 1827037) (lf 16980598971)) (node (node (lf 990895282853200020) (lf 1116992774689718326) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738356244511) (lf 950360688256548912) (lf 35738356244511) (lf 35738356244511)) (lf 1990819) (lf 3162407)) (node (node (lf 15637815461) (lf 102266795671606) (lf 15637815461) (lf 15637815461)) (node (lf 98531217785703672605851654) (lf 1062937482922655764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1053936882281627786) (lf 105565599039546) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044945627757707400) (lf 828759099197292592) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104396091621)) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 9150593983432754987092) (lf 16443138197) (lf 16443138197)) (node (lf 679959) (lf 1153051259730493502) (lf 679959) (lf 679959)) (lf 16712114419)) (node (node (lf 10671562903) (lf 819749700785061918) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487963) (lf 17181179987) (lf 33539064487963) (lf 33539064487963)) (lf 8389369933) (lf 141304224686273)) (node (node (lf 15101075617) (lf 15033794656) (lf 15101075617) (lf 15101075617)) (node (lf 35738356260913) (lf 950367286131720252) (lf 35738356260913) (lf 35738356260913)) (lf 16443547813) (lf 3227961))) (node (node (node (lf 1409359877) (lf 107214598930486) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060971) (lf 8855337980866691924032) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480331) (lf 1062952876890751036) (lf 15906480331) (lf 15906480331)) (lf 132507192090831)) (node (node (lf 113810124955787) (lf 954857689203769368) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930803) (lf 116009886015530) (lf 34638441930803) (lf 34638441930803)) (lf 1630359) (lf 16712130791)) (node (node (lf 10330573028832560971784) (lf 9150485867354883948574) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224218816401005428890) (lf 1004407181648838694) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1843297) (lf 3318163)) (node (node (lf 1417381) (lf 12885426222) (lf 1417381) (lf 1417381)) (node (lf 141300197630113) (lf 1071986468652433516) (lf 141300197630113) (lf 141300197630113)) (lf 16040911015) (lf 3293509))) (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (node (lf 647241) (lf 1153052357631524902) (lf 647241) (lf 647241)) (lf 7584161841)) (node (node (lf 10134659219) (lf 9297978751853001097240) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1004393985898496014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885013) (lf 141303956185305)) (node (node (lf 1532059) (lf 9298239963929923944478) (lf 1532059) (lf 1532059)) (node (lf 1581245) (lf 1004410480452206634) (lf 1581245) (lf 1581245)) (lf 1925349) (lf 3359007)) (node (node (lf 11879637157) (lf 15033172014) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 1153025967338799112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241481) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 1117004870861127756) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550856883) (lf 116561923440716) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 1153055656837546032) (lf 1728707) (lf 1728707)) (lf 7852679219)) (node (node (lf 10268876933) (lf 112160387203096) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 140752454795278) (lf 12416639129) (lf 12416639129)) (lf 1810587) (lf 2072701)) (node (node (lf 10551960982613777399822) (lf 954865387127341114) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148527) (lf 950367285326413872) (lf 34638576148527) (lf 34638576148527)) (lf 7852597349) (lf 3162411)) (node (node (lf 12416589961) (lf 109963377180726) (lf 12416589961) (lf 12416589961)) (node (lf 15503843527) (lf 828752502127525924) (lf 15503843527) (lf 15503843527)) (lf 16846282987) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 107213927677976) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 8265060181606887161914) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 1044931881311469616) (lf 1663051) (lf 1663051)) (lf 139104396091565)) (node (node (lf 1679499) (lf 16644333688) (lf 1679499) (lf 1679499)) (node (lf 12416491669) (lf 131955623329876) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 1153052362060709992) (lf 1777875) (lf 1777875)) (lf 16980582645)) (node (node (lf 12282159251) (lf 11544018974) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1004399484933111844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1843421) (lf 141303956119745)) (node (node (lf 319523) (lf 837769590141796398) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 1071972722408276028) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449944167) (lf 3178813))) (node (node (node (lf 4630683653) (lf 1597612) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994319) (lf 7600977398250670227520) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 1062977066146562152) (lf 7449731087) (lf 7449731087)) (lf 131957436235982)) (node (node (lf 113259295359110) (lf 11543969816) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104703966975552176150) (lf 950352988990685192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510288981) (lf 1117028513516142774)) (node (node (lf 7969714099905612644488) (lf 8855355976573503766558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 173727132655674) (lf 1071979318001647654) (lf 173727132655674) (lf 173727132655674)) (lf 1013431976714764448) (lf 3178761)) (node (node (lf 15369347237) (lf 1008918473160097838) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 792721504474628104) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13282196226605860044900) (lf 3342667))) (node (node (node (lf 4764852231) (lf 954870336271843392) (lf 4764852231) (lf 4764852231)) (node (lf 7583834161) (lf 112163608428616) (lf 7583834161) (lf 7583834161)) (node (lf 7583932489) (lf 1153019372953288752) (lf 7583932489) (lf 7583932489)) (lf 141303419363561)) (node (node (lf 1220629) (lf 8264979098121896673304) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1004399483456716814) (lf 66524279136281) (lf 66524279136281)) (lf 15101272217) (lf 9445854497302812229816)) (node (node (lf 12550627475) (lf 102266124582958) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 1062972119015325738) (lf 16980123837) (lf 16980123837)) (lf 1925351) (lf 3490079)) (node (node (lf 12416589991) (lf 16912449582) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 140748226936846) (lf 125908377247941) (lf 125908377247941)) (lf 16712016073) (lf 3514795))) (node (node (node (lf 10268778629) (lf 13691805772) (lf 10268778629) (lf 10268778629)) (node (lf 16308986035) (lf 9298239989218691383372) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 1153025970560024632) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 1220741) (lf 8855392002071987912728) (lf 1220741) (lf 1220741)) (node (lf 12953526425) (lf 1004399483859370004) (lf 12953526425) (lf 12953526425)) (lf 1728715) (lf 14020088513050138345532)) (node (node (lf 105014031999119) (lf 12886310976) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405495) (lf 1062965522348212272) (lf 106115691405495) (lf 106115691405495)) (lf 7315693605) (lf 3178801)) (node (node (lf 828759099600830600) (lf 112162400469046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 140748495519780) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 8265096210403906191418) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 846774597218435122) (lf 13893214411) (lf 13893214411)) (lf 139104127393965)) (node (node (lf 112161729888388) (lf 774706007527112728) (lf 112161729888388) (lf 112161729888388)) (node (lf 16443220133) (lf 131956428636256) (lf 16443220133) (lf 16443220133)) (lf 1777815) (lf 16980549861)) (node (node (lf 6715326495144419672198) (lf 7822239229252087496734) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610995) (lf 140752454975524) (lf 138001528610995) (lf 138001528610995)) (lf 16980353229) (lf 1157563659344150720)) (node (node (lf 1368227) (lf 1008906378532012078) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 140752455188542) (lf 141300197744825) (lf 141300197744825)) (lf 7986798631) (lf 3375425))) (node (node (node (lf 11074084997) (lf 138549404860462) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 112163071557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 1099008062188847212) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7584211053)) (node (node (lf 3288457225) (lf 1008889885857529880) (lf 3288457225) (lf 3288457225)) (node (lf 135802505339063) (lf 1004406080123928584) (lf 135802505339063) (lf 135802505339063)) (lf 6510288969) (lf 13872496543863466164280)) (node (node (lf 7969822190145161560200) (lf 8855364983772758523934) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557187757) (lf 1004399485335765034) (lf 106115557187757) (lf 106115557187757)) (lf 843877) (lf 3277077)) (node (node (lf 10847144912193109418018) (lf 13690830894) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 140748226887688) (lf 1614019) (lf 1614019)) (lf 132506789404873) (lf 3490133))) (node (node (node (lf 10134610055) (lf 1135014321366990912) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (node (lf 925773) (lf 1153029268558086192) (lf 925773) (lf 925773)) (lf 132507057856689)) (node (node (lf 1243039678253408274) (lf 9298023787849274884120) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1405189058732695576) (lf 950362884998135822) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 9150593986187708924056) (lf 2056315)) (node (node (lf 1319061) (lf 900819992575541302) (lf 1319061) (lf 1319061)) (node (lf 16980091053) (lf 1099000916034355242) (lf 16980091053) (lf 16980091053)) (lf 1990891) (lf 3227941)) (node (node (lf 15637880999) (lf 7822257256844736544822) (lf 15637880999) (lf 15637880999)) (node (lf 8412634141899923931268) (lf 8707709957593427836942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742795) (lf 3211625))) (node (node (node (lf 900803497552822404) (lf 1117009266760155220) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 9150539936938691559502) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 8707746011679214305340) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867123)) (node (node (lf 1677910035) (lf 8855446045267516456984) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 1062972117538930708) (lf 16711622809) (lf 16711622809)) (lf 1663131) (lf 9445872513900345000124)) (node (node (lf 8191210140077751713934) (lf 13691617356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144299327646) (lf 1099000916437008432) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906709733) (lf 3195187)) (node (node (lf 1044936280432230536) (lf 9150593966940080570422) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259970569) (lf 140748629737510) (lf 57729259970569) (lf 57729259970569)) (lf 13429788193594314408036) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 138550679928886) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 1071950180540858410) (lf 128106595131529) (lf 128106595131529)) (lf 132507057873069)) (node (node (lf 1269899) (lf 1117015865977405536) (lf 1269899) (lf 1269899)) (node (lf 12685041829) (lf 9298276019115222040654) (lf 12685041829) (lf 12685041829)) (node (lf 974937) (lf 1153051259596275772) (lf 974937) (lf 974937)) (lf 66528306045013)) (node (node (lf 2080563207) (lf 131951596797976) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399027) (lf 122608164274236) (lf 34638710399027) (lf 34638710399027)) (lf 8389402717) (lf 141304224751841)) (node (node (lf 123705863954585) (lf 1080987067414872160) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844192414) (lf 1004407182856798264) (lf 105015844192414) (lf 105015844192414)) (lf 15906676933) (lf 3424567))) (node (node (node (lf 1597579) (lf 10940039198) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 1098979474886524984) (lf 59928551710789) (lf 59928551710789)) (lf 9298240007367613317292)) (node (node (lf 5301854223) (lf 819749700382408728) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675118133396) (lf 136355548954736) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 2023647) (lf 8121147507)) (node (node (lf 10330573028832560988180) (lf 102265185058846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029098) (lf 1004400584578973734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1843423) (lf 3187075)) (node (node (lf 160535408844834) (lf 12482723886) (lf 160535408844834) (lf 160535408844834)) (node (lf 106115557105825) (lf 1071984269629177960) (lf 106115557105825) (lf 106115557105825)) (lf 15638257831) (lf 3547567))) (node (node (node (lf 13221666949) (lf 918841538850160698) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585063) (lf 116561118134336) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231113) (lf 1153052357497307172) (lf 5302231113) (lf 5302231113)) (lf 7584194665)) (node (node (lf 1204243) (lf 7527091320773662916632) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1099000913752653832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901657) (lf 141303956300009)) (node (node (lf 1302683) (lf 116558836432926) (lf 1302683) (lf 1302683)) (node (lf 139100906021037) (lf 950363986388828202) (lf 139100906021037) (lf 139100906021037)) (lf 942187) (lf 3424537)) (node (node (lf 15503515783) (lf 14227767342) (lf 15503515783) (lf 15503515783)) (node (lf 46734143692805) (lf 8707709954294892953608) (lf 46734143692805) (lf 46734143692805)) (lf 132506789388489) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 1008918477656555596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357227327522) (lf 8265069198701746569292) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728595) (lf 9003074054247129382960) (lf 1728595) (lf 1728595)) (lf 1153054011731837104)) (node (node (lf 10268876947) (lf 7822338305145354944536) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 1062972117136277518) (lf 12953526455) (lf 12953526455)) (lf 1810643) (lf 16846315707)) (node (node (lf 1302559) (lf 1135007173199233078) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1004403883784994864) (lf 35738356211759) (lf 35738356211759)) (lf 8929278100447367282850) (lf 3211559)) (node (node (lf 12416491657) (lf 7822284278442500816950) (lf 12416491657) (lf 12416491657)) (node (lf 13893181639) (lf 140748226986004) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 3342701)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 7527172404258653405242) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 846773497706807344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057823949)) (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (node (lf 12685090981) (lf 9298167936022699835476) (lf 12685090981) (lf 12685090981)) (node (lf 974919) (lf 1153055658179723332) (lf 974919) (lf 974919)) (lf 16980549875)) (node (node (lf 10268893319) (lf 837764099294576670) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232307) (lf 17181696160) (lf 67624059232307) (lf 67624059232307)) (lf 15101305045) (lf 141304224555201)) (node (node (lf 123708011454617) (lf 16107536496) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356228145) (lf 1004410481660166204) (lf 35738356228145) (lf 35738356228145)) (lf 15369543845) (lf 3277113))) (node (node (node (lf 2483101701) (lf 1409059) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994343) (lf 9150485886046581620800) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 140750106132540) (lf 15906480325) (lf 15906480325)) (lf 132507192058063)) (node (node (lf 113810124955783) (lf 1008900884732313624) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796967) (lf 1004380791356112904) (lf 31339772796967) (lf 31339772796967)) (lf 2023575) (lf 16712130743)) (node (node (lf 101715631349897) (lf 9298059819944828796958) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 1004410480183771174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457348696) (lf 3326211)) (node (node (lf 15369347237) (lf 1117002666804314158) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 1099008066416705644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9076870068535266164902) (lf 3342661))) (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 136352327729216) (lf 4362477615) (lf 4362477615)) (node (lf 794703) (lf 1153018273038991402) (lf 794703) (lf 794703)) (lf 132507192107241)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 950352989393338382) (lf 1515577) (lf 1515577)) (lf 14564368537) (lf 141303956185273)) (node (node (lf 10671579283) (lf 131951999451166) (lf 10671579283) (lf 10671579283)) (node (lf 16980123837) (lf 1044951123436044330) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3408159)) (node (node (lf 12416508069) (lf 16107044910) (lf 12416508069) (lf 12416508069)) (node (lf 117111747322053) (lf 8560172030501967134728) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803273) (lf 3408225))) (node (node (node (lf 10268778631) (lf 13690830883) (lf 10268778631) (lf 10268778631)) (node (lf 12282388627) (lf 9150593979034708475980) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 8707709977384637136946) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 1253525) (lf 9150512885654113337368) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 1004393986301149204) (lf 16711622839) (lf 16711622839)) (lf 1827019) (lf 68727329366077)) (node (node (lf 10551960982613777367054) (lf 1008908582655885370) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 1004410480854859824) (lf 34638576148511) (lf 34638576148511)) (lf 7047258181) (lf 3195179)) (node (node (lf 15637881009) (lf 7822338321638029361206) (lf 15637881009) (lf 15637881009)) (node (lf 13893165191) (lf 846766900637040676) (lf 13893165191) (lf 13893165191)) (lf 16040943819) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 8855355991966666555450) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 1062946279820984368) (lf 5302231115) (lf 5302231115)) (lf 132507057627309)) (node (node (lf 1417349) (lf 16644595832) (lf 1417349) (lf 1417349)) (node (lf 16443187365) (lf 9298276022413756923988) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 1153052362329145452) (lf 1827033) (lf 1827033)) (lf 16712114405)) (node (node (lf 10671546503) (lf 819741997224280094) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124557991190806554) (lf 950362886474530852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14832804045) (lf 141303419248833)) (node (node (lf 352291) (lf 918834384642424878) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1071979319478042684) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047274567) (lf 3244349))) (node (node (node (lf 4630814725) (lf 107215269134382) (lf 4630814725) (lf 4630814725)) (node (lf 61027123601455) (lf 8265060184905422045248) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532717255) (lf 1071984265401319528) (lf 131405532717255) (lf 131405532717255)) (lf 131407344877774)) (node (node (lf 113260302033034) (lf 837753097467314200) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104730989123407757334) (lf 1004396184519131144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973385289) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 9150503881753393463326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423205656265465914) (lf 1099000915765919782) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 9445746397716005191840) (lf 3293449)) (node (node (lf 1368103) (lf 1080976068271767598) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 828750301493657608) (lf 565315) (lf 565315)) (lf 13282160193960349040712) (lf 3375445))) (node (node (node (lf 9597689991) (lf 1008913531800387648) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154990) (lf 8265069196502723313736) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 630857) (lf 8707709976285125509168) (lf 630857) (lf 630857)) (lf 132507192074417)) (node (node (lf 46730922074131) (lf 8855274908481676066840) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 1004400582968360974) (lf 66524816023577) (lf 66524816023577)) (lf 16711885001) (lf 9187586568371679461560)) (node (node (lf 12550627467) (lf 138550008840238) (lf 12550627467) (lf 12550627467)) (node (lf 1548461) (lf 1071972721200316458) (lf 1548461) (lf 1548461)) (lf 1990887) (lf 3522847)) (node (node (lf 11879637129) (lf 7084387493895012302902) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 1153018271159943182) (lf 117111747289221) (lf 117111747289221)) (lf 9150666052579048063176) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 13825064995) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308920467) (lf 131955086458956) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 1153051259327840312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 14295408773) (lf 9150539907251877609496) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1004407180440879124) (lf 16711688377) (lf 16711688377)) (lf 2056403) (lf 141304224768245)) (node (node (lf 8191075032088930599054) (lf 1080973873275338824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405471) (lf 1062972119417978928) (lf 106115691405471) (lf 106115691405471)) (lf 7852564549) (lf 3211569)) (node (node (lf 1044936280432230564) (lf 113261912113206) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259986953) (lf 765703206855852070) (lf 57729259986953) (lf 57729259986953)) (lf 9224444023324234301610) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (node (lf 12685025453) (lf 8855392020763685584954) (lf 12685025453) (lf 12685025453)) (node (lf 15772278987) (lf 855781796473192498) (lf 15772278987) (lf 15772278987)) (lf 9298240007368016167116)) (node (node (lf 1171471) (lf 711652307095502872) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 9298276029010826690656) (lf 16443023509) (lf 16443023509)) (lf 1728711) (lf 16980549845)) (node (node (lf 1253401) (lf 8264961087021922041886) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 950352991003951142) (lf 105015911211163) (lf 105015911211163)) (lf 1810637) (lf 1157563658807279808)) (node (node (lf 1400995) (lf 1135007169977434158) (lf 1400995) (lf 1400995)) (node (lf 106115691323553) (lf 1062972120760156228) (lf 106115691323553) (lf 106115691323553)) (lf 6912794663) (lf 3408193))) (node (node (node (lf 13221568645) (lf 1335342) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 8265069192104676802624) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 140753327358060) (lf 999912930287337614) (lf 999912930287337614)) (lf 62129856946225)) (node (node (lf 122889) (lf 1116976278525034520) (lf 122889) (lf 122889)) (node (lf 105015642841255) (lf 950363984107126792) (lf 105015642841255) (lf 105015642841255)) (lf 8120967257) (lf 13872496543863466033208)) (node (node (lf 1269787) (lf 113260301500446) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 950357389318963242) (lf 12953559227) (lf 12953559227)) (lf 876645) (lf 3293461)) (node (node (lf 10847144907794593103878) (lf 13825065006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 1153012773199069192) (lf 1630403) (lf 1630403)) (lf 16175145191) (lf 3359063))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 16174817457) (lf 9150666034429723279432) (lf 16174817457) (lf 16174817457)) (node (lf 7584096329) (lf 8707908134668730171440) (lf 7584096329) (lf 7584096329)) (lf 141303419347121)) (node (node (lf 10182981044251920580612) (lf 105563317338136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 1004406080526581774) (lf 12953526455) (lf 12953526455)) (lf 761883) (lf 8389615675)) (node (node (lf 1548449) (lf 918834391085056054) (lf 1548449) (lf 1548449)) (node (lf 1564735) (lf 140751649718314) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3260709)) (node (node (lf 15637733513) (lf 8264979114614571089974) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 1153025967741452302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742763) (lf 3309929))) (node (node (node (lf 1138699) (lf 1117009268907638868) (lf 1138699) (lf 1138699)) (node (lf 12685090995) (lf 116562057658446) (lf 12685090995) (lf 12685090995)) (node (lf 9003002018649834406084) (lf 8707908141265799938108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306159701)) (node (node (lf 2080579607) (lf 9150593950447406153752) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 116009886548010) (lf 12953526425) (lf 12953526425)) (lf 2056347) (lf 9445872513899808129212)) (node (node (lf 10805829785) (lf 13825835086) (lf 10805829785) (lf 10805829785)) (node (lf 105565935583414) (lf 140752455073840) (lf 105565935583414) (lf 105565935583414)) (lf 16443580645) (lf 3227955)) (node (node (lf 1044936280432214152) (lf 9298167919530025418806) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047028745) (lf 792727003643379754) (lf 7047028745) (lf 7047028745)) (lf 13429734148749317144652) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 8265006138411358617658) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874296258756) (lf 140748898172970) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 139104127639757)) (node (node (lf 1400971) (lf 1135030264486920288) (lf 1400971) (lf 1400971)) (node (lf 12013838485) (lf 136353267253326) (lf 12013838485) (lf 12013838485)) (node (lf 729111) (lf 8560172060188781084734) (lf 729111) (lf 729111)) (lf 13724936101522781798484)) (node (node (lf 3691241495) (lf 136349643374616) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399019) (lf 122608298491966) (lf 34638710399019) (lf 34638710399019)) (lf 6241820749) (lf 141304224751809)) (node (node (lf 12953329817) (lf 1117015864433901664) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 1071979319209607224) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3506487))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 138550948364346) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315497029) (lf 140749837697080) (lf 7315497029) (lf 7315497029)) (lf 1957999)) (node (node (lf 5301985295) (lf 837764098891923480) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675520786580) (lf 138554572243056) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1826967) (lf 8121147447)) (node (node (lf 84628054252196339615170568) (lf 7600923336363444011038) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 950362886608748582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1827023) (lf 3252619)) (node (node (lf 1315106069256880132) (lf 954868679756480558) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115288670369) (lf 1099005867393450088) (lf 106115288670369) (lf 106115288670369)) (lf 16577847527) (lf 3178821))) (node (node (node (lf 13221798021) (lf 1008913531397734458) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 8855446067257749012544) (lf 61026049777679) (lf 61026049777679)) (node (lf 647245) (lf 1153018272770555942) (lf 647245) (lf 647245)) (lf 62129722695729)) (node (node (lf 3422724115) (lf 7822239225953552613400) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 122606285078542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101272277) (lf 141303956283625)) (node (node (lf 1269907) (lf 9298167906335885885470) (lf 1269907) (lf 1269907)) (node (lf 16980091067) (lf 1004407181917274154) (lf 16980091067) (lf 16980091067)) (lf 106994141370981130044981282) (lf 3490073)) (node (node (lf 127005875298439) (lf 1117015860944044078) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 7231979435594699227144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175145189) (lf 3391835))) (node (node (node (lf 1122313) (lf 1008918479804039244) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 113263388508236) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 1153051258790969392) (lf 696403) (lf 696403)) (lf 1153054011731804336)) (node (node (lf 1220755) (lf 8265060162915189489688) (lf 1220755) (lf 1220755)) (node (lf 106115288719513) (lf 1071979316391034894) (lf 106115288719513) (lf 106115288719513)) (lf 1810635) (lf 16846250171)) (node (node (lf 10551960965571011592206) (lf 12215222326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 1004406082808283184) (lf 35738356211743) (lf 35738356211743)) (lf 1876069) (lf 3227943)) (node (node (lf 15637880997) (lf 9298023804341949300790) (lf 15637880997) (lf 15637880997)) (node (lf 15503794375) (lf 8707709960891962720276) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (node (lf 1044953874296258696) (lf 855780696961564720) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057823917)) (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (node (lf 12685090965) (lf 123159530176596) (lf 12685090965) (lf 12685090965)) (node (lf 974871) (lf 8781713156148537688168) (lf 974871) (lf 974871)) (lf 16443662549)) (node (node (lf 12282175639) (lf 1080958479173025822) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 950352990869733412) (lf 34638576115755) (lf 34638576115755)) (lf 15101305037) (lf 141303956250849)) (node (node (lf 1008911880453079192) (lf 16644407416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222010417) (lf 1062965523153518652) (lf 35738222010417) (lf 35738222010417)) (lf 9003074085041038983332) (lf 3309881))) (node (node (node (lf 4630585349) (lf 1409187) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 9298059838636526469184) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 140750240350270) (lf 15906611405) (lf 15906611405)) (lf 131957436268774)) (node (node (lf 86871016292486) (lf 1080958478770372632) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638441930791) (lf 1004384089891045384) (lf 34638441930791) (lf 34638441930791)) (lf 9076798002143725928598) (lf 16577880247)) (node (node (lf 119309428007049) (lf 109961766567966) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 1044957720237375526) (lf 1548349) (lf 1548349)) (lf 141302345441441) (lf 3350935)) (node (node (lf 1351813) (lf 13422362670) (lf 1351813) (lf 1351813)) (node (lf 9445602264933595545776) (lf 720654014831771656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1908841) (lf 3293511))) (node (node (node (lf 4764803079) (lf 900827140743299136) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (node (lf 925775) (lf 8707709972986590625834) (lf 925775) (lf 925775)) (lf 141303419363565)) (node (node (lf 12013723795) (lf 7527109335172172431384) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 1004396184921784334) (lf 35737953558553) (lf 35737953558553)) (lf 15101272265) (lf 9445854497302812360920)) (node (node (lf 10671579275) (lf 136350046027806) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 1044957720505810986) (lf 12953559213) (lf 12953559213)) (lf 1876163) (lf 3440927)) (node (node (lf 11208532105) (lf 1135043453861691438) (lf 11208532105) (lf 11208532105)) (node (lf 125907840344261) (lf 1153029265873731592) (lf 125907840344261) (lf 125907840344261)) (lf 16712081641) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 13691543628) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308953267) (lf 9298167931624653324364) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 8707709980683172020280) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 14295441557) (lf 113259898847256) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 950352989795991572) (lf 136901614297241) (lf 136901614297241)) (lf 2056415) (lf 14020088513050675347548)) (node (node (lf 105014166282391) (lf 1116994973712973882) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576082975) (lf 1044951123838697520) (lf 34638576082975) (lf 34638576082975)) (lf 7047258149) (lf 3244331)) (node (node (lf 15637815433) (lf 8265060179407863906358) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 1044925284241702948) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 954852741401444376) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 112162668904506) (lf 15906218155) (lf 15906218155)) (node (lf 7181295691) (lf 1071953479075741744) (lf 7181295691) (lf 7181295691)) (lf 139104127590605)) (node (node (lf 1679493) (lf 16912769148) (lf 1679493) (lf 1679493)) (node (lf 16443187349) (lf 136353669906516) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 1153055660864077932) (lf 1777863) (lf 1777863)) (lf 16712114389)) (node (node (lf 12282224791) (lf 1008893184392413214) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559987) (lf 1004407181514620964) (lf 105016045559987) (lf 105016045559987)) (lf 16980353237) (lf 1157563659344281824)) (node (node (lf 417827) (lf 927841584031383598) (lf 417827) (lf 417827)) (node (lf 106115691421873) (lf 1044957721847988286) (lf 106115691421873) (lf 106115691421873)) (lf 7047274535) (lf 3277117))) (node (node (node (lf 1122437) (lf 123156241842222) (lf 1122437) (lf 1122437)) (node (lf 61026184060943) (lf 8855355995265201438784) (lf 61026184060943) (lf 61026184060943)) (node (lf 113813078204559) (lf 140753058922600) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 113260302033030) (lf 918817891967942680) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015777091751) (lf 1004399483054063624) (lf 105015777091751) (lf 105015777091751)) (lf 8120901717) (lf 66528306077753)) (node (node (lf 7969822186296669536392) (lf 9298077834343338311710) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 173731159187514) (lf 140751649685542) (lf 173731159187514) (lf 173731159187514)) (lf 1153045214564941984) (lf 3457297)) (node (node (lf 56628540203047) (lf 1117004865827602478) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 846764700003172360) (lf 581699) (lf 581699)) (lf 13282196222757368004680) (lf 3391829))) (node (node (node (lf 11208302727) (lf 1080971125838446656) (lf 11208302727) (lf 11208302727)) (node (lf 12953460909) (lf 9150539933640156676168) (lf 12953460909) (lf 12953460909)) (node (lf 7584096333) (lf 1153024870511509552) (lf 7584096333) (lf 7584096333)) (lf 141303419363505)) (node (node (lf 46730922074117) (lf 102264782405656) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405158271937331224) (lf 950360685974847502) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 14564270233) (lf 9445854497302006923448)) (node (node (lf 1319067) (lf 1409070) (lf 1319067) (lf 1319067)) (node (lf 16980091053) (lf 1071979318270083114) (lf 16980091053) (lf 16980091053)) (lf 1892547) (lf 3178789)) (node (node (lf 15637815463) (lf 7379535399074901999670) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 7010591488410552565774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925227) (lf 3195235))) (node (node (node (lf 13490004101) (lf 13826023502) (lf 13490004101) (lf 13490004101)) (node (lf 133603213631667) (lf 136353133035596) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 8707718990081450033212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 1745045) (lf 9298113859841822457880) (lf 1745045) (lf 1745045)) (node (lf 1515673) (lf 1004410478975811604) (lf 1515673) (lf 1515673)) (lf 1728667) (lf 141304224719085)) (node (node (lf 8191210140627843104918) (lf 13423181896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 1071972721602969648) (lf 106115691372703) (lf 106115691372703)) (lf 7852564517) (lf 3244337)) (node (node (lf 1044931881714614408) (lf 8265096208204882935862) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7047028805) (lf 792724804620124198) (lf 7047028805) (lf 7047028805)) (lf 1941613) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (node (lf 13893197963) (lf 140749435043890) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167084)) (node (node (lf 2080497675) (lf 7600770210677578252312) (lf 2080497675) (lf 2080497675)) (node (lf 846777896962130068) (lf 136354475212896) (lf 846777896962130068) (lf 846777896962130068)) (lf 2023635) (lf 16443547861)) (node (node (lf 31337759285257) (lf 9297978755151535980574) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 1004396186532397094) (lf 138001528610987) (lf 138001528610987)) (lf 2072797) (lf 1157561459784024256)) (node (node (lf 1466531) (lf 12214255662) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 1099000917779185732) (lf 141300197744817) (lf 141300197744817)) (lf 16040927463) (lf 3440961))) (node (node (node (lf 1220741) (lf 1597486) (lf 1220741) (lf 1220741)) (node (lf 34637770743823) (lf 8855365002464456196160) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071978770998050958) (lf 140753864228980) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7584211049)) (node (node (lf 401423) (lf 1134990677302951960) (lf 401423) (lf 401423)) (node (lf 135801968418983) (lf 1004407179635572744) (lf 135801968418983) (lf 135801968418983)) (lf 6510288921) (lf 113643491687329514818043960)) (node (node (lf 2080595987) (lf 8265096195010743402526) (lf 2080595987) (lf 2080595987)) (node (lf 12685107373) (lf 950360687853895722) (lf 12685107373) (lf 12685107373)) (lf 942181) (lf 3326229)) (node (node (lf 10847144912192639614982) (lf 1008922871206674478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 1153014972222357512) (lf 1663171) (lf 1663171)) (lf 136904835915977) (lf 3408215))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685164) (lf 131954818023496) (lf 131954281685164) (lf 131954281685164)) (node (lf 794697) (lf 8781695110963702595632) (lf 794697) (lf 794697)) (lf 141303419314353)) (node (node (lf 1243039678052057092) (lf 7822320290746845429784) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515703) (lf 1004407180038225934) (lf 1515703) (lf 1515703)) (lf 679963) (lf 16980599027)) (node (node (lf 1810593) (lf 954863188104085558) (lf 1810593) (lf 1810593)) (node (lf 35738356244535) (lf 140752455024682) (lf 35738356244535) (lf 35738356244535)) (lf 1925283) (lf 3309861)) (node (node (lf 12416589989) (lf 8855274924974350483510) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1153029266276384782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960491) (lf 3342697))) (node (node (node (lf 2885804043) (lf 1135023665269669972) (lf 2885804043) (lf 2885804043)) (node (lf 12416606373) (lf 8855446074954330406990) (lf 12416606373) (lf 12416606373)) (node (lf 8117540287063797563540) (lf 8781695117560772362300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415253)) (node (node (lf 1677910023) (lf 9298167903037351002136) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 116010289201200) (lf 16711688377) (lf 16711688377)) (lf 9224371956932425629850) (lf 9335178535360133824700)) (node (node (lf 12953329823) (lf 1008922876307046484) (lf 12953329823) (lf 12953329823)) (node (lf 864796144299327646) (lf 1004410480989077554) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638241477) (lf 3309875)) (node (node (lf 10994520702000933650442) (lf 123157516910646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 801734202898137130) (lf 110514274869385) (lf 110514274869385)) (lf 13429788193594314358860) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 837764100167843978) (lf 9298023806540972556346) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 801737501433020464) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127639725)) (node (node (lf 1663115) (lf 15033720928) (lf 1663115) (lf 1663115)) (node (lf 16443138213) (lf 138552290541646) (lf 16443138213) (lf 16443138213)) (node (lf 974931) (lf 1153029269497610302) (lf 974931) (lf 974931)) (lf 13724936103172250566740)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 130856850292846) (lf 33539064487979) (lf 33539064487979)) (lf 8389369941) (lf 141304224686305)) (node (node (lf 15100813465) (lf 1135030262943416416) (lf 15100813465) (lf 15100813465)) (node (lf 35738356260921) (lf 1004407183125233724) (lf 35738356260921) (lf 35738356260921)) (lf 16443547845) (lf 3211577))) (node (node (node (lf 1089541) (lf 100067102187574) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 8265042170506912530496) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980293) (lf 855787294031331388) (lf 13758980293) (lf 13758980293)) (lf 110620845065368920025317422)) (node (node (lf 43433863667727) (lf 918828892184739864) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (lf 2023623) (lf 16712130803)) (node (node (lf 10330573028832560988168) (lf 105563719991326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150619963546) (lf 1004406082137194534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1826975) (lf 3260675)) (node (node (lf 1315106069256880132) (lf 1008911876090232878) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197695665) (lf 1071986467847127148) (lf 141300197695665) (lf 141300197695665)) (lf 16040911047) (lf 3195205))) (node (node (node (lf 1105927) (lf 1080966172666970147) (lf 1105927) (lf 1105927)) (node (lf 61027123585039) (lf 123158187999296) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510207049) (lf 8707709970787567370278) (lf 6510207049) (lf 6510207049)) (lf 7584194609)) (node (node (lf 3422740499) (lf 8264961083723387158552) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 1004392886386851854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 141303956283577)) (node (node (lf 1269899) (lf 123155906297886) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 950367284923760682) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3522841)) (node (node (lf 1035927981061849222) (lf 1135030259721961518) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 8560145008904202862600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712016101) (lf 3318163))) (node (node (node (lf 4899151881) (lf 1080976073842098252) (lf 4899151881) (lf 4899151881)) (node (lf 11289920815357025861650) (lf 8265096220299510841420) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 1153052358302613552) (lf 1745107) (lf 1745107)) (lf 1153054011597586608)) (node (node (lf 14295408787) (lf 8855355973274968883224) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 140751649488910) (lf 136902151184567) (lf 136902151184567)) (lf 2056413) (lf 1135045111048913082)) (node (node (lf 10551960982613777399830) (lf 900822191598796858) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356146207) (lf 1004407182319927344) (lf 35738356146207) (lf 35738356146207)) (lf 7315726437) (lf 3326247)) (node (node (lf 15637717129) (lf 105565330604086) (lf 15637717129) (lf 15637717129)) (node (lf 13490512007) (lf 792723705108496420) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 94568939978776) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 7822338323837052616762) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296242312) (lf 882802294725836848) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104396091597)) (node (node (lf 1417355) (lf 16107724912) (lf 1417355) (lf 1417355)) (node (lf 16443220153) (lf 9298239993616737894484) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038938879508502) (lf 1153051262549065832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104933028053)) (node (node (lf 10671546515) (lf 1116987276192055326) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 1004396186398179364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980386013) (lf 141303956250817)) (node (node (lf 303139) (lf 16912842876) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1062972120223285308) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892455) (lf 3359035))) (node (node (node (lf 2483200005) (lf 1409091) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 109964048269376) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 140750643003460) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 131957436268750)) (node (node (lf 927828394254614662) (lf 1116987275789402136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 1004393985495842824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1777753) (lf 16577781943)) (node (node (lf 6789122479188201341064) (lf 8265060166213724373022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 1062972118746890278) (lf 68723839311931) (lf 68723839311931)) (lf 1153045214564942040) (lf 3547567)) (node (node (lf 1876133) (lf 927853678659469358) (lf 1876133) (lf 1876133)) (node (lf 9445602264933595545760) (lf 1152999579059339272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528037642313) (lf 3293515))) (node (node (node (lf 2617368583) (lf 918841539252813888) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 8855355999663247949896) (lf 7583703087) (lf 7583703087)) (node (lf 6510190665) (lf 1153052357899960362) (lf 6510190665) (lf 6510190665)) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 7822257240352062128152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 950356287928270862) (lf 66524816023607) (lf 66524816023607)) (lf 16711950553) (lf 9445854497302812360888)) (node (node (lf 12550660251) (lf 138549069316126) (lf 12550660251) (lf 12550660251)) (node (lf 139101174472877) (lf 1062965521945559082) (lf 139101174472877) (lf 139101174472877)) (lf 1876131) (lf 3473695)) (node (node (lf 15637733541) (lf 16643981358) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853765) (lf 792721504877281294) (lf 117111478853765) (lf 117111478853765)) (lf 16175145161) (lf 3490145))) (node (node (node (lf 13490004103) (lf 13690830915) (lf 13490004103) (lf 13490004103)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 7231979461982978293816) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 1581241) (lf 1004396185324437524) (lf 1581241) (lf 1581241)) (lf 1826971) (lf 14020088513050675216444)) (node (node (lf 105014166282383) (lf 12483657786) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638307647519) (lf 1044957720908464176) (lf 34638307647519) (lf 34638307647519)) (lf 7852630117) (lf 3309867)) (node (node (lf 15637880969) (lf 9298077847537477845046) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 1062939682751217700) (lf 57729259987013) (lf 57729259987013)) (lf 16846250155) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10200834072) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 113262180548666) (lf 11879686309) (lf 11879686309)) (node (lf 99740291179273090748661770) (lf 140749300826160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104127590573)) (node (node (lf 1679533) (lf 16913031292) (lf 1679533) (lf 1679533)) (node (lf 12684927125) (lf 138552693194836) (lf 12684927125) (lf 12684927125)) (lf 2023641) (lf 139104664461525)) (node (node (lf 12282159239) (lf 10603577374) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 140751649669156) (lf 105015911276715) (lf 105015911276715)) (lf 1810645) (lf 1157563659344281792)) (node (node (lf 1351843) (lf 954863182198259758) (lf 1351843) (lf 1351843)) (node (lf 141300197744829) (lf 1071979319612260414) (lf 141300197744829) (lf 141300197744829)) (lf 7449927719) (lf 3350935))) (node (node (node (lf 10000343173) (lf 136350381572142) (lf 10000343173) (lf 10000343173)) (node (lf 34637770743847) (lf 9298077853035035983936) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 1071986464424575084) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 927828394254614662) (lf 954846689523777560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 1004403881100640264) (lf 105015777091735) (lf 105015777091735)) (lf 5973385241) (lf 13872496543863466164312)) (node (node (lf 7969822190145161576584) (lf 112160789856286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953559227) (lf 950356289807319082) (lf 12953559227) (lf 12953559227)) (lf 1153045214564909216) (lf 3178773)) (node (node (lf 10846928735012479320070) (lf 1135019264605519918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 1062937482117349384) (lf 614467) (lf 614467)) (lf 136905372803303) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1116999922857476160) (lf 13355786375) (lf 13355786375)) (node (lf 16174686381) (lf 116561655005256) (lf 16174686381) (lf 16174686381)) (node (lf 794701) (lf 1153025970023153712) (lf 794701) (lf 794701)) (lf 141303419347177)) (node (node (lf 1243006692703223812) (lf 7822284261949826400280) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405189058732695606) (lf 1004403881503293454) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 16711884953) (lf 9445854496202495295672)) (node (node (lf 1548443) (lf 837769597792239670) (lf 1548443) (lf 1548443)) (node (lf 2072765) (lf 1098994318964588586) (lf 2072765) (lf 2072765)) (lf 1892515) (lf 3195173)) (node (node (lf 12416508041) (lf 7527109351664846848054) (lf 12416508041) (lf 12416508041)) (node (lf 7822338331541218279556) (lf 1153022669206519822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976939) (lf 3178857))) (node (node (node (lf 13490135177) (lf 1008922877850550356) (lf 13490135177) (lf 13490135177)) (node (lf 133603213598867) (lf 138552156323916) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1153025970828460092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 14295408773) (lf 116558433779736) (lf 14295408773) (lf 14295408773)) (node (lf 2039993) (lf 1044957719029415956) (lf 2039993) (lf 2039993)) (lf 2056395) (lf 9445872513900345131196)) (node (node (lf 8191210140627843104910) (lf 954875282731991116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 1071979318672736304) (lf 105015911309471) (lf 105015911309471)) (lf 6778560549) (lf 3162419)) (node (node (lf 1044936279761125512) (lf 116560447045686) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4899512329) (lf 1071947981517602854) (lf 4899512329) (lf 4899512329)) (lf 68727060930637) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 878307491057238046) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 855785095008075832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368015970476)) (node (node (lf 2080497671) (lf 86871619387416) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675520901284) (lf 138553498501216) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1728663) (lf 9298276040563618513108)) (node (node (lf 10330428896601853558792) (lf 100066161770526) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 950356289538883622) (lf 138001260109995) (lf 138001260109995)) (lf 794719) (lf 9482761497348356702400)) (node (node (lf 1351717) (lf 954865381221548078) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1062977069569114216) (lf 141300197744801) (lf 141300197744801)) (lf 16577798375) (lf 3506497))) (node (node (node (lf 1351813) (lf 12215148598) (lf 1351813) (lf 1351813)) (node (lf 61027123585067) (lf 113262583201856) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071978770998018190) (lf 1153018272636338212) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856913457)) (node (node (lf 401417) (lf 10200924184) (lf 401417) (lf 401417)) (node (lf 105015642742935) (lf 1062972116733624328) (lf 105015642742935) (lf 105015642742935)) (lf 8120901705) (lf 13872496543862660726840)) (node (node (lf 2080595979) (lf 9150539910550412492830) (lf 2080595979) (lf 2080595979)) (node (lf 1548475) (lf 1004403883382341674) (lf 1548475) (lf 1548475)) (lf 876647) (lf 3375385)) (node (node (lf 12282290311) (lf 1080980466318344238) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 1153018270757289992) (lf 1613893) (lf 1613893)) (lf 16712016103) (lf 3424599))) (node (node (node (lf 11208417415) (lf 1117002669690388552) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 925769) (lf 1153049059767681072) (lf 925769) (lf 925769)) (lf 9445818464107210014896)) (node (node (lf 1243039678253408260) (lf 109961363914776) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 1004410478573158414) (lf 12416639129) (lf 12416639129)) (lf 104576584825608356753915930) (lf 16980599019)) (node (node (lf 14832607393) (lf 1008906383632629814) (lf 14832607393) (lf 14832607393)) (node (lf 35738356244527) (lf 1004400585250062384) (lf 35738356244527) (lf 35738356244527)) (lf 1990851) (lf 3326245)) (node (node (lf 11879620745) (lf 9297996782744185028662) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 1153052356020912142) (lf 1630279) (lf 1630279)) (lf 7181262891) (lf 3244397))) (node (node (node (lf 5033287691) (lf 1080987068958376032) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 9150666037728258162766) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406036) (lf 8781713131959281877052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867109)) (node (node (lf 3691192343) (lf 123155503644696) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 122607358967856) (lf 16711622809) (lf 16711622809)) (lf 6510321749) (lf 9445872510601273245884)) (node (node (lf 15100813471) (lf 1080980470345105492) (lf 15100813471) (lf 15100813471)) (node (lf 105565935583390) (lf 1071979318806954034) (lf 105565935583390) (lf 105565935583390)) (lf 15638241445) (lf 3326259)) (node (node (lf 10994736881380318601250) (lf 131953610063926) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128107668906181) (lf 846770199171924010) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091627) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p23908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc5684dd38246344435d42c3900a1fca160c2c109560b0a6e8c0ed021a373e26581329b9b139c27483249b97119434084769b931a6c23f4ca18a4e32826e3c32f071d37162688d9d821a0b7c6ce4dc382ce370669283929b7f09a416f82a09b7b32e43f94cb78a3e12ec2818cb699d7119c6754dbb88ca0f042394d41806a02623c0c80d0f010e663f986ba872f14440a185270212134464c8ccf0a660e5c1cc8d4102c1351e28b8d469b7303ac6c1c1491b5d1eee40687bb091d1e8e1b287a31b0536de1a2832499d3119c6744db588ce356607684cb08fd350e29184cd0a5d1e8e3a4832f1a851e863d187a09a9b1e6439f838f02460cb46a647cf8f9e0cbc6ac4db381d636ba6d8c24b072536be28e835702c136b603381269b571c2c28785329b5312fc2d786be9b4f0dc419d83aa9b4b050c1ba4da388d613f26d0c62f160d367e36e86f89b3b03ac0994d9b80ce04826b7c7990f3e20343e887490f9e35bc0b34d459a8a03ec3e981670ea71e8c3a947838fee1e0a6ccc7cd1b2f1fdc3a14d958bee32526c9c6a90d4e158a6c8c5111b09039e07380249b1f147437083450df1349e69381669ab335641c74d8d8f321e7c40687d10e921f3c0b384db0a55362e1258c169b1303fc1b58d889ac7358c3a44d89897a147c0a08d7702cd1d463a88d590721361e233851308fd3616233847e88f70f2c23d4bf5982a2fec11d8bf49b07041469c4d818f3e34b40b44c1f983e0e346064d798a3a35e26bfc7d10f9d35f6076847e9af70b843684d7986ae1be26bbc323024535d607d8d389ae70f9c2564d71859a0e4a6b7c4850a5535b634486930ac535ae13483209ad31b6c19786ee9acf09a41924d6589ae04ca6a0c1370102014c6a04d63901a1f221bac52706ea04540ba4d6189ae34c26afc1870a22058269ac4b708ca34d26aecc9b071e356e3e78d598fa21e7a695c523030e34aa6abc4d30b961b526aac1071aa7042c01247118a46133c3884d518dc2146628c860f0df5353e13482e10589353606881609a971f2464d4d4981d605826a3c0ed02c132861bb811519411c460c487109a8b12f42954d43901a1e641c74d4181d203840124d3f8a4634aa69ec3e3081934ee40288029a7314841b0814102cd1c4628887110a651ede3fb87b69a6f119425884771976326a69ac47702461ed63da88050e8134ae2678d2a9a6704240994cb78dde14ac65b88029a6304340994d2f84d20b12696c7d10ea134ae28787030a6534a63e787d10ff1349e1c78d258e9220343cc4d2386ca0b3c60f46238a46188a0d2c03303493486263851708f9347e28983cb08f9345616984c3024d338e0428ce29a231fe43a2c7d10e89341615685971a291dae2d18d0484831774120807d04011d861ca837a8473013c11c818f0ec206ec29c853f0346344468e4761831e1d843b187fd0ffe1d543b581a30a7634723cac7e50f29347603e82390401346e39c87e50eb534663558d1789a617443694d15831e090c0dc4d1381120822688c7690ea91ea63e387a8885b1d943aa4429885210b427e4427884e13f2683c6371a0d343e1f380249a1b0ecc23883c683fb089c03e81fc9a1706742a88559038e006c13c423f8bba08fa684c18f0aea068a683c5d70bf107f60c781fc8daf131c25641a1831e06820d3c18f0ada069a2f5c0430bd51b3e36784970dad054e0a981510049341602d81c69a0716742f0864b0c591c86390800c9a0305441924cff83220aac1314cfd8bde13f21eec3b908560f7267dc3b30ae611c41e447ed8e6e1dde3fe87768e8f049c397c72f0e8d1a1634280dd0e521fb267cc77b0fde1db237bc6f709ce1bfa67bc3b907b9018603084ac8fc70e34198472d8e5a1f8a3b2c7fd0ec11c96392876499eb178c2f284fc99e7158c01281c50ac600943578791822e0b22391c7770e461e4419845e78bce0822678c0c504c133be0a48324808b0ee4022858b07b11cee1dc80450b160f6a394c7290e751da63fe876899db1d8c3bcc7ff0ef133ae2638ce98a2e11fa673c7df0eb31fbc3ac4ce58ae200bc0d34ce38bda0822311c50b098a14c230fc61f0a92188a670c193009e08e40dd40b5901a1d22059c0b3003202d266fc04b0b2a06ea66ec66f0af61a7a66dc18906920bbc1d84cd98b5217843194cd7872633563fa87f70f39334e2918467098a12b2668c523099e1c342994caf8a4632ba667c14302e532ae2928caa96d72dac5b484ac999b0c5c13c85590415332e2f7820899930e0458a4cc78652331637286e30ac5103e30a8179029a0092204c40f092a10222f5c3b908f2161c1ee45e98bd617a427e4cc3883613f42f484409983135409a4cbf828a051c0124cbd89aa04da65dc7cb197320143da4cb7900a1f2a65ac197033207da659c377133132c629283e3195f106421d4cad8a4632ae1f1843e99530f8c291843a994f148c286852e994b1b8437e4ca3883210ba318c5ed041518be31885510c5d0c8e3a4880d0e7d081e17684d7026d04e61038209029217bc2f884fc825f04e424c812e86430c8c27d83208c2b043c0a58178835706ac2e481f28c0b181430a85629943053c0ba4c9f89860b4435d408786ca021a64ec63d0c7231ea64dc51f096213fc2954c99828605d2043c10502cd020e041808709f908fe0c9823f060a07fa64bc18f0349) (q (ReplayFast.packedGroup 6 0x5f4487490982fa2422746c17d12213a2e051897a9d131f346cb87c90f0203fc091812701a2019415081f904be06cc15848ab915622a425e897c915712dc25888aa9d0f325c742c7ab0ebd3a0e2e686ce9d03160c1ec414d829a02a40b94e7f8db6137a73ec05301611ebe3d787f89cf7161c1ea4e798b9e103273bc0a117a51d4e3a987fa9ceb35fc2954e7385ea04ba738c3e3087139be035810b1cc539b602083d68b1b0f5c2c64e6b8b0e0f6a17fc4d70b9a0bfc36a4e219c4211da734c51d1bed399e02d81c69bef36bc1ab8df69c4b32fc0b0472b8dc23892006c72b001939962e385629cc7135c17f813499bb0a7466e82a49cc3042409b4e5d81d6397272fc36b0282384272ec2f9025d396e02a81f29cb303dc23b4e5780820f6272ace010dd9394e04080989ca31444727c4cd0a611ed63da84769c9b0a5414781609c9700ec03c4d7380a601e202cc0591ae5379633b8de49c93131c07a8d1e9c8f123435d4e458c1e0d5c28c86ff09ee10bc02083da9c871ab413686749c83020c04c47ef898a1fba71fc41b0c5210e2689c2691bb20c9419086e51a2534467188d111bd938f601b80789c2f154c34f41118222385a71dce311a22327a6fdc6771bf538e62f48437083d37b61688dec9b93131c6e44e3786ae1bf271ac091004938ce1e08e229c6303fc16881268a8b15143ec4e2f80760f5a30ec5810c391fa608b87e89c5b133c386852e9c57133c381852e9c5333dc2c185870df9389e05a87c90a5538961a286fc9c4713fc3408cbb993632ec2394e2199721f2c2954e1f81ea1a7a70ec10f0049386e24c8cce9987134c2e88cc3081538661b581669c2f09ac0674e158b0e0f6269ac41908710e6625b86810a0e11dc69a8cb9091a0e626dbc4cf1b1b144429843f18d4a12dc23286810a0e327c3f887f30f7632e41f884729adf043c0674d378b52071a68ec481008a0a92185c30b09bd341e1f987ba8f6b1ed40904791837e1e42678c7210e6d33963408c9e999b1b846db4cc984d20b02661c4a70da520362be83d4900b06bc0d68cf68fff1aac36947fd87c610123fbc037007611f23fac11700ae12b23f7c50b0a5d1fa608880248fcf147c6c647e58a3e35ba207c527081d04e60cd81388fbb13fc69b4397830a0e5a3eac52519851f460ce8ccc8f8f149c66441a58aee06923e2c5671a0d1f0e0c88d1c8f8306546784267831e33920b4c52102d106de0c881b684cb06541324263832a098a130c19504cd08060ca8260837706440dd41b9832206e20c9c193040107fe0c981fe878b0ecc1e243c787660f1a1e4c3b30791068e0c781a288ef119423b447388ca11ca0b2c52102c905ae290816a8f5f1f443d747898fde1e222a2c7ff0a891e9e3ff87a68eaf1ffc3ab47358fd21cd2247c7f7091d1ec63fb87f48f2f20143d844df901a137a3c7c80d0f1d1cae3cb872a8f7f1e5c3f347bd8f2e1f723d5c7970f55105e3e3841687c31f1c1f047338f8e1cca3c5c7e50f151ce63f287388e431ff439045458faa151226fc7c309bd1ec63e284de891f1efc24747af8f82123a3d6c7bd091d105e3d784168e571ec420b43e18f5a0f82006c72b00191c9e393800c9c2716540dec1910379384608281678a42059a23dc4c70a2611ea707c14302f604240ba4c9f8d4a327a043c521010d37160c38dc49ac30bb46b04d2188ce34826d5c5231b5533ee0188cfa8ed706643b5424183260902689c19b1a2534661758d1899c7066c6714ccf8a4e333a665c19b199518c60cd863087ab0ee41ea43db87720f6a33ac46b0ce9033e23680ce838f06640e345358a4614d2299c5230a6514c629185308a5f148c297448188ce120223ec46708f9107e1de841e87af0ee41eb43d987720f6221dc525087514de29185368417066c10542098336082221ec525087910e62928438887f149421f44418a4a110213cc19d04f1081e08682069933149c64c41738a4e05ca0bac52702e905de29381769c1b13347014dd986ee37626d2c17d1b491856293861482f3149c0bc447f8992145c23380f508fd1a561f284ac88ff1a5423f4e0b897a326c3a3c7470fa516de380851d0d220d5c2db86f90dfe37e2704c0ff0565372628b846701ea372237fc6090d321bfa703c52507c612b2702c065077e101a701c5230a1a14c2700c7b9101114ae28f852a996f1b6c65b4dff8a1a10ba6fec52101f6059a368c6910da137ee0688d849bf31b7c36e85629bef13ec37e4df59b32047a3a1c7430fee1e741c74de18a1e37826f9c5230a1e1c1c299477b8fde1dea6bdc6ab0d2235ea6f8c6911bdf0be43674ded8d4a1afa6bec4cb1af911d623284749bd7149c28784d1030614ca6e1c5211b851d2629083930f321e7440687f70e921fd40b3848d0d7d35162908d449afb1a6c6be4de981f6048a6f3c36712a9379623280d108ed1ee63e887b89bc71b841a086910df1179e37083411acd04a60cd85e6823f04a4242811e9bc31c1c6a14ddf8f021e626eecd970f3911ee233847a9a3f119c68f46cd893212ac36845b78d5216dc3664d7d88ce14546be4d278e021462401c5211a4d0b0e16188029bb70d8407d838f1a4a34e26c0c521049602846c083909ba734ec3cd4dbd8986374a07bcdbd0d75039e07b80e69bb3149c08a814f02f1375e3708d669ab3119c28b8d589bab) (ReplayFast.packedGroup 6 0x8fe293891f0a4a149c4f980a71ba907fe0ff820d03fe1f1c5b2821516e615c40d187550eb61d943c580850336082c31885510ab2156c5bb823f16423cf456882470486006c0df827916be0c0c4d1424386b6128c25281c7054e0b741628b6304d60e1c16a8025006a00f455a811d15e108fe29285270b2e090c0dd8047009e02dc56841ff8f8e06a429281ff16ca088c59c823d0eaa1da411f8b770c5e19345bd423d831e128425184a5092606940d08d0916d600bc5bc842b0bd62bc20ffc7c70a4a149c0ff8b110eaa1d7c3b287690e5a1ef411e8b3f047e09040598ada967f15c42918b3f169a18dc2c887c50b621ba43598b5d0e322d4612c8714967f07ac0ea8b3f1a0a2c7211ec23d047e08745a84b11831e06940d081a3005600bc2b685750ae23c7410e8af9957e2be45d58b9b08f23cb20ffc7c7162207fc29282570c5d3c7610e8ba0847b08745c741ff8a4a149c5aa8ba3172608742b683051752068c2ed87550ed207fc11e80b315c92c463e38b1116aa2e4c10e83051752176c2b881a30eaa1da478e81d516612c462928b109e9b1c940dd4b118ca618ba587c59703752b1e292864b0c5d1f1e0d48f4d161e149429380b30f8e2b1c12a8f51044e2c423e3cb0f0a4a149c0598ac71ea2089c11e8b11162a1f1c10d8f499e920dfa7a8c5250a4e245c05189ba815f02040574f4d8352083458885250a4e02f47a64f478a4a3d1a7a7c2f503193d1e2f68f469e9b02cc5634f4b811218c27a4c4ef09da09a41944f478b5218ca7a2c5250a4e02ca7a1c7bd0ecd3d0602980ae9e7f149431a862e9e7b149429380891e77016c05b4f3989a214ca79bc29f08f20a7279ac02b192d339e67385fa9e6714e429f85fa9e63178430d4f2f8c560fa421c45138a26106430583d1085d3cb6201857d00760f6a795c1871ca13ca6042820a8b8f171c3694c37807615f420183d8986730dc60a864518653c9e12c862c9e4b03b423e4f238b06161c37b4f21854a3c7e06582789e3b08dc0ff4f1b830205d20c5c18b1b553c66038806b0049399e2d48e669e2f142c26285328b3f167c3584f1588ae11844734f13880a07bc2034dfb897614aa054c4a9021e044c054843a99e302ac054c0a900491f6e1da859307c21f6c2d945458a8a16ca247c199032e07d2024c0291bfa05ac26e813f027a012424780dd076a33c268fc7b11b2e37ea30ac4c708f6347c33b80d10c2906560c8819505613c4628b8ee49d8b130c0914ea789863a9a6fdc4c3193e37ec09146158d4a3b12207c6151e1e05e420784f907d610ea787c4a9022610ec786c41d00493c2e2638d1e9e13179420f4f07898e1032782c0cf00493c0e01e804108f93c0636d86ee9dff02040584efd897a14aa77dcc971df316cc3de875e980f050c28d816097f7301c605830717f53ac624c84a9081538467588e109def1c2428c4e2189fe3882778c17d1de13bd604980249de706cc1594d6f829635ba778c51d06a23bbe0a181609ddb1ccc3ed4eeb8c221bea73cc4cd1cf138760898e1c91bb12d425f88dc81ef1a0407b4ee98a1a14d2773c3c1185d03de07b84729dcb052419d81609dc71a947644edd89763b72770c611044535de07d8d771bf93b7e0218cf69dbb12d426188ee9db7141423b45a18b42167c2564ed991e612f4544490d8af6243276bc52707053b5607f81229da70f0423a4ed18d4a232a767c6a513f939663408e589d9b130c3d88d970d7e12340914129842a04a2765c2050ac53b2625a8ec78d02141c72c4ec581fe36f265ec365020a1f9c1c743cf80ee0ba40868cbc81e70f3c0798d209d670b8c20242e785ce1aac7594ec38d021aea748c4d30b961012747c01100f1386604480249bc701bc012490d8af21bda006c971031200322ffc4e50a5d00367488971001a17fc4c488b113023a647468eb112de24260a08dfd06da25522ffc989116226046f18e8d0bfe0d444c58709193603ec3e480b505de096c1d6835b1bfa050470c89568bff05f42ff8e8f121224343848c9b1b1e1f3475fc6770f62327a2ffc6e106a214744c587090df617fc64d87c9016a3afc1ad80fb1d8305ac05089549d7f05241938ebd810a082275dc7810e7d378e4c587050d220bcc7414cbb8a3a378a171c03b19ed00364558cbb05c622c44c489711d1a26044c784ff08ca03ec28f8c9b0f921f2c65c8d3b131a1a04711847701a203540698ebb076602d4415800d12dd3aee4b8833b02920dc416d8269064a0a8475cc29d0dc633962c4869e85c722c44c48cbb1302263c64d87cd131a1ec46728964813f0b8c75c400d82821b6c0b284df0dda0274051809f0bb2108c00646bd88ca141c16886a500ce1a04093873f0e821d143dd8cb90ff211cc1f786bc9d6f33946948c9a997732ec75b4eb984b60eb275bc9891d6b11744ba4eb38e1e355a65dc981115626242698e9112e213fc4c5870f0b960bcc6ab86cf094e19dc20283bf19753ac66b18c9a9d2325c40c48e909d5f16fc6fc4ead8a3a3aae3828de29d531a0471d4ea780ce16bc6884e19816a25bc0a08e189d4b0dbc751c0a102d53a8664d836b02821f2405a8e109d3f17c404682089a5f126424b83711a5d3a761b681689d37053c2f34dd78292375a74cc14906e2179a74bc5810bc2158a74ac2c103920a7a749c745024d3a4623089889d1f))) (q (ReplayFast.packedGroup 6 0x29e1c280a692731b4c38e492584d20e02490c7330eb9197627684e10dfa100e251852309261c6438d865d0da507f62938403124207f449349218806279a40fc53d04c91f1e67c82648bb7176c0c944a18946129416482c7094202da2fdc527014a17ec057c0af13511dd613e83248bf72824052c0a51346149c1b089168b1f13bc2768d668a87084414e453b885a08f2119c23316ca0e1c5b144a18a4e0c5c1bf430b870e2c02184c3090615100e29380a5122e0d944ce43318a46149c15ac0eb0319091e5818aff071a2c02121c4ef09da128c2528527064a0b1c1c041c5838a0b1a0ffc04b161d07f61b58a08815f0db4493400386a6000a053c52706fd0296293836706be248a001c0a7017e000a005c04b0379000e00180a704921f1c0d4800b044602947a28525015e33640fe8acd044a2b220fec227045a2c72057cb55044e2b92052c0af16aa2e4c5608f4515ca08e4598852703b62e8c2b681a30eaa1d5c3b4877303fa0c04183830516fe2e5c15d837d070a0292057c5250a4e2b1c0578b4d03fe02cc57041ff958e149411c8cd9165902be29280af15663d14555823919b22aba057c5250a4e02cc2b681a30eae1dcc29d80a58c92094a005c2150006029c3e3808503fe1d543ad875f0eae1d943bb87950e5a1dcc00580af048e2b045d4824315ca08b41188b31172e0ad43238231172e08b459882490a4a149c05080a5124a2c1c0ed839f0cbe24e215ac527070a0e341c082b51709091e04285250a4e3d1c1238aaf045a02cc55542478c620c042f685250c66163c31786351e8e090c1238ac9165e08c42b88b29062e2c8c19887c104c62bac2a186690bf62ccc21085eb084a2caa198c527054e0e041c28330848f0c04116822b15ba0c5c5698247037a002410042478a4e0a9c155838105de2b5a121c5250a4e3d02057c5250a4e2e4c55c8f47164e08b47a08ada8017002c1298f3f0c8e2ea2005c5250a4e0e14121800b171e2e4c5c385710bda3d1c319838103462c9c2c782a70eaa1d940dc400b8a4e0e1425184a5071a002c1bf8381062e02bc7a382dd058d02be2918527170a02bc5834243870a148c29383890466090c55c40038a4a149c05980028487100c58140af85be0632005c5230a4e2c1455e84031705000e3e380a70486000c10a80bf015e148c29382470c82002c12983850eea0e340ff87550eca08f425041ff831e06940d081a31a1200bc2b6857103fd1dd65c78adb0ae208f43b8c42d034514ee29d80bd15b514ee1c285230a4e0e3405e84a1958a2b5c201c12b0319091e2938ab9157e18ec129838507120e3455e8ab7047f0b741c0400b8f8e029c1218003042a02fc057864104a6029c05e800a846b056414e423387120e2c5c0400b95b60e2400540af810a066c277852709c208bc11a823300163d145558ae315b62b2456e80350ae201540d1875b0f2a2ba419883011e520dfc2ad839f004a03940b0400b8a4e0e147a28adb15922b741c68381056a2b5a001c7c7014e09240d4822300161d543ae87650ed21ea400180af006615dc11f8247078a190412385250a46112422e8a7d0c26298a123c5250a46115c222845314a508fe05783ed078a19042508493080a14942918457088a173c53e40af8a7617745a4400380160104215858307b20fb405f87590005002e0d0823f0345000e0578583008210ac1ec84030bba0f743aa875b0ed21ce40c98003001603d41234403817e100a3acc56d0c7e164477c81a2815f14942938229045e08d458e8acd00b602ba29dc5250a4e2d24114824103262b7c03d8007161e3cec595400b808210ac1ee83d908de100c114800a88072acc2018b4c8017064c00580dc847f15d42b685770a7a14ec2b2802700060014015802f047e08a40c9876d0ef61d645c58af5173a0a245be830704c11d6621583d9048e17ac5d28c371585091e556840315ed090e0c787750ee21d643b481a50342068c001802b005e159429d856d0aea15c40ff8215047e08a40c9423f96922bbc5ac842b08f23b7a0ffcaf91741029e053820d03fd08f60278245161d07fe3e380a716221d543b481ff0a4a149c11e8b45047e2e5c12080b315b908fe292862f0caa2e6211ec7c716221d543b485250a4e02dc12c839b073a02cc6d08b5d04822ba205bc5271e920e02053c7c70352149429380a704462ce411e87550eca1da411f8b7704822b4404080b700b6011c590823b161d08fe292852719b22c8411c8dd4814f07fc3e381a9042a2dcc2b881a30eaa1ddc5b38527014e08fc1238b7b167e149c490881f156a0e0211fc527070a0e041bf82a706020c5c5af87c115e2056457f40a784862dcc2b881a30eaa1ddc3b28b670a4a149c5b5838507020dfc1538301062e2d7c13182010a8200240de8b211e7a2b440538875047d2dae5b9857103461d6c3ca8b670a4e2dac123c301048d2dae1988b64956b0a9c11f424396ce149c55a82a704860e0259fc39f15fd2ad65b9857103461d543bb8b670a4e267441e823f048f0dfc121caff073e2dea11fc2dd010a066c25184a506020c5c5af82c7053a08040df803d018600920ffc4ef09da0d6c0ff8327064a09a4106823f133a090c1b289a905de2d8c1568b211e7a3d4456842438a4e245a11fc527047e0dbc1b1892705de2d8c1568b211e7a3d1c568824716ed) (q (ReplayFast.packedGroup 6 0x145c2404d8195ea397c4594d6795ea22fa68dcd1b03f535861b68a529a9309641d64d338b9e06a414e8d2f857607ca690c7c9016a2e5a135c349035209ac0cd82229a3f070468ec6030ac5346e72d80789a2302844ce4b9791aa2e5c1b688be9a1305140884aad8cee2ab266fc2db06920dc42a182db06920dc46694b9791aa2e5c45f4cd994a605ac05089a2857b0a7415e81f28a8709a42a1832099a709a4190829d010a00fc04c4cad8e12363a60fc0fb1d4530261ab8b8a975700fc0d4809882ef0d240b040c9828632640bb808101912ea60c68d82974f131c68f4ba59b9208cc20446b981d62e92211cd3b1972142425a868108e6108c35c4ba589962ca46a38b2b197d2e8e06880f51b962a42135c2db069209540d48791053a088c13580851de92e765ce8d8497430b6c1b88269075a0b040e4829c973f1f2c69d87c90a4214240a086db09be108e21186ec973b131c68e47d58a2e119c2638d2101e60f8c6c28587197e1a343ea8562973701540e34b99832e0a720abc2f1025e05140a38156972f05045cac0a102d12e4e22b8a989717147407a869b1a392e1e6f48b859b323bf25c1c09306a6389257fc141065e2bfa5c0c32f1bb501662668523195a39c4278841d00b202b2008c00f002202b25bfc4cd1a792df605083671b8205aa5bdc3931bbe0aba5bbc36501f60b4c5828c9f0fe21fec05a87a116ed2de607d82d30f0a1e043a28d2d0f3234545bbc16b01720e4a092c1a901fe1a943d88783024a327c15780d10cee2dce12f82a296e305041b08dc296d71abc1f48cd296cf13341f18405081a00ec6f14b6586c203ec52983231a292b6e28884c515b52d8e26182d30d7d2d7e745891085870b0c3764b5d8d4a279a591c0eb16452d665b88b9f0c7e2e9a5aac2dd035207c25a6c3bb08d212b2590caaf099638545904b4984de041c06741338922127c0994b45833a06641634b3f87ce018a59cc40d080e2cce2be8cf696532abc28b84cb16512cc60a3814501d60bd40978157806a055a3cbc145033a09e42af8cbe8d731194282879689071ae424186c0965f050473f4403896a100a0abc157013206a4596c2a5053a19bc13c4b2b821601b40984b299642161c78183d8964f052419f8d48964701dc7394b2181da33a258ec0eb05ea04ca123c2471b5d2c5628b8149067e2c4607a8160961714445854b0f8a121a041e08d691c0211ca585c4c501ea3612583c5051da5032608980c90049049607f86a509861ec46cb878315e2049415985ad00ca06cc0d481f4960b130c71d4b03897238ca580c4c31a21022e272808a95ff0d9c6c0450b85de142a57cc56d03452bde76e8ed895eb04147524af38962388a578c4c31bd9105e2618e3087c30d5c6eb43b7876e105a1dac3b507c12b5e1a58ad68663161c1984aef82123c6a46ec4c311b92bae16d8d2e834b0ddc74d418f831e06921eec4c507b9090e0c38242831713440c54ae98a1e38aa572c43f087a0fac78644a3828605ec0b041af84d206bc0d684a28daf119c36b4489816a148436d8d390282122426f408b811638e2571c17b1a652b86152829d0cde1a7a56fc3b915bb145c56dc0f508f90e2660f83870712302256bc70515a71a4437b4ad18e1e0ec2566c0eb1ac12abe28b8aae95930ee41de8dfe958f0d1c1d84ac587722aba561c6e709f9100e34084029583147407a869b1bed2afe2928ab2888318b42204abd8df213ec0b04ab989f61bea55bc25b07610c6e18d84fc956b3ca41114ab38a3a0ef423481490dc213f2557c4cb1e492ab630883550ded24e61dc83bb1d21248626b8d7a8d0b132428b847c8cbb04a4194450b835209540fd44ef909e0f0442844e185a63b12251c2c1037e07040a98cc50649128619e847983520a7a201c5071caa11da1eec50b08f90cc623c83da86171a3c6c7427f8b7e3992121c5111e7108ce020858307b9082632a862e83fb0db448840b7814a000c4b840a58006149c1c280a504fe1a14490823303fa090c1c080b704d212840df808504120a742ad8247807a0394012424386162c0a0fec68504fe08cc5858247070a0784121865d03fa100a121c27f0d0a08cc12381c9014a0e1414382428467128c198855b0d0a029400184ef09da08cc249c209065108ce13f8685092608cc05283850a4e2492251c68504fe124c1198385010a02da198c0a50d0a248413f838506621384251492189de13b4252c19d03360ca2094c0850251124e052827f070a0cc43428493094a148c293818d026a077c14e8269033a138400184ef09da0e0419380850412156c2514685867e02920c8c19119bd17ee334868489c313bc252826f019d09fe052833f05ea0b741c284ef09da148c29384e107020c9413f818d02c102961c2852706fe0292251c3850a46129429384930662063478c813483fb128c29184930cb61bd449c40a5814a0e140fe85fb170d07f649081fd06170c2c58241fd92420e140fe8b0492430e1429185271e9e24820fec2dd03f9248605283850946148c2528527092608cc0c68331023604d449081fd03a60b22490c0a50466128c25281d303da0b245ca81df15e62c54152829d005e19bc13c856d0186325c68d80d6846708cc55640a79242325a052c0a5014e056c5824aad970e2d9c1c68b82955719a41304a7d87020c92529c1411bf9) (ReplayFast.packedGroup 6 0x151c15d4b4d8aaa157c3588b4c9587157c2ad83bd15851dae0f8876b03f511062aa83bb0ab60ef42204e318a9e155c0cc81970ba607ca699c45917252c8e0138185164634ca6e0c08104b536ae1528cdb83522622385c10d0591108e29081410db6108a12dc0530159051e17782550761009e01381471b82096c17781891b5613343858e2306a21084718825513023b9c4ba425b84b609544c7425b84b614440c48e4f05de10844b98a61152e0f04607824f13a125ce1eb83d5008a00ec2be81fa84b7336c0c48e591b561c2c266842106a238c412d825512e630bc1e0897e9cb3336c12d8aa499b70bbc66d4e5580ce2ee2718cf2307a9336e7118aa50e26336a711c18906a21c2c1d84dc387d600926e0c38502c611641354dbd83520a926c8cf21053d322604080ac9873145c2408ceb1bda395a611cd1b00de07ea5cec517069203d45ce41479c66051a5f7c5470d612ede33886b087bb13146c88e1507b9051e07a81468ea7023410546d787ce1b5a0a3c2ef028d179664f87531cbd051e28b80270842370454f869b1739009e0138459028d172625a8dca8aa30b444fb4403806615dc74383c68577154430d414785de03d41c281630b920624611834d19be051c15d8bef0bc90aee15d838502c617240c48c23069a337c0a38c3919110aee61180f5028e034407280f1070a058c2e48189069a337c20185f5011e1acc12a81a907562edc111829f0a9215442ae855b0fa20aec01281f103e601bc2e94cdf8e2632b612c83b09847308c4c54c3986e2369c1348e9498470e140b18cac98431c4c29a45e5870a058c2e481891845051e35986e901ea0a5414d828906921e1c1c281630b92062406884210bca375c4c5808f184230e40a38c8992060b444ff4c3986e2369c1068320828f051c7648a90984309545dbc20b0445100e6e184031521179614a8349070a058c2e481890e262ada2f1c66d0dcd15961f3806f0815009e2f185e5004e1594177818906920a9421086e91b7a2f840d482a50bee30e43408c210d6a22a45db81e7186130e62fb8c3898e723dc1e088de8acb17940c485111dca178c63982cb0692058409d82db1b7a2fbc2b24c73804e0d246de82a50352262a5f7c68115212f86110861e804f0bbc01347878a92156434f45658aca14846e181470d761fcc2118a908acb12d426188f0828f1a944ff40278bca14440c486b30bc61ba41a48161028e05142108dbd1bae3b9463986e9070a108435982550132009c01f803515c20a742a5856504f20a9c4c585f718422edc16a87870eae325c5f74bb797c204745db4c7383121acc3748349075614440b08147028a10847728bab97562b8466e829d03e6152c15d82788bcb0bbc2f28e310bc60d241c282a5035200322f2c2ef0d66178c37484211b7a375c1c2816304d617dc7118c730bca337c64445e58d6610843748dd70cee179271dc1f3173607ea718c2ef1c6138e610686fe9c4b161c0208cf69baf375c71245e38bc638ce0c486229b871b6c51045e385de388c1a4838502c609ac2fb85171b7a14242108b9d0cee1a742f18c730bca2e84644c8ff05a227f22f2c5f70a1217946e18c888bcb0d6c7198141143d178e28b84670dd2187c30d80030bca178c27e813b0292370c719ce3310021bb436d8a1e9c6702d46fe88fe9c6310841a48e23070a058c13585f71b7a1ba41d88c3b043a187a711cdbd0dd21acc38a4dff84be0a726f6c5810b0612026ebc54b0ab2186a6dec38502c618d4656c5c903121c4c1a482ef156d2cbe34088f6955b148459745c984d6115c4a3432387ce1032135c45711fe2e4c13585c9195a041435280d105a20c8c5568a9e8647172413580d105a2041450f8e5f06463b12656c8ff020a1a9406882d11d9203d4762873f016a2bd44de45c988ae1722161c2c30d751bfe04280988b9323fc5c9826b0dfe052419d80fb0986034407a85c91b7a27ec4fa8cad0dc2141433b828908ee0c943d9899906b602d47514dbd9d322a7a2e4c26b172603d437f8149067603ec0688509098637b44fe8889110e2a3413483710d020c9416087b50dc61b940e0825b035e0194033856303f6172452c4aad9b7a19dc65646ff9bae034407a8a1f1b862a7c28e870906921bfc07d84c313fa22244438a8d155a0b6c52985050e961d3465c8d9708ee048433b80651af2096c2e78df9038207e26ebc0f51bad37b616582db1d9e39644fa4dc39b86287a135c457128e09ac22b8ded11fe0cec0828e2305de37dc3a68dfe9c5702d457a4e258b021a7a711c36f139137fe57a89c89bef0b4435287b10f06327c157867704be0a826f6c8ff143e0b4426181051312397c3a687b11b2e2bc40938de38b5a0194285426b88ae09ac4a34ddf84461b7c7944dd58a2e13f2135c45704d623fa6e0c34d06a2261a5c5c0a1139109ae22b826b1a652ab616d834908422a7c52c870917162a3428283c1013e0d6c529874b1972262455684729a67114c52c426b88ae2e4c13589fd04b60d2416d8a9f0e12372404f83b11a66003215ec1bf004909ae22b8b9304d619dc3408ceb151909ae6e089fd05b6287c444826b100202d46ea426b8b9e096c36d850906921bb42fa89891a6606a415e826a9baf148450f81410db62a34211874b1bab294c6e1c36d139137062108cdf13f92e9e28b8ba69b43)))) (q (q (ReplayFast.packedGroup 6 0x240a1eec8c9020a2c8c45e405980b20b0c48340598586016459783dd0faa133428886b30f5d104666b86ba87bb0b0c20887d500b2108c28482c308420f7446a833f0b721fd416582cf099a232c13485cf0ffa3a8c4028587053d1fd628484cd11ee12d441d83930f361e7465c87b108e61fd4241483b849622fa26ec32f06c235a46e9838e895717c420f405980b20b0c208c44511d901663f786b300b21c5a1eec14106c235a440080b50822122202cc423058613743ea84cd15be108c16181631032235402c88cb020a0b3c59188be80b303d4288814916161a342668e7f08ce148c02c84ab0d5e0f74209ccc509f91046208841302d11fd61df85ad0ff91f56161845311bd1b5e12582cf020a2df22e1c269094116e61b388be89bb2bfc45f442391b60b0e22c82c2880f13341f1840687bb106c5b5856285870f741618de108460b4c243c0fb1dcd0ed61da8b7685870f741618511099a1acc31a87ae8587108c16980fb05860f7459186d70b8616e21dac2d301f62c8c26185210d4a0d9434b848716f21d3415982af010e05ac027866909ba04f405180b904c23454580877d0e7e16541da87ba8b8734f44e845b98586108c1ee86d705a603ec59184c30b720344270874119723b6c4e145b988460b0c1ee8b770dae0b4c07d8b23084226740a4833f099a09a408885c30546065c01f883d13962554047821103622ea46638cf70b7210122e1c4cd0a461acc7128955011e024c41e883b139600945d48b390faa101435085c30fea11ac34f4d0f94061a044fb4ba98776343a36bc2d301f61334591852315be2c2c07a8e7f0cee1a345bb899d01ea0cfc079814910762554047826902221fa401286d70d5e158c1028cc687bb116421182d301f62c8c16183dd0dc20d142888ba91b770b4c6a6c0fb164625525d4c9cb0e0e3baa1eec42305a603ec2108b2307ba274416980fb16462ea469ec68113852ea628484c317521d0465c89ad1b76270a5d4ceb31a29108e22c84228fab03ec26186bb0ff21d1409380651672010420347af8e2e14ba211cba908460b0c3d78d4d05a2279c16582d11c0a290c28284cd01f6130c5248a4d0d02173c76f80d10f6a019469e87d49c0b03d477a47af9752108c1618e791a9a290c28280fb0a4238145ae84cd149a1a043d74e05948609a470247af88ca130c3d74e05899a141407d84c30842292452686810732034470287410e5e32e43fd84730d820efc2d687fd0fa93816261812700ca173c16e8409100a0a723d7ce050d760f7c3d74e7997522c2c33b8e7909862d7435d87f1016a3c6e4f38f0d95ea26a273cc4cd15be2924585867701f6130c29081631352028478686bb0fe21fe405a874502ca049c26e80650f760f7c73c4f0d90b61a8402c87d5888a28fa02cc0f501e6119c2668e0700b2045c3f4862b01021f5277cc6e1029209a432e4ef593ce3b7e134829d1cb306a44b843dd81ea14442628f0307b9108e19f82c39cb20b0c16984228587396416980fb16e2094407d8e5905a60b0c76f8de11dcf2c8c4e54edf9cb20b4c07d8b6516463ace03389ac9d470f8c2668eb316fd381626186bb0fe61fe465c874508e638140934e59858611645d48d4d9bc229225d4c453145d121e16980fb17510b0e24382c31a3f0b4c654c0fb16462742243c48705852ea635283650d2e2b6e3ce8392955b0d9c4d14a53811e1fa2243c2d31702108e07d8b2313450b0e52682c31412290c211874b155a294a161c6b305862c2c56d869d0d1a0b444b882cb07721314233851110b6279c5d48531090e1c5c3f744878352173c12b84871a3e07ca5d4c69d0842395a161cb0b0cee108416185f50bee25c456d8b0b0d3a131423385111492395c2438530955b0db44d4448786a6144429181a904ae173c11186611e5205542f44413813632a2161cba90a1203ec26182c30dda121c4008809141202d45568745028205942088413024e026c51f8067195228ba5d4c6db141104fe308872a80a3014409e813f0e4f1c9c39c80d6940b1a9416786ba8ef7231c16787a311a10de61bc88fe8d2f0b4c3d88d970f062bc464f84e11a2a0abc1598669018a3a8a1f0c36114090de61f083790dd2399416980fb004e058c72c869706022ea40688ec50e7e365c39780b50f021e743fd8dfd071e04f419a87930ef6353435282af1556327a6a6cb2313310f861bc851d1cca0b4c07d84c3004e058c76f814907c20d6c0c68d4d016a2e2c0b54edf9cca009c34bc9a705a603ec0b1837f1342058c5b882490d2e2722751c26119da0642748c0f51cfd0de673282d301f6009c0b18ea306f2063458a8e911da626644de8ed98d022dda769c2d31d4b03ec5914e919646271a4c3c2a50b022b821bcce651d46396416980fb004e058c35983791d22261c0c68c2d0e3e095c4d082d301f62e0469c89fb024a1d32751ce6505a6009c0b186b3031a3a6e38c8e9585ba30924d0cb231341261e4c38b8112d53a461968ddb06a625aa492c329124a0c9a745c18d162939fe34e8ce89ccb009c5234e5b86ca1cfc6cb80b50f021e740b582b3045a0e4a72cc36706ca2662591c24b16f91a5e0c6824b1819185e34b86170df928161b289da934f269c1b383611341269e502836d134d055e1698b80804f10840138185164614446e280eb06922c9c0ab8d5e8577) (q (ReplayFast.packedGroup 6 0x21c19688c50276145c58840f7897603ec5b087cd05a62e04591899101f61a941b2869681a701fc1c286b301a60b4c74d40d585a62e0407d807f1341034e06980d5054e01fc35980f70976140c5b087cb0fa632e43d08489032a11bc2e480d11a1222cc1b3824b024a0e4c1c8851b05960cb4452808f04ae2eac1c4448989762d843e987a10f9634ec3e4878f016a140c0a08361065e12220cac8cf0a2e03d445981258fa61e843e480b506ce092c1c8832d02c204ec5ca40f791a22bfc45c40d5854e01fc180826901aa307447f84bb0a062d843e58cb90bb22bcc2e480310fd9035603f83850d661c62069c07f070a1acc290871f024a108406a881b01ee0b4c07d84c3170230940ca85070d020e640698c3c832b01fc35983850e3e14341698b81098603ec290853d16c21f243e680b50f02365c7628d1501a21f9c35283650093065402447e793b23c2c22d89d48a7b1acc1c2871f02c60f843fa450d85a62e041c2816313ba0d943fa43b5865e32da07bc0f7065e2df46158353114503de04b88a481ab049421086b3070a01fc38f85210602206c1da84b50a0e1a0461e850d05a603ec1cc8c2501a703540698281052630745f881a10eaa1d743bb87a9040209843528ea90a7a03dc1f883c48a1b01fc3f343b58602143458a809712ba25f422e83b48a1b2c54286481b8d660e1403f871f102e1f9e47f86bd88c2240a2eccb1511ed0496359838500fe1c7c092846f096a1a0461e8dd718761af42ec87e7108e0b4c5c08a1116ee275a3f3c681096a2c242fb802716c22bcc5bb8b9f13b917662ec8681096a2c242fb802716c22bcc5cf881711a51af6359838500fe1c7c092846f0d0230f46eb8c3b096a1484180881b0fce230c16980fb0732309406a80d305260a045f88c1d1c4a06842b88c2f0eaa1d743bb87a904021af41e248c380a2230a40dc6b3070a01fc38f87e7102e23a23f3c6b3070a01fc38f812508de1a0461e8dd71876009c2128af2824b01fc092881b0fce238c42382d309862e044eb8a0f142203d45bb845b0cee33ac505484791862df446647e78d660e1403f871f137e148446e802701ea12ec5b08be30f921f3405a8d970fce0b4c07d8b81024e277442386a506ca012240dc1250d660e1403f871f103617664718817119a23940a08361065e140c2ec48e391ce055c50948dd9436055c478481b824a1acc1c2807f0e3e26fc40b87e791a60cbc615835311590496359838500fe1c7c40d88dd067e2c5476e88e314ce27ac16980fb16c20d944bb87cd0fce04941c948dd91ba26fe22a802691bb2c544df88f0824b0924092481b962a23dc40bc2d31d2917663f28b79116901fe4b9807e89131b6c6b484891a720c440b48391061e1bc433c85d9020201f41138b0f04c901463408507096a119429086a5059e0d940828a0501ee3b243f883b3006202d43c087bb010e05ac0ca80508fdb031410087ed01ad200616f8d308e5f144459346c184060ca2286c09711510f0e134829d0352097203fcb011c1a188c46e850d00fe0b4c07d8b81143a2834283868100ce34543a0872f19721fec23983f50d8101fe46e881b102e23dc46f88d50a0e1a040a083611ad2200440480b509121ee469c816900fe1724239810102060f0c393450d960214343118dbf05a636f407d82d31646270a6dfc097116123164628b7d119d36f61cc8dab81a2107a4dfc0fb05a62c8c4df4b01960223a41698b81142a188c534839901a234f6288841f867e05240b040838106107a67cc0d11d911d4602d80ac82cf1d440b34ce389762d8266dc0d119af141c2e443cb87962aba660c461154932f624d84fc98df141c6b44b8b85a6376a5bec2cf0f452de6126839096d71a9408282af0f0a35fc6968b6a96ef28143f887f9016a35fc5b5c08709b614aa4a9c9b7012e254a5b0c5030a552cbe1b38365133512162428e46961f33e40c94b018a52009a464c2cf05a6232256ac3611b8d016625d82cf1979009e0138059134f061c4b9c51109a214c245ec2f51a4514161e085048f670bd46de47af8a22061c5934505896a141423947838f0612145b8478386c22de2013ce6500b2009c21081630f0622f44d38a59143e1ebc1be89fd059e04143d18b71153e09246be8b0f07820bd44b98c6e8f5f1e0c02c8421021a1ebc16f8ad48f5f1e0c52c88bd143e009c4d38e6500b22a343d7850507821ecc33b80eb05be0d5c6d547b3828212fc23987b3016a2e2c0b44ad581da1fda45ece6516ee01645b588bd059603ac19f826919b60a7245ec78314b2399402c8421117a2ca454648bd897e14141e0847319721fcc35d848d117920ee5b080bd15a91e0e7328059004e2cbc4d3883b1d9e2c0450f89fd0282041472f80eb10061d34196878313120abc0d482f51bfd20ee41d805896f32dc42468410965f39945978b7793fa0b3c08288bc96d719dc59cc0eb067e36fa597c059021a0524444888701d62d2416f8cc1131201cc0368b21811e0092587cd7d15192c0616789fc917b2c8c4e446ff84221bfa3fbc51709962c843fb8134907703ac03b43d58b060f523fecce3064d0ba665f8db280ef043403b82e919811fd61be8c2c8fab14246b447af897e2a7c5878a8c86f3043416f813480b3009c02c83788b731a64345856280b30b0c02c84530846378446f442388b2) (ReplayFast.packedGroup 6 0x2dac300c67704be163e17a82a08a8704f452645198a36119c2138aae8827025c1f7808712c90fbe09e809712e10f464f28a411d42281a135c54319a5059634d86f682a3173c202413d8a5206141c2816307a218d4135813d02a21c24474881d103214641f74151827a14a40c2838502c60f4431a826b11d204f42948185070a058c1e8863504d612ec290851b103a20644838b610f9202d40b28ed1119604146c0814902a223dc11a83ef889623b211ac4670a4a1064797841282a312ec5b087cd0f621f2c65c87c90d0205420b2c13d030a241c0b283710676061440c881d05b608d20b2c4bb1a422d820a8c3ef0d6d04f61e8813d02a21c24225860882a304f41e883510e12183c40d86f6827b03ec2948185070a058c1e8863504d612ec0a8813d13e229dc22e82d11d6e2d8452888c714d104f60a883d10976163c5b087c90f9602d465c813d02ca180404b8f0b12ca117457a89ac82cb059434ec9a315ea2782300c4bb16c21f343d886011d6e231464f46018292146c41f884113ee2bcc1df844b13e6154629284191e5e328c30586010fcd04f628184bb01a203d409e8dcb0aa1163e0a888c30fc905461a48529030a0e140b183d10c6a09ac25d82db119229dc43688710a062d843e487cb016a32e4460814902a209a41b8858f064a0b040e081af09ee1b943f3829f053a1a740688dcb14d1232616d83490d6623245758371119f09a4190819b02920c9437182350a9a008c56f8ccb0d3e1282464c4bb11922d843e480b502ca233604b896e82cb03ec0a0877d02ca026c05189bb196211744d648c98fca358c26e47e599361f9454b423584d206bc11a48c7974e1f321e8c18508c2240c2948185070a058c230826b07a229cc4ff845d05a2297430a8a9119361f2405a8af513950f4623083d109762d843e58cb90f9202d435985290dd21c54281834913961df45108ba317410f462308aa50a5206141c2816308c209ac53980fb1d3228840a0844b15020f445488c9b0f9202d40b2809b1962117452e48c58f9202d46878af51385230e3e480b514062bd44e848c193721df450a44dd89ba289245cc77d1359206e34d881a916703ec66c44dd8efa27421e8c69b0a3603d424083d11b0e126424b82db06920a840ce84dd05920e7c21586f689bb0ee428d84dd038237e226ec3b9038213721f7c503097611946e58af30f7600c42b5859307de16cc1e287a78f4e1f62424c0e51a11211e16d8b9c903706141c28817812e00323bec1410ef9146628e860f0832328c797815b0a323c8c6fc48038a4a3cbc3f347f5937238ac3e446098fea1b7c27b835108ae1174532887110da29447978e711bf225e4304890d1e4e199a3fac3510a3a146437d86110a27115c4bc44138a26104a3f6c4191e5e14941f18e3f0fce182c1e68ca28fcf158c6628da28fcb117453087bf82b23c2a3bec0a11d391dee2c18cf68ecf0524252472f8c0a3092198c5710345010e02183308cf31f941c84605982e0e3461545d99aee37a426d8b848b931efc3b3447d88fa38546c2453d86c22ab2286ce750f3d137672186050df901c60718070891304141b2816a885b06fc59f43e1833a066c19043dd81ea1a6c61c8ac086d70dac0ca42618ff235fc67141958a0635120a8c26906e2373209ec503170d0496029802481ef12d4761407182a22d22024c049070a058c038830101ee280c1be8d2305ea347c48340d995f210b4709407180e2012406c82cf01ee232439789de81ef036416980710092371448340d980e203644b985290092009c1ee804901f62c8c4a940d980e201246e28ca9120d01c60248a9f00920e14359816300e21c645018365070230b203fc7a11b6101c602483850d66058c038871900fe0c041b080d386fe30b203fc3cf14c2289406c844f14ed01c602483850d661c6440b890680a3141c3408d68809301c40698049023601fc07b813d00a2049401380d914cd04f601380d913d9049603f804901a601c458a80f781ee0b3c01389ed012e257a07bc11b01ee0494283868100a213744ed412593ea2df450c40f787c203dc0a0832f15aa200c3ce8d590f6219dc24240f7804e284404b896a80e3034c024807f1112221c16f80eb004e34240978a6f00e201ac71a40d38092034c06a808713c2210441f80eb162a052406c89f7169227c4581896513d2024c04784d516560092043c0d509762d843e987a10f9a1ec43e48781016a1a94167808681b3146c593408786ca04145b58b77010e0acc35f839302d619e409e804f0b2a08b41308ced037503565be848881a7012403f83850d660a9c24480d304d21c6460e811b01aa03ac5f140d58f8203143be872901b2035c0188af281a70a9c244804905be212442580eb1b3a342409784d500e201ac5068025089e024450a404981a601fc06a804901ee231c0288b1511dd03de07d82d3162a009c07b86a5024a03441cc8ec51cb626f2092c027162a107c28d8ed914cd03de58a89f513da0e6428d8daa809303540698049119601442ec404989762d843e68d970f921e0405a80d501a601fc1c286b302c60b4c6f480d100921c64612833f162a107c6878c3d05020e046e64049897603ec6cb82d3024e37a429086a506ca3adc02440d581a601fc07b80d50ef503de07b812509122302092c4bb16c21f2405a805900a2))) (q (q (ReplayFast.packedGroup 6 0x5ae04f81850a521c6426e84f70dca11fc22585430b1604141b288d119361f2405a816b012e026c0b1833f00e203ac17c8819012202545af843b0776370a2c5c1490a36210441f89f31e5e200c19f80eb05f235b430582a50b16328a2a1c54313cd137604f81850a521c640b1847f07021be422589f314f613746a546f98292146c3fe80728db30d146a846b78b9a1b52314c05912090c2e382830a8a4316f436a409f8a42027a2efcd7f16c114860b18529070a063209ec73f1b2e02d43e6813c8927140c27f8a92835f35fc696813d9dfa136c6fe409f813e0d14370851b00b214a40b1818d1dee3aac249409f813e04f402c849302c614a40c6837105b609a419d8149064a1b940d78461111d124e2308aa2835f09a416081c107c206bc6b6829e827b016404f813d0f92124c23f881689bf272c57a89fe827b326c09e84df08fe118447844df88c2240209ec4bd08c22d84463847f1541027e09e81630a52063419d837109be1c3c04f44df86760dc416d8aeb119d04f602c81630a5206340a4851b09be326c09e870f05e611fc2258a7b0832157429e852110fa027440a413d9936052428d844b08ba04f420c853d0b1e21e4724885e8b1f1fb411a8a5489bf058c294818d0676052428d80590f92124c38782f309be106429e855d0a42056440c455d8dca18a4039453d803e008c1dd80ad0875148679788031ada170436744df889627cc26ec0b515ea26ea249c3d114010fbe07d816a87a302d415acaf5139d04f654188eb013b12f45b040778e1e0bcc1d640738a4a106465e8d3480db2c8c4dc405980e6021c04e80590fce03ac03b8d7d097601b4280852b0f9202d409e845d117104f62278a0c80db29a464d87c9016a230202cc06d010e027409e87e50dd235f422b805880e701b409e8087013a1f9c07586e102920d5c0b18073056a115c374805994d2326c4f884bb020a0b3c1b2805916461e4a15ac51d01ea1a6c61c872a80db01b409e809d1472140425d852b07a21f22081c0411c5101b604387e701d61b840a48357013a04f40b1806d00e709a416f8925053a00fe01f86fe80db021c3f380eb1afa01c40a483570dc2129409e80b71566147404e84bb02c62d7451c8a4319361f2c3e68cb90f6224941c08129010a0c9437e82810cee389428286b7145e16b4081807300d9040e26a8eb10269021e09e80870a52058c15a40d585ba07ea043c09d027a14a40b1818d0206021c06a84bb13a20fbc53b845b8a0214ac3e480b50efa28921f7c2df067e09a414e81a9131d0ece2808e270ef9035606a86d71405035659784bb136e266c28082cf00b21e4c295408782060ecc04382df021a035450a855d00ee2c0c3fb8a1c810f0354043845713ad0ece1d9833f05be09a414e845707a706a44bc43b7835225521d9c103010e1acc29481630e3227c41c0899d07660d9c1258c5704ae2592081c4bb02061f2405a83b707a302d440d8a08876f3c6c16f833f1dbd0ece043845513fd0c4e16783650725040e5b0852b0a0228da052c0fb05a62dc204ec4dd07a61f9c1f783d1027a1acc2948163014a04e4393871d05be03ac1ab851b08421484468846509fe326c3e480b50f1e14f408186770df20a8436c825f076605043be844b02d2137c189809d0bbe0edc3b781928767288422d84928207326c3e687b10f9632e43e480b509fe046c25d84770b1e0ecc01888c5028234e40b4848d0206040404e86b701ae15ac39b873d0e421eac44585af078923162308a208e4f137430783d10fce0b7c075835707a6146c3938677012e0a9404a88c5194621ce225897a8e4f12ec1e883ef09ba1f9c0b1813d014a04e41e9860f11a2326c3e58cb911a61f2405a84ff0236146c23b858f07660efc0188ca3119a050469c844b02d2040c0808873013a1c9a469c3611199234604b8980918b162c03b83da827303ac1ab88490a3605243708ab3094a025c0488095124a009409c84911189231e64d8461151d13761e983d107de1f9c25d88c70f9202d4359844709ba035446648c796c2326c54b455d80ee298406a8a0c888f0b7c075844716720cfc1348eb88a33339414e449380ee2832223c14916720cfc13487870122025c24943d387a21f9c1f784471afa146422d8aa501aa288416f8849155e0f4c1dc80ed09960cfc13480911e6e065c46345198796118452e44478fce35f446983ef0fce0f2c6ac8aaf07720f4446883d302aa024422388dd0a4a1464424868d0dce15746e18e3e91bb285c06a8a8691a705243f380ed07962abc1dc83d111a2146c0ad8097088e25ec11a819d032e0b7c14e48d1812e25d2464c45d08c228a2463c025118b01ac1bc47fd8292056c04b87fc90371df44d44819833a2e62036c06d00491e4e35281050f921f3405a87810f62397c0b582b30d7e0cd402785951e9a1e4a3f3c13d0fcb14a40b1818c8c1303ec270460183520a722c7c4ff08e5104e236846b04f10f4609e84bb0a52058c1e88413059e0d9402c8b7716d60cb433b825f031a03ac2c74413812e25921e8c41307a204f42948163031a35f42a1ca4319361f2405a8f0c882704f44f343d182c614a409e818d01d612ec209854307a2280c167836500b22ddc5b5832d0c010f461e88f0b08ba28b22a1c41302c614a409e818d01d612ec19f80970a86258c167836516ee) (ReplayFast.packedGroup 6 0x1ec67140f9813223a426182d3162a328453489f10d021a9464f8ec70ff203446bf8d3d19c629ba04cc33f029e05ec44587af1a8e27c45378a690d4a0b3c13080f680f71f346cb807b01a203d407e8a6880f706b44f887c9016a026407c8a6900f6117452841ad8f9a365c3d887c90f0228e426182d30d4a03fc5028af1082e210422e86770b5a01940688a5119d629a475b8a7706ae06b450a835d055e0f4c5b941ad86ae14745d28ca4813328e4294811b013103e635980f881fb28e426186b30c12210449b89f101f30b74016407b81ea1f343d887c9016a28e4294811b19d619dc64f87e513e21a8403d8099926e06346ba8a151b06012203dc4c708ce0454703844b14c900b651c8a75005a27c475b8a7706ae0262016ca751472326c3e987a10f9a365c3e58cb909fe0b4c25d887110d621b44378849035a034407884e111e63b3423a80f901fa16b41df802d07f215ac52887a50e421aec03d80250f22125c2b241ad8f9a1ec453a8a3905a606b4350811510921f4c3d082d3028621c443686bb02f21e440408025012625e235dc35b13760e4a0d6c0f70d7629dc33b835707a60a9204ccc9b0f9a365c3d8846f05a6050c25d86a5140a03fc22e8af1082e210433b8a510b5a01940688e89054a37dc10b8805035a0d6c04c8eb1010205e216fca1514ee0b2c3778a6f119224dc5c087a311d20b7c4f846ef85960cbc28386db193635743e5835d1a7627c437782e10d0229d2464c2cb13b223a44ed89f105c229d434088c918dd276e25b860b0f3a365c42080d10a2205fc0a1816106a625e24ecc2cb05f20b7c53a89f1096a1a043058cd51409232640587a1119226e24ebc8e913ab0b4c4dfc0fb00d926ee12589b8936f13342ff8e7093533a140c749a1806a01e24c8c709069e3baa4bece1d09590e46125839092f70b3c30549778dba390a4b9c6811c41258e6ee811e8df3174437c495f828605ec6d9489582f6225243dc69106ae1bdc6bc887b1d5e1b3a4aec1871b65254e07a8ce8921b365c56d49018e2e090a448c14103291be6269840c858306740cc82c08ad715ac37c423b8a8206f2003c5970bba08ec00347c38eca1da4670853f0f85041e0bd8cce81c7041c071889091e737d429548f183920eaa477c69105ee3a0a476c32f12d90cae0ce819b0655239e3528cf889df13bc426461d8f0e1872471cc9d18fa190c63f435186a2360a46ec0d11de1234e74383c48f4f05bc05943c7805215a41fc8471078e1e9c2da48d184060092467c37302fa0eba1a8c7050dc21dbc6c7828906a1177e2ef8808919b1c4c77440c981e203220b4c34f02d11d4e30887010ea51436286839091930cbc1af838e918f05fc65048c58d56353a45cc4cf0e0614ce288817f0a65217e28184bd0a1a217a44bc1851126024c0478d54912b0424449c0eb11230be46b24087810e0122445c3771c1d21f626787031af5048e07f82d102451bee1ac825c86871b841a186fa8b6f133c2db487b8d2615e436744819bda12046c2842b098e395a43cc57d07b50c363f68c2706060c345ff47ed86060c1c600453b8a76325a334c66904c9064e15587ec800f06ec003819290bf0b343054841859a3b5241fc4c11b59206e0298efe902f050c0bc48158e0e14d2079cd5916520a3c07986b88ffb031406b47f78c7e191464946df84461bf465286df04151fb63b287770016150413247e78c8218f462f40c982b203222b3c5670b2a0fec32185b28cbb0224105417782fa050c28b80f502ed0d461a881490cb91f9626182d30d750b960c282e51ba11efe26787b58a2214ba3cbc439087a0fac0564793809e08b40dd476f8a3a1b841a286fa8ea70d54569473798e623a2393c17f1ca11bfe0bf8c988df30fe41e2468f85fa2ada30ac8c9144e117c522460b86ba371a28cc30107050a8628c82a0826f04dc0e983aa82d31c246a4409f82820d840b4407380e6027c0c2845d193628bc1e58a4280e71f2405a80730efa027c0c289a880e701cc04f81851411170608d809e8b17007401080ac8abb05243cb408b89f2022a259c4b3160d135626a8b2a8aa317c43a943f181fe0fc223dc51d1c89111e1688614821f043c787416b896e1ed20b2c68f08f5027e0b18529031a0e1440b847f00b2027c0b587c919362a5204fc059088e058c294818d013e0d44307870902c9111e3df845d08c2296a0b5c05900e604e204fc07300b2027c24981390f92326c77e88f2827302d4511877d139d027e02c87bf08ba297a039c16b013e06140b1813900e605ac370809f030a058c1c087fc80e705ac22383450dc2349c0a4851b00e6112c2308a80888f05ac02c8446827302dc09c44478dc2052428d807308962a121e8c0890ea105ae0b58097046b11844c5416b813e01640b58235112a225c55383d108962a1a1e8c1490a3610642ae8551100617042c38dee846b027c02c83d10896162c0a4851b112622445428235088d0f460a4851b00b2112c1e8847f0c16025c2c7460b993623422c7c7c9016a12e64b28af512a90f46449889114022a1411a84b907a21f2225ccc9b16c221ec43c8a790972163a2c5c2ed0d5604345a284d70292146c0b1809712f610642ae853d1006170430586d30b0e328a0b5c09f030a14a438c816b0a8703ac26b810d05da04d4355833f04d20a7426ec1cd058d)) (q (ReplayFast.packedGroup 6 0x974175895b057e13a24adc149137e05bc4dd42ed847e05bc1cd818d12b61c6426b82ed01d604340b7897292b705bc008839b13aa0524370834512c113a60d481f682bf08fc1cd85110a3a1c6c0b7839b02be13a427384e5047e1e9c32a87970112256a4edc45d08c2293a4ecc16f1911275e2338dd493ab05bc1cd837e937f0e6c12e816f00220cf44b0495989ca10e211fc16f07360dfc1c0823f12ba0634288852f092e1264134895893770c644ac495d82de0e6c1c0837f04d2257221ac525093610d427e495d82de0e6c1c0823f12ba0434075897292ef00b453a49739b8204d24aec10d02de125c4acc2c70ea302043a8423f873605bc11f43c382de1e9c1cd83c30ca62564008895d09ee13e41bf833f12c338e4492495d82de0f0c32984d50f4d256e492837e92b3106426a43c3873609741a9815902de0e6c0f5837f07860e024abc75700560682486c6ab07010c6e18e831a91f3144471645058d021412467c06717951106011801f015a1102419c1a91c751f9655f8828849f1f9442a824f106510ae019842a8247130c09146a181121a82287c1890a1d01ee2b9807a86770cec467453d9b923022030c57700c10d0e2b9834289570ef429e43c9822e0f22024c6e9009111062208828811713c4045408d811a12aa1e1c3710785239607f8df691a70b0467948cd82aa2cc2135c33f04d523260078c228bb312f42ec48b988d22b0a1a0c3411df114f629e8828885b12f46f443c980de10b2030c0330791017e76b81c700be018233cc1410a060cbc33c45db823a01a2215c57711a5089e020823308563c1c740407d844e01f42ed41758a4e13f424f8174914f3c5447c845911c922862b88f34913330cc44c863b0c7e30c244ccc130c6e3042114c89917ee08a45f94899845e0894601488b86be265a41fc83f110921f60d48cdc8f771a9407f87ba90f72b7c263887788ba218243ac24b06c635c203bc25900ed20fe340887686eb0dd441f486f804e00b2414c82910ea1134447486b859e0e4a414c875089620a40a88888907f04245a6482990ea112443048278a2205fc29a4815812e20c2408c0f51b41203e34088508fdb131456f415187720eec26681508fd7309c3f68c1a8fcb094444747a581ee1a043f98d3b18dd1e0e25d89728e9313cc27684ac8147252c0518a808db313a455c46d786c2288235dc60d1a391a860b7825a8d2f0d1c0a3468f8a2214d22dbc66b17de1a7a287c34d19bd120e07f82d11d8a36646fd40ef81de373a0c5c3490e1e1a3a082c2f1090502664c786a1020a062c0bf80990ad61c1c45c86ba8317263c082818b0b6e25c40c4850f0a6916de0bf856b12aa0d8c12585b7098303fc26045b79bd622c223dc16f17a5062e3508964820b062c0c4891103161a844c78971030e04142db85290d2e22b423d88a7004e2ba4457447b8e0e378465384c508f51a5e3c189708b6f061c2948829104e27fc4518de10e0e256403386970b6e258234bc02716ca256c36c8956820b25c43a4896512e20b3c3528365020a094436b831316e21e7434b88b08e931d244b247a387261e466ee883e8e931d243c1c2cd1a991d26408880f115e1c0c3a482cb10f51d260828b231141130603384c1059a1d1648681268ddf061c44c418b931e1a843778965122213446f9818b12e234fc2b5898d13161a9416782511b52335418946ef931e1a8437787218a1e2052377c56b1a7e1aee4c6896511623a9c4c546a1931e1a8429486bb12e236940c489110ad6009c4bc88cd08be262a35dc6a10d6e24440bf856b0a1e117c40a898a8d6f25544d38ed311611a8643e898c8cf71a2c4bb46098d560bac30444cb81fe1a945788d07082d03b628b80ed1ab2132c0bd81431c9a2b8a09bc13719911826267870d0d6d041e08481068bf7092c4aa45458d0619ec2a2456b9ca225d22b2c4c11b3513860cc819703e50b8e2c382e289ab02043cb448381d60d2440c447382fe2442213cd9910810f7602084271c810f4e3de85b2868700c46864193818a064a174c7650fd50b7e0628aaa84c3148c38e41ad80763a0207ec5b51dda01a2052c3ed00f101ee238803100d703142fd402d92f203f40d68a15012626ec03d8937005a29dc438886d014a23a407582e904c20b2c035812e84c306b450a89bb00f624dc05288e901d603f4438809310da00b453b82e909aa29446d984fb07ba29a425a814106c20d6428e87830e9219dc2d786fd0c2229ca0d6c0fd00f624dc0168a771b72275a07ec07b126e275c02c818714dd03e6308834281e70b4c1c9407b80f629bc0bf802d14ee14740798a5108be205453940f38a3a393a03dc0f311d200b453b838500f6117464d8a511b9229a2079c02d12be29da04cc14312b900b6016809914d100b607c802d14de3cac594402d90e221b4043893701fa00b447484cb01da03cc57140fd82f603e601688e8810f1ba40434099805a23a437484b50d0202645378c9b0f961f3469d87b118de281450a89f11116021c49b4099805a23a43748187009224dc26880eb0f5e0b7c571402d8dd21acc1c282d3098603e453486810a0e275449b8099142a0b7c637802d1012201c53787450f721ec43938473090a120c52883f91a2903e61c280fd01f20b4c0bf89bf126d03e6311838501f9026651c809911d203e40bf80fd94de) (ReplayFast.packedGroup 6 0xbdc59e400b800a2cf417b8b41000a2cf41778b5b09e6138c0278b5300162d5c0cf86e90dfa0264326871c833f2d6c4c787170dd619345a7400b9682119c0028b3d00162d2c17789710ada068c3af87bd0e5a1d6c39c87550eee2aa427a84f308d6126c2488677033e263c34f832f0b0e0a541408b471e262bb459d83290066259c0ff896c833f2d6c37486f501322d3c32285f90bfa14fc2d9844f1311013e0058b4b0ada2d040028b3d05de25c40d1875f0f7a1cb43ad87390eaa1ddc5ad8aa90c7e16443ac85b105ba0bd40cf8677052a0a045768b3b005e013c0ffc0c5131e0cbc3fe80dd0f820fc4582419f9682119c5ab819f131e1bac5a783f50411067e25f8aa909e6118c23384e30dd21bf404c819f115a25fc4ff898301fe326c70587c907e61eea0cfc3ed08ce183c1ea83f5168d013e37486f50f8a2d3a005cb5b000a2cf4365800b163607bc1778ab10056013c5a9822f03fe1d8c3ab81a0809f194438b871d0dd20262005c00503b22cf2002c0051636002c027819f04761d6c3c5821a845b0e7c5ad421b95f62cdc116821b159508b605c81db1561086e5a08b37071a016c2d181c703b60a9c55882d5023a098a0cfc04f166e002c5a0838d000a2c6c0cc82cb033e2d2c2b681a30eae1dcc10d8b4f044619144b8825316b607ec1168125159508b61188afb073e2d0a10dcafb08ce08cc5a58b4702b22bb41fa804f166e15b40d1875d0f52001458d819908d611a43ac834316a62d5c2d48e96841308cc5a3404f809e08240058b4109e2126c10d838715f62d0c0af843a8437001458d822d16a6074c55885a903320b2c235846909361274248821b0bc2158c2bc85810b062d2c5ab86d3168e102c35a83f91455086e0028b1b169e07545a582d70c86001458d81d3156200ac0d0875f0e5a15c410d853f0bf10b5e24d800b1682001458d822d16a6074c5588b5b0caa07545a5802b03421d7c3968b4f08ce12443758b570c86086c79984211c4a2d1c20583f9145108265ad822d04122d4a131c15915d908b60028b1b03aa2d2c0e985910c7a086e558802b034e1d7c3de856d08ce16c42d986b507da0fe45ab8b47008239aa100c3fb0b65013e1d48afa8017056c57d40098cb62d6a002c46704c60014005800902be2bea004c23b00120aac59d800508d60a9c2368279062a2d04180875b0f2a013a005cafb0476001400482ab167611ac153846d04f20c545a083010eb61e54005804f8fc62cda005c00b04760b5c5a380331596001400482ab167611ac153846d04f20c545a0839b09aa08745a7843503da2d2a005cacb01762ac2004c23b0eaa1ddc3b280050596067c1b68b4104020024558800b0b2e2d4c0278b37072a086c2e4404f817e2ac2004c1ed166e08b40dc81b70a820024027826515962cec0ce8124845b08b45658dc102de2bea100c1b3093a127c5a585951c26002c004804f15622b2c092819d168a2cec10081f306021d821b6cafb065a08ec3ad878b0eaa1d941b682d502b22bb41e1811d15620494565804f1c2606dc5a5822d03da2cda1b6c23b05ae2d1c01987550eca0014278849b071a2cdc0af8acb009e14ec7098b531696194c27442d78ebe1ef43ae873308ce010416b8b4b1e5a21e455883ed0056012c2ed817485af119c1198b4f0082165432185b30b620fb435a8e6b16ad08ee11d846704c50016233800504c715dc2b88b4704662d3a002c0050ec61d5c11dcc97005e05d657680c782b22bea002cb43055a119c00287770eaa031c70981bd169614e464b803300562d1c7968ab0818f119c000804b192e069c558857716963cb45a3400596860ab400281b904562cdc1318afa800b08ec5a08b431a0a2d4c156849d0596127c0d982c9155213d427984f108c6138c29c85410b2a166c2cc8b4b08322cec1328cff000a002406380c5192e06dc3ad822b06be0db43c58b3705ae0b5432984c30f5a32e431383a302ea247a313c46713c6335c37d89e4883316545a58b431a0a2d4c156849d0596127c0d982c908d611b40ce8279066e0cf420c81b704562cdc2e4c65304b91066027804b15960494558426384762d041d18b431a0a2d4c156849d0596127c0d982c908d611b40dc81bd0012098c59d8279067a106412e426396860ab424e82cb093e06cc164820106be279a11dcb43055a1274165849f03660b2427a84f308d611b4196832704f22cec181820104c6002411d4435886a0ea61d48b5a886b06cc165832d09ea13cc235846d093a127c21a815f064e0b245a18279070e0ab459d830313a510d62d6857103461d543b285f505960cb4235849d09c612445658435009e08f45768e1316a60a9c1558b3b1e3e0a2465286d316b6195438b4125806a11a42368081024910d6017857109e2126c565853b086a2d4c274c43b0c5d135612e81ed169610d62b6853b16a6106632a8b5a87870b2c40c42ed8b2e08f42e486268327064c39842bf8b2200ac1fd8efa847f25dc51c415f8f4e057c1e1816f073625740c68dc116fd057e0af87a7083208fc1cd816f057e195426a42bf812e09720afc39b02de0e0411f816f0f4e27540a482ed057e13a432a815f09ee13520afc23f029213a432a833f02be05bc3d3839b086a249421c82571d3d13a611f839b0e2e1b844df42bf82de00440c38d73047e0f0c1cd870d121a))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c1b180ff0d4a13041c981cf08221e643ce87810f62365c1598b63108206d42b482df07a61dfa14bc33d0c010a4e35682c4851717344194287843a30ea141c34f195909fe27b84f9064904de19b82f106e204da008c0111ae509f61af839084f7096456342739a522812133c57f0b121b4a132c5ed0b4e18ca03bc34700ed098e1a582db0e0a1a44366826283f307e40fa828b0ee9098e16d87050d561a4436783ad03aa0b220c1c08d063504c62688183021204c2030c9a900c1094e25e88f2849319ac358423b892a125c2d542338dc20ca2118c3bb077a10e4414422d84de340210fc5bb0ac5086e3088ddf1321082601985770a7508062a38e1683ff09541d541fd82920c9a09bcaeb021a04da0f0c29d165a058400d855c81bf1fac18680df060a2ff20efc5310a6a133c38b412f85f63c6409741dd821205ec09841cf84960d8c5bd41c99b2e23940688122837b0dcc19b83ae833f0bf413f86ce8327135c17c86d082eb05d405e80bf175905d65d880bb179d04d61398674826713242564125856e12b207ecaf71dba12c425b88fa81bf0c3460c40d7823a229a063c14106d501ee0fe896e809f0bdc2e34031854a1bd44c34009845e0022005c22f055600262cb81b8800b0014586803100122cdc0cb800a806300c40028b0d009e0a2c59e404f809e2d2c5588005161a00c4165829715da0474248849f026a127414c8b570da61ad40d488ae809f00145868ab1059600c424e849f0922087c14b81cf05062bb409a8b1b058e2cec08e82ab114500c60638b4100122cdc0028b0d09ea13cc2338aed009e00c41c6832f167a09f4149832916ae1bac5a78221046625a42388b46806300c40028e591619013e0188b4100122cdc0028b0d009e2bb403d8005161a09f459d84f305262d5c27186fd131e001407e8b0c80f72bb40028b0d08ce08cc5a380d704fa0a4c59d807b16ad035e0028b0d00622d040048b37093a127c59e838d01ae0a1c59d8125039a2c6c16382ab01be2792092caed01ae00c45a08009166e2cf41c6849f09222ac409a811d11b2037e37a8b5a81af2d040048b37167a0e342338233168e00c4576849f09222d5c06f84710ae6235c092813480632bb40028b0d08ce127c248838505de2cf406b828716ae00c406f8175168e11c42b981330442049409a88a8824b002459b8005161a065c09281e7039a2b2c5a58b1b0d6a07fc174868682672bb40028b0d01ae0a1c5ab838505de2cf401880df02ea2d1c238819709e6119c24f84e309221bf447a8135026606040928941159602844e04175800a2c341438b571682002459b846b08ce11b4402823308422d3c2b786470bfa1f7c3f087890f2a0ccc1808279054e0b5206fcb3d00122cdc0028b0d032e0474558800b824a002a018cb5705de2cf41c28b41000a2c3423386eb169e0884018811b001a2bea018c005161a2d043758b4f08ce08cc5a3847100622d6c37480df0e7a1ca43d5878d19f60b6421086b517c2195c5a540d796822bb41c282ef167a2cec06b82a906061c8c3e040fd88ce01ec5a380971009035e57d822d1685013e59e838d1cb100260048ab1000a2c34027829b15da00a40e481dd03c22c6c59e8b4b0096165406b8b4707f2176c3988765037a0aac1438b3a81af012c0028b0d05362bb401484670e760fb414385db03262cea027c009000a2c34233849b09222d5c02781c903ba078458d8b3d169615a435a80d7081a1cea06bcb4b0b2a2ac40258005161a2d1c1fc85b50fae1d940de82ab050a2cea027c005161a013c0ee8b3c809f00245588aed005200145868467023a07240f08b1b1696012c2ca85690d6a0f1c5a3873b07da03f2004c00503be2c32002c1750012001459e81e9000a2cf400480d7159600bc0278b4b166e06843aa8765033e07fe2ca879281af00240028b3d0936124406b8afb025600d47898d7281af001459e8009005e07a40048005167a068406b819f83ae2c6a06ec03b0ef5035e0278b4b0b2a002401d875f0f7a1d543b28467166e1e4c56580d707b60fb432480c481af153c09240c58ada16542d9404f801200140f78b3c801702f4565400980122ac405f8b3680132ac40158009000a2cf40f581d103422d2c58d875f0f7a159c10e8b4e801300242ba800b000a2cf406b8ab1005607ac5a580c5192e1d7c3de80dd0016013c12e40dd8c6a080206bc00b000a07a459e40c58b2a074458d404f801600140628b3c8013013c005800916ae001459e804f08ce2d6c36386f50c3903161d28afa809f2d3c5ab800b0492001459e84f509e6138c5ad86c7074e25c4147829505022d045768b3b065200bc13387550eb61ddc39c8795009e026419788ed0f821ff42618a051c9a1fec0bf87a10626242a027c4f309ea2cf45ab828f05020ca459d829515da2d045ad83a712e21b1c233804f065e23b44b587c112d23adc3fe404f84922cf45ad83a712e22d5c147829505022cec57680c516821b1c23380d7023622ac06e833506060e4c3ce879f0f6235fc64d89850822281435182648017001459e8b370016013c1478b56809f2cdc027800b06ae263a027c00b009e15d40028b3d03461d543ad87770e720a34576802f033e09ec59d419f967a0a345768b5b074225c419680c505be19a43fe80dd1bb6217c340890f130a05fc57d404f800a) (q (ReplayFast.packedGroup 6 0xdc416d8cc911e2077a116c0ef045900e601c80370549162634982a48b0315542ad862d0461112e2258a3c8ae706740cb829e85071c24141422984522fd22b3c19d0a9e065c2b0869f053d154e35486948a9306a415142d585ee06a434882d506a619c468b429386ee053c0778d1284db09b4149453381de103e2a481b10c1a2ad2153c1a9054e04021abc5530ab238ec32b8ab486231f343d882d115e216b4188435381de364216fc0ef1659043e16f810e86930b7c207425d85a2097219fc0ef0f650cd60778d6a865b04c46af42a381de0a8a152c0ef05490a7e077829e853b03bc14e431581de2062188c0ef1d1107160cd81c483c3107c0f041c981de0722187c0ef10f90b160778924854303bc35c41df81de0b12018c0ef0061027e04f82a082830cfc18a410381de040a08ec0ef130d040604f8ae08183047406040ef86ae027e2b381310b120cfc04f835312dd027e04f81df01de0d4c2c040ef86920424080817b01dd040604f832d06a626344c084bb0d0215ca04fc59b03be0cb41a9847f1222260403ec361066a050436d85030962326c70885330f921f2c33e80b50f1e34ec69c809f06220c3c37881010f8e01f22cdc89506930d4c1a48971116212f45b087d30f420cb413e895480f701ec4aa4599889628c22cbc5a90cc916261a989888b032444043898c8aff0d741af89988ae7263c299c5030a6515be3448e428a67177c78042cf86ba0b3c1c740ef8a2e03ba284c02711d50e9e6ee897a851f39ec40686ce82b720341ea8666826304c43df83490262090c1d3856f051e056c0988529005a009c44f853302fe13142668e6d0e6e30ba147c35702620a3c78b817f06a6056c29483a912210a3e1a982d302b604c429483a90a1215cc488813102fe003c6128bb9051e019c61e868114ad15ce4a78a6102fe003c72a45098a52056c1d4835302621334299891082b704c40ad8ee88917141c28441318262077e1a483a682630d24098835702b614440ef41318e1a04c40c38353091602642b9898c82631c34098833f09160d4c488856f1162055c4b741318e1a1c1c1968aa7120e0cfc5128b8b129e05fc0988e51001f003c00f89a08917050c0bf85110262148c1ab833f1172394400784d102122c72007c9a10032003c00e8053097d122626182d300a21e94404848d1d250f7e44f802711d10a361468a4a82630d2409883a684bb1a94704413189121ba41c281310e2e0d4c12e848b0afe061c0bf83de8aff133c70143df91620d4c196825107be059c48843df86a60cfc4b7425d867e0d4c2448131065a122c12e818702fe22c422c8251142a059c49b425d86a639741ef86e90c3e23a42fb838504a209721efc3530ad60e14128806707bd122e09883531315097612e8c1287bf09745d84125857204921a3c3df09160d1c206416781f6059a2bac64d046104c61a981310e2625c2098c1310e1a15be1a9898c87f32ec460783f91821159e1a9898e826315bc2ba81310aea15bc196848906a60cfc311856706b622c4169838f0f3634ec4c0805112dd15d62b78353013215ce02489108a131424534456f934e05fc1a988b11b762442244c35301310e9e1a98970851b0e9c493413189a204c41468e6086270c4c69284888acf14440bf86ff093214c22aec51102fe386c2984541887e10f424a84e50a610ef60478cbf02b23c1217fc2ff1aae0e1a10ac44508ae28ea042c21501090b7e1dd83bd05bd006600c8e8e810b02146a042ed8bba0bb229fc45914dd14ee02d89d88a7308dc0af8c748a4f31d40af8c2889d7015c265413388ce04ca274c1550bd2020a26ac787040218ca265c52712f912fe70e8cce89430e4420c449d9c3a05e2041c15d0106106223cc1f30b5238ea1c3c38703f511c67a1819088d331d43508c2888c704ac61444358bae15c467388a088630fb41ec441982ba055427e44118bda08961068ebc837705bc6e040c5844a00062b68595018a1f5c3ec87650eae06ec0008c968817115c4ed43f38f861d540c743f19362009c4e243d38bde19721b4ca1f13fa0da44e443c781fe0b343c8838e878729bc0138a9c875f27b401389f882cf05040b343a9804e25da1d3c02714710aa649982a9127d0e9645a802711750e8e49b8943078224b21d0c02715450e7e4a586d714910e562a88cfc872317bc3734387806a346a1bac77d12a90db65a883ae866f331419b436b84b21c3c1d6435584b22b421a5c94b126e114449643478b5a2d8a1a1c1a904ae07d219ec6a5059e1afa164c26905910cde7658326866b0d8433c41818a4e0602199c23115c9013e349804e865700ac0d3408b89d6022a18dc4c309950c561f080c8830306041ba430d82922332182c4c30f7503be6da828f01dd0c0e5d4840c85fb379c48842fb91aa0d8444f42ed8862091612282ec843f09bc6b741f9865607e42e2821e82cf0d840b342c7822e06fc16342f1923e0d8c48b42e98e0223ba16fc43b10510b6616e85c2858b0b1414f41c5840a080c2b180250d5e071216bc24b13890b2619e82c8856f0adc4f0835f13390ade1b182b68517095c14542d586aa11e2164c1a909420b166f2829c856f0d744d142b3822e1fa40a986c085530f0449442a78a8e171471d41cf84ae073a14cc2cd0e8621020a6c14d015600920e7c60d0b8a199a0dac24b0986) (ReplayFast.packedGroup 6 0xc01480191b4a01644a740038032000c6d28097020b1acc1e14003812e00a400c84bb0a062d843e58d3b020a072436d81f103fe119c42386770d1a1bb42fa85f717260964001834d0352088c2a884a083ff07c40e480190052025c02c810503fe096417786b300b200646d2834d12861e0c06881a9081e04020ffc6db09762d843e58d3b0a0636942ee85f70dda1a044a141f18052025c02c80191b4a24da0e4c02900b2041400c8da5124504160148059012e00646d282ef06e20b044248cc904d60cd404980d101ea080c3c18821057900a600c8da505de00a404b81050b9212ec2eb82591b4e253c09dca7708b62742082c09700321acc6d283c3020a025c00c834d05de1acc6d2836b06b60dc40e48dd10276117449641c98392250c4968b03126d072625d8b61037b1f2405a84571181041604b80190d6636941e180191b4a025c1a686b306d60dc41ad81050276060622b8936827712ec5b087c9016a22cc5cb4105879e0062014c34d0c6a1acc38a814680330bbc00c850f0052025c4ff845913e100a617780190a1e04140148a6108be2a92082c019020a04ec0c0809705de143c388810a83030d340c485110286058406882ef0a1e1a941688ec9005205dc52b845f152104ee00c8105012e0bbc2878029037a050c38884d10486060409d41bd884623a209dc1430e222bbc1cb839d1c61041608280190e222a9c082801905de143c09d8949012e24d40148451125504ee00c8529004e041404b8a76820b006404b82ef0a1e1c44082810b94ea11645514105820a0b4400c80970a5206f409d81890a220d341778161028a042a0dec10505a2006404b8511031214a4772813b81a23b8c07a8a69004e250a082c019012e1c44294810507bd042e16f82170bdd04160758019012e0c3419640298312394200cc01913fa0d34014817d037900a600c89fd003200a448f810508c227fa082c34d05de0e141aa807308ae27c200cc10500520064177870f04b2046c08540198032046654c8459012e29ba082c019005201de47f8889110e225a00cc34d05de00a4082817d06aa025c0e4811b00ee2a9408c813b028e09540d4801908f238ec15d8898839301dc0148105112a241a082c077020a253a03bc07702fa0d340dec2ef00520d540d7c09708ae1184539411982fa0d341b9813a80ef00a40828119032a0e0c03b419588c2252a08cc823104a225c23f89430962140c1778b610f9609540d48cb903be09bc04b8937089e24b42e8850b119201d45904105820a169c0d74105835e0654014816301c60bbc08282590e1e042e0d4828b0b9a14841c34105812e140c0d784bd0052058c071847f00060bbc77e87c90f9602d465c8af513720edc4e589c303be09542fb826f089e26b426985d108f238ec46482bb02322d642a940e3869a0bbc0c28093112604140718355011e042c2208024835f00a404b834d05de06bc1aa81850b6906be0b184410d7a06140498893020a038c0478d52832b140c25e80c70b3504ee17781fe805306f40bb8029153a09dc0148aa7120a280425e82b516c100a60de8177005227f40148947027600a4177827b139104ee014827711fd00a6014891f005207c413b88ca805306f428b846f04ba00a40e4845d1256111c035c457126900a607f82d10d4a0d341778059184a1c5412c83ab06b604f40d785d9082e1fe43c280d100522bc464f82af02c215a409d819500d5097625d8277064507c625d81bd0a2e0d34177805901ea2c54049809702c207840f8813b042e16aa0e4c4bb054106f60e48a9d039209dc18889fd069a05f40de88ff153e0da41688ecf05de2a3477180f701a21fc43c0825d036609540d4830f03e506f61778373066e06f2188c1c913fa0bbc0e4827711fe251c0138097136209ee1b7860115e9072617781c902fa09ea0e4c1c904ee03f450084930a560ad63e480b5056a2532153c45714e909ee1a6827a839307240be834d05de09ee153825904f60eac1b9853303520d5c0808e1f06a50a9e17787150621072613b80fd06da072402c891f05de0a84153894085432d843e687b11b2e0a820e4c36d04ee03f41a682ef03921a5c38a82590756280c1ad8b610f9202d448f8d1107dd0726177836b06b607243a687cd19c614ac64d84db1bfa25021b6c277119609dc07e8323920e140c29587c9016a0c8a1b5c2ef06d90cde5a883aa8647359c44f431184aa2b1a153cc9b04aa0c42150caf11bc6105a13bc1850126041404b82770a2e2b14150427784aa03ac0c2834d05de0ec4153871483e324741b589de82a70e54105405f80de0c8a01cccc502a600941928277066d00662e885bf0d921b143618573054a0a7c1a984130abe017c0f880191c7a00e4275460183921d322fec2a501960a7a188c6a50f9a3afc18845218d52134c290436d86da0eaa2f7c13107060eaa2efcebb04b90c1e62883071895140628084ff14d117765c989308bb7118429f45d7972629c22e4c945004e29b21efc3df120911de25b847687870f0c4a345c7928a29b40138a9a8b8718a444f45a7812e169a216cb850859169e25e85a70a0229da2dac45711d116ae1d5835b032916a625e80fb0e8e3bf21b5c9ef0766266a0c9c9210d22064c35383530d9a079c731433986720daa2d3c8c30a55166e29587c9016a1a7216dc0ef04d2))) (q (q (ReplayFast.packedGroup 6 0x326a04ac07b162a00b46d28911032a026203dc02d012a25c46d2891112de0264090898f00f62242090c099024600b46d289110f9202d44844095812a25bc090898f0bf604e43e987a1005a02641c982d3131a1a4468c8eb482730264091cc9b08ba26046e489748243026425e8503065e17ec28640c78f9e2d8204ac96f06be2552016c0c712ca02640168512809b201471282a4805b146c016898d12e20b3404c80ff08ba25d4269882d097a046c2948091012a01344c78b6110be1f344b78d970292210409380d100ca05842e8818d043e0c0a026c09901fe11744ba84d302ca260470580650ba20bdc34886d3094e1be2016c971059a03fc417882b013214a428f86b30d4a00b44c0846509fe326c75b8e0b0f921f343e9898f00ca1e0418287b11b2e1e8428e80b7009a327c578831b0cee1a0c2d6859312ea0d1c2488409174a051c37b896f0e3a0d741678635055e15143ed8415061100b604c845d12ea111c22b802c818f026409c8141024225944b78123130204ec4c780c702ee244209dc1231302145c168809902ee24442f28d890cee034409d41238132326c75b87c90f9a263c05a8d971cbe048c46e89108243259407f81670282026425e898d122205dc4c084ff19361f2c3e68cb91b2e0bcc0c5818508ea1f7409083bf0cee01940be418581a2301c0c2897882cf04e44b28167031226020b3c09902ce326a0a0ce8d013217040a041678f9202d472f8af512a105062898098827304e4746819f027220c4488814102ce263a0cfc1390132263448882f306761c3c11a419580b2062623f898c8273026425e8139131e163c5b04185813211544c5417d9986019c4ba41678132059c0688783162a26020b3c0991e22260475b8964827303ec0a4811b013214744b2816706a205844c680d105a23b146cb80f50f9a04e20b3c3850132003402c830b1319051e0a486e107b904ee2408e68825f145c0778b10823303bc61540c182761f2a04cc989013225c40c48511018230844c540c1931202644b8818908be15aa050c5d11d45026608c898d014222c404c8895122102664c480a11162255404c8aff0f5e25ba050c989013202844b7832f023226340608b81028e0b3412889650c12262a060c11b131204c448884730ad60fb4033800f176902864c4882d1062144409881490142244423988c70ad605844b280c901fe0b341ad85fb0f45028608c898d02ce058c08c898d131202642838d4d059a259430482fd12aa262c12680a107de1d2c3a78cb90e6a117c4ba8d190cee030423b411982320b4c0be896f1b7605244c4812f0a220264098891108e6231c0b088e712c905f608c82d3131204bc288809902622e04028891108e620240a187b919b6058208cc1190292262404c88b109a2061c19680491c0603a44888e53020d04664c48099025e1a04359811902fa15ac45884d11c0625dc4b785051c021f520bec17f0ddd04664c48119013105a623885b282830dcc0a08ef082cf11fc4c04147865e059a09dccb905b504e664d8980825f260409784730c4504be35b8e3312e104660248187114a2bfc4aa40198c92006208bc5150c2d042e0cd8eca81f31f9c6338649192100a60148c5b0c723172014c6430c7a318200cc6410c8e3232008c21d0ded000e00180190e0a00441a782ef00521474085839b0d22098c56b821901f1042e008817d0032000c382834f05de0eb408586910ea62b5c33d85730882181c0cf410b802205f4014838280e713cc27685a11bf100a60018ead003300440c4810b022e2a7408b894d0032000c74c801105de0e140148073028e14f42804117822e025c1e1411784aa000c28e8019069e3a640d4821b012e004402c84610bb9042e0be801081f3367c1a94019803206240084019802205f400c89470006004400c817d0a3a065438480f8803300640858011031227f200cc019021600440c48a9c8033042c00c801105de06244e4827b11fd042e0088059070a01cc15340f985de05a407c838280330614008c00305de0044001801905de0a0c08c401980060bbc14181ae80230954711400385de000c28780190312369400880970a22393c1a5401180060624177850f0e22025c08585110a52009c539845f1c9e2942001c01100061c3c08b4011825e00646d28011128d04be00c80111b4a0652001c011000600646d2894c822f006412c86ab05de17340d482fe81c7145c049815908f901de0498a52802300646d2811701c601dc177812f05ce1c3c23f811b14b2272454680670142025c537828f07822f740088bcc825f038c08c411781c6000c54e407781c601dc07180030032220444188fb030a2124075808f025d038e09c80e3037a045c25e834d05de04ec2e08355198106f600180e3154d04e600180e300322a9c08b890705ca025c54b84b10275038e0718139022e025c28181bd1df9038e09c811708fe00646d2834d05de0e1407186bd06aa01cc45f88e911ee235425883b2822f00641778371058200644248da505de0dc419c88c5066a110408b809311a104e628180030272051c00c834d05de0dc404b826b02b20daa0a3cefd0f9202d45118d61139d04e60018019028e09640e48905030a03ac40084af16c204e43e44147803236941a687150052051a0e4c0191b4a0bbc6d38029830a170a001c003153e) (ReplayFast.packedGroup 6 0x32bc73689770496304c2128c0e82b710ec2728e2d195e02ac0ad852909a20a5c266829f853e26d422989aa853f0e1448b82c3047d0a5e1d2889a82b710ec0558caf09ca38b4268852907be02ac657843b09ca38b410684c5099a056c14b8ea504960e8c62c429785a60a5c1258e76852f0aa41258c588157157400f80ab052503c607880e500490a4e07280f1002d099e0cf81390b8a1982121c43f087a12542ff421b8102016c012420796da2dbc27e40778b3a01da101c269014d024604880e68327112c099c461089a28ea088c13314d100a610f811106f5006600c8028830f05240c4416781de30a20b1c2670d260a7a070c3350406059a02ec0ef0a3a1a44652405980ba0092006c07b149200340c38d2b00b203840b187af1b8a27fc1be88bd1545003602c800d0e390166121805881a703bc302405983262a640698d8f0ede081c5518db900b2252a069caa312be252c1cf805901a5064e65d80eb1be20be40c94207868a052428e82070945003610d800c814f029c00640118022003208bc1170019000e001800c8217042c00640e381c6003201cc03900190a3e207800c8517152400642878a660032142c2d5001907fe0ff800c85070d0c006413f827e003213ec2c9001909ee19f800c84ef0a5c00641c5838a0032139c2d9001906f60de800c84d70a1c00641cf839e0032131c30f0019067e0cf800c84bb2ad400642598dbe003212bcb55001905de0bb800c8443088400642118422003210bc2170019087610e800c8127024c006421384260032107c20f00190836106800c840b081400641a98352003212ac6030019093e12b800c835706ac006424d8c1a00320d8c1b10019080e101800c848f18640064235833a065c07582f9053908c623585590dba020a0b4c59502d1081e144812904650426077816081d30d8c43540e1870a252c446817b0212041c4af871b1202007c07480e1029a206c1038e0f06f61ebc6dc871a844706bc369421b81d61a4419f421998da1ad463d40a783520b7414e4069814e01a203bc5ed0271000e001807680e7000c039410b8006042a01cc0030071082e0018cf083ff000c1de41f98006132a0f8c003097d0726001849c838f000c0fc41c5800607120dec00305650536001814c835f000c6c9419f80061aea0cac0030b71062e0018e1c8313000c40140c9800603220c2c00316cd05f6001824682ef000c5c1416780061fa2054c003015105960018d6c81cf000c07341518006234a0a3c003197d05060018cc48277000c66341398006158a012c003004904ce49e80271511048e264868508fa0ff409940f38c220032060cee10019023e1a2808e812f088c006408f8dc21d9a011c08f0019007e288813102fe3bba00bc00303363862001c0030fda222443d8002801f01ec38c4003804603040018575000600342a680170ab6025c30d400380060e1400b81230e2e003411886511052008c255854d15923a8c00b85250aaa007c28889a702fe050c00788b9118e071c1a14003802e000c03d8858800701ec0018123101e215a060c8270955000e0118003018203cc56486130019030600180c101e701ec42740c19052156c1dd85550c5a34d2001c54d002e10842ad80030c36008c2af81230d3e20a41dc807b10aa03042fb84071d46093c0f68c628183213422888548007008c001871310b9000e06084210abe048c2a680170d3e0ee42ad8c8b084a3254310800309dd03060a88023824221c422b88150246005c03d8883107e214c2af854d0d3e2194011883d0496030407987190772109464540c18246005c03d855f0a9a1a7c09c80c118d104e6091871881e7048c00b807b0abe153434f87191929008e43281231106005c41f888500f6157c2a6869f0ab621fc30d871f1b29005e255800d012e00340018023027205fc3908017111e2184091845112ed005e2a685550246174c427885512be005a011c00d00061f94091855b004620f4105885d049604ec0a0817b01e6220c22b88688283000c42e87e50282211422b88428283050c28e835902c2092c00181231b162fec38e82851dc103ce09180fd0fca2224280852b0fa61e84425881d06be03ca09dc00d04ae160209ccde10b01005e00b801f00f2048c1dc885710a2213440985af0782233a091c139111223e40914139824624e443b412382461444267844102fe14c209bc3f5178d048e006812310fe115c04b8866824711844444121812e0032086c32f04f90306327823081330d64006407b80060032016c9a312460d9c504400d81de003404c802d028601ec4c788b102f6351c4c080c10fba0344603851281831a0444a898c812b12ec1398ce280f71474016800d013220c441688b102f6041c08484a301c203a40a68872805b0034458802d0132326c22b845d130225e41e58974805b24443e480b5005a0dd44b7402d8f9202d400688b1122202640a4802d1b66263c03d898d010e25c409b84b880f70034458802d0f9202d44888acd097100b604c8911005a26043e58cb90f9202d400688b100b2263425c82f909ae026425884ff01d6043413483790d5613740ef402d8132065458a400d813214a408d802d00f6003404a898105263a2a04ac9710526026464d87c9016a244407d82fd1d81003603d802d013212f408d8385012a260400684ff0182)) (q (ReplayFast.packedGroup 6 0x2220d0c0ef03f9030607780c0822f03bc08b419181de0a3a0c2c0ef0379059e077827e82bf03bc119413b81de1b6206fc0ef01bd04ce077876681b703bc12c40d781de0f82065c0ef0949030e07784a2815303bc12e409981de04ea04bc0ef17d502460778096808703bc613403781de0c9a017c0ef064900ae0778c0a802f03bc194400b81de0c82004c0ef18ed001e0ce82a2800303bc0058c53017a02fc5ec8bc3185200040bf8dc0800303bc0058c5300f60004128846108b20484519400181de002c62980bd17b202fc5e18c29037631d401a80070256075c0f18d73188e31041f681ef0456000463d400781de31b40058c531852320c05e8bd9059202fc5e1807b000e31fc5c68b8f18ea0e2c00b881b01de05740aa85e902b20b240408053006a10dc3158419191202a46b78e0f001219cc6b98097027207340d5401782ba05542f48053026618546998437146a10bc20c80911e5a10041e6871d0e361bcc04c400b81de059c00b8bc3005603bc0058c4718da012c0038c7f0822313410b8c4101762f640af8c75046e0ab40db89570ec500ae0f580ef002e2f0c10b8c4102ce001c63f8411189a002c6238c7b01de0cac3aa87650f86064429c8bd8802f03bc0b3800718fe1044626800b188e085c62081ed03d231ec2ca856d002e31d40af823917b1005e0778c6d188208dc15687710371002e07781d3178602ec5ec8c290ea214ec0e8824f18da03bc09081591c1e05fc06b8be4800f06a40034009883206141e9400781de00ac5e1800703d203bc0158bc3000e0b54077823d00562f0c0038c530c8207bc6208c7b006a08bc0048d7307da0002004c0ef08c5001e0778c6d188200245f2802f000e002c0d080ef00562f0c11e81db188e31043aa87651a0a11a2005c0ef000e31040048be5005e08f40158bc300a6189463d88e30ada16440d3875b0ebe0a9439c87bd0b660fb41fa8c790076161c1ed8e4b002e11bc08d80c301b5001e0778c4100122f940178315047a00ac5e18625006a0204061800718f6238c2b68591034e1d6c3af82a50e721ef42d983ed07ea35cc63c811b0b0e0f6c23780da800f001c3aa81a0801303bc636802b1786010c63d800b0eaa00240f68096801303bc0158bc3006e08f402981db002e311c06180cb18d60aac0f68c5300121d8c0d18779103d002e077804318f600ac5e1876503b6311c0778c6d047a08641448c6b001607b4629400781de1da43b28c4d012e07540038c46843315cc2fe8080808703bc62085ad0ada164431e81a30ebe1ef42d885b30432010c64041a381de068c620404381de0fb41fa804318f1068607781a1188100ae0778c41005602fc62982bf03aa09046238c6d034203bc620823d0eaa1d946828526857f03bc3128c7b11c615b415f424181de02fc0f58c52847b03bc5ec823d017a314a11ec0ef17b20b6c5e1820d189a09043b6872501de074c11e42db80ca03bc5ec80bb178508f611e8c4685b315ec13342d583ae311a168c21b1092399a104c0ef16262e2456c8b9104122c92057c2a3054a19cc05742cf933e26944e088b7132e217c4de42bb849e07ea13cc5a5176d020601a80810575085610a8c91191e18ec62f40778cce198c0e78076842b1fdc63286370c8a319a0b0c02301ce058209bc137178a0fec642413787ee04da0c9c215146504ce0c981331531056e0d4826303f501666b781c900b207e2057c2dd04f100b601680af06be056a034c02b00d10b260cb819b012d05860b08f03028d020e0ae8cf50852020a160c25d0bda178404b42bd81de315215dc05300490ad6011802485672c5c58c84fc855f147455e41518cf60542098c49f093611b409842a9892a126403142a78192007a150c4bd084e02720b5c67702d50a7e0468f09012d0a5e1ae83c681d3338c6ad80e88447258c1c9405d86820172071c12101c502662b9822280230264008428f849e0a3a045c6730115086e0cc821a80ef066c03b4267833a19bc09c425b81de1bda116c15d09d107fe16e827c83c303bc0f041f1812607fa0a6c1f10a2205fc668872714be08b40f8818900f605343938a57003e03443408cd7096a32e43db87f3100e28146378a0d118e27a2116c1f1104e1c1c3938a6083e301ec0a6851102fe3344090845312ed05360908a39003e00f40bf822d0046216c51f818b03e203940a6422d8e4e110c5174189828605fc097409181223c2a098c063004902ae2d1859681170c7c1c84089887210fc0b7827e807f014c00b40398072022405583850262066c090803f09ee13e42f8808b0aa2096c1e8824f02520624138825714f9062633085bb04cd056e14f89ce807f093c01c80890a220484055819b1b8200fc1e887970bda3d2c0a48189039e19440fa4039841a04a40ad84950a2214bc1f483eb01560e14098819b045a194421e841d0aa2024c2e28333007221241c0422d892a144429883eb093612a433084330bda1444291819b0126051c27e8f2903360616049831f03fd056e05583850262066c657843b087e139427b841d0aa218ac0ad852f0a621954326865101260a5c0d4815904060e0471d827f045a09c414081850b1a042a14fc3a9122d0a5e5858e910d1a042a0adc43b09ca38b465780ab0a521334268815b053e0a5a0adc43f02b6193432a852d098a133421d84e51c5a) (ReplayFast.packedGroup 6 0x240c1668067038a0bdc2e88b7f014602ac0598bd4801b212400489a71206017403381c5099a0194008846f001a0b74027820304e617ac20380b3079201842b381d280c309a416e86ab0ba2058c16e8cb50352024c0fb81c101c1013e0068aa50012269c481805d00ce071401b801108de252c5398a2102ae1114551804f1501017601b80110012269c481800d00ba0b344ff8aa51296141c07d806114422bfc4e5404f899e1aac02780a080c3080c0b5827280bb00dc00489a71206004425b894b01f6049c39f80b503d2272a008ca91001a002423f81670fdd002601b80110012252c54c8087154500460068aa48013252c23f8a911532326c3e480b509be004410782e10d5600dc0068137019e00246168c71031a09741c684d702c2315a008c2e11532326c3e58cb9096213fc13e400d806e252c0068903002227fc16684868023004400689031296272c75282d300ba2a8a008c94b0022018429487031546048443740618022038c34880e302422a642058d1905090046030825b048e252c0088a9910de1efc551401180c200344818d8f041e252c294818d0372004406880d30bb101860068903019a12f4294894b01f614740c680611b060424107813b027a087460b80d3017e049a030c0cd0a5200340c681211206252c07d867701a217ac3ee8c2f00c21dbc107813d0bb215940698403042e2fc2030c22117e2115c03040cd929603343488aa2819b1acc013812103a102be0de82f080df17440e2405f8a5207441ef8923034e288a022c03b01d600ec28e80450256042427d8d7d0205011601d8d7d009900ee022803b00be0f6470a8e2f022e1b8407a8e4b003602ba02fc51d07fa10040d680450076372467b85470a96153c34c8e370e5613cc02f8285016e1ac403784ad0046074c07880cd0545017e01d8c37008a10046e48cf705ba1a64152854f0046017c07841ad81ba37240d6420789ea13cc5b483f5040d097612e818c8153093c0d480a884c327ec54d88fd0bbe210212ec0cf0e1509360d8824d0121096660b86491869090e17b829c848309bc14e4045808a3724402423f934e240a0d7c1af001d08f600781ba846f139c27d8108827f14746c7813f01c5073603781c481c3212413480e1039905ae068816a81ab06a406a423385c22d12109c3e3038901e626681c48073350c0e2402d805a00e410988f900f1084e0a681210a521acc109422f8d660742115c301015100b60d4802d049e024203dc07b059d00a603d8028842701ec146420f80f60e7a0e8c07b047d071e03d8260834f01ec16140b780f602da0c6c07b0319067e03d8a30831301ec519418780f61c7a0b3c07b0e2d04de03d871a81c701ec38e40cf80f60dfa055c07b070101e603d8a4a806f01ec524403180f6291a016c07b005a00c432b864b006e090c0b7838106fe09a403c843909ca13dc27c852f002e125c13482dd04060b1c14940798062195c24a87b4805b144401886570c9626dc12185790a5e12542688e3f005a014c0f78e3d0b76079c03c402d8062192c32b852f092a10e420e84f909ee38fc1218659104e02b402d802d0cba069c13881c6805b01ec018864b0cae14bc24a843909ee068441384d11c5a26dc0e2802d00ce02ac17d88da815700c432b864b136e071409087ef07aa0fdc643402d80f6209c0908529005a2f2203cc2a504ce0a7201bc5370a6a12544ac4031819e13e427b80310f7e209c090807916fe1fbc1ea81c50a52038c06580370342059c10786650c5609c40cf403780f614a4090807916fe071401887ef07aa209c3df80e3019e13e427b8381015600dc109820f01a902ae06784f709f214a4090807916fe071401887ef07aa209c3df80e3019614442978137033e083c31580ab047504de03d82c4826b18ac11d403780f6005c01b82750701033e01885110a5e125471f84910d1e1efc413812100f22dfc3f783d5038a14a4797843b0b16033c2c2818701c701ec1bf802d026d033e2918159083207440cf4085804a016c199403180f2053432d803104421d440fa403180f22dfc326865b087e10f42a083eb07d213dc27c848f094e12a424a8221049a0954386819f01c605640e98031026a0a5413380ce80f300d4042864d0312269c03c4189810a1934126812119563a8c0c48dc0810b0934042407980f235cc1f5843e827301ec51c40858242021412a821d134e199431580350fde04847518d7300f2209c00e8139045609c40e6422b80f61efc090852906fe00b462b80bd17b503be28b80ee843306a416e82a483fb10240e240078a9e065c2b0869f000d053e61a83f5185d00be0a7837704d200ba0edc24f0352067c04841c580f6071452c89a70242237c52881fd03b60b0c52f41db83b629740e288f914b107f60e28a5903b607f452e41c588ae07120fec14d125907a61b38c1e83b711640e2c12114a1061603d837a81c3038413482e1063a15bc0c281c481c3038446241d78b9a0bdc0d482ba81d3092c07441d381260ad20e8c6730cda0a8a04cc267013107260a181c8839b052404c419380f6064c22b859880fb0cbc03e41bd86ce27241b08367134605241b3836506b6273c4ce80870bce27420b0c1d503a21b52077c0ef02c106ee077872e837303bc15741b781de0b220d5c0ef0581069e0778cee834703bc14f408981de)))) (q (q (ReplayFast.packedGroup 6 0x534016893b0a2205240168a85024206ac0168529004e02ac0cf41ab824214440a489a7029a00b4294889d0a122382055ced3135d004600880aa803306ac00c406982de013a01cc069007106f618082b682e3090401c400982e200220b0c161007100ae015800881530c040548008827f04fc01c41bb849a002204cc099007106c62a18038835f076c0044135826a0022017c02f007101ee180807a82a70c040a9407780ee00220d5c301035506b610180388113022401c414d829a00220d2c2830011068666680388327068401c40f381e600220c8c21f0071023e04780388217042c01c418f80120c040c8418980120c04143418783fe00e20c2c2770071057e0af80388307060c01c417d85d20022099c1330071035e06b803882eb107c01c40cb819600e20b3c3010bc501c6038803882cb2c5401c414f834a00e20a4ce2d0011051e6ec803882830c046854137828200e2095ccb3007104961808630823b1b9401c41098dc600e2081c31d007103e612a800881e3173400440ef8c560022073c5bb0011038e18086e681bb171400440d38cae002200bc0170071033e0a48038819309c401c40c5862e00e2060c319007102fe1348038817b18d40b340b986020612059c26f007102b61bb80388143007400a80a48137310c5ef8c4f04723122002c2b3000a2cd411c8ae6810b081401c405d835e199402e4045810a30dc02280190c3619940a6847f001d02162c1857d0031020618080ce80d3155c06b831505720922020c04102f9017607c800880b72f5c05c8bc0809f013c0cd80c8809f0564064819d0015012e0ac8c98805b00b40044035842a197c004402b8caa00ca00dc03508a61174224812114c601a422f80090126008c019801b1362092c01581a917ce013c3288479037e07ca015c035024201a422e8453012626c4125802b17ce06c40f281e308620fe2015c035024201a422e84530126117c004844914c626c412580230066013c328804b005629b2027c08504520ccc60a81290102304c21a8bb0805700ac608832f07ea00e46078b150205012e17481d0806b024c090805f006a012c02d801d009d012e01a805f02420024699846110c60624025825103de078c6088be70c7a190c2158c151826303c2c180451e61016e01a805f0066016c0cb819b018206f202dc0350126051c09d805f037a00ca025c1210126017c01a804f004605d402d80b30096084c058404b83fa012c11381cb003206ac69b8ca10159016e090809300be00d40278023006600246998461089a062453182510426016c0fe8c11044e190c609405b828e1b2c0f2818717ce14742158109181e039c599404f8066006c02e81cd02ea016c02586cb016607940e3800908c21134699809b031229ac531825104162bf45f3892f136210ac1b38313181e30344f680d30249012e07881fd03ea0184402403580be00d401980b300de038a01ac1a909c2017c049812103f607340e981470096025c5f68be717d219241c68009032617f41098e3f009e06b404880c10069013e09080a101de3892025c1fb00be0484019804b001234cc230842b031209446078045026d012e04984e103f607340a381d303e6012c0948019109234da025c5fd024202440608255006b04bc072811d01ba0044027816480671a3c0258c17017e02f45dc8bd1006a04840198c3504b204ac00481290442073c3328c0517e2053c06282d117f100ce60b80bf1772079c0f78c3717e206ec617818f0aee00cc3ae87a900d20f140598d3280d3114c22e8188809705ac347845f08c2116409081c11876190c61a821717e215c40f6821717e206245dc81d517f201bc0f5804b14d630941698068838317d4135414f8862053a0dec2f7001d06b60948019035a0044070821304c906b60948035033607340a3812b0276003a0b0c6e1001d04ae12c80df8cce0022051c0b30011017e28880790a61006600c86610011002e06f800b0071013e051804e807304ac02f81ad0a221c3401680390892285a095c12b0011017e0b081b9143e06f408d805e837b0534004812108b207420dcc12108ae074202fc12100bd058646a8161134e287a0b9c8050b1233da055c009015605ca0b4c1d7001102563528095067a19dc33f828b04be05a415841ad943e058622b8160834f106c0d1417d824210c20b9c21301c105c60d4884905ee17340f981bf03a505ae1278008809f013c070416380ca1d120b0c121142904ae0908459142900260048a9908ae0484539403d8022084c078403782e200a40e98007025604cc0c2401f8cee0862004c23f111a00240b18009003e00f416582a706b6034401b807900ce088c125812108a626ca01ec1610012007c072803d02fe050c01b816b093201e40b98067041602045d9844905a629fa0b5c00902c705fc6c64161801205fc6db4157842610ea0a5c4e3040d01de127807681070554041408583320212014c14b005104f618382bc8277008c0be412b8d5608ca08bc3ed09b1040e1f683d681e310340e240e1880a0712069c3ff038903361fe81c48167173c0e240ab8b96071203ac0750389028e2de81c4814310040e24061898e071202ec3e70389013e1f281c48023134c0e2400d813a12f407f82cd0e8d002609080090a52252c53983a1006e0174032800d13fe252c1b28009134e) (q (ReplayFast.packedGroup 6 0x33400380098322009406b8133007205b43a44007824200140308add004e3a444a980a3005a046c0aa818d004606a423f80b702d6145c2338153003203e40078167008a04f404180ef04cd00160908011005a12f4280852b0f9202d4004800503d22742002c0050012253a002c0090356003400480050026001c549401380220034009812105ba045401684bd0a0214ac3e58cb902d606a40c38189089e077c08080a31a5e012a009c007001b00340048a02802300240cf400d8012009c54f8121001a00b407f82cd097a140429587cd1b2e004c093400d824200b400480050236009c54d80fd0a0214ac3e987a110ea2732004c005004e003454e800d000a0024016809d0fa61e8443a89ce801b00240168011001a004e03281688023002401680ff059a009c00b84b71392092c0b4836302c500260908009016e00b408d801501e20bdc0b581a902d213840f98055003a1a2400f801308da03940b880a502e6090c19781bd0172050407180110152020c021401f81e20bdc0b581a902d213840f9805503a500762fe81d2802b00240028a00801300b408d802700120cbc16e8007035a05ac11e818d00d2051a004c007000a002400a816b004e003c15e4015804e0b5a004c121000e0014004824b08ae26d2004c121091600b4013811b000e03f42868009031a003c08c400986b600b404e87d30f420b740038005022a013c136809f017e04344e7400781e20b840b584e10011001600f801d0d66001c016809d0fa61e841698027002a092c0868393000a02ba00ac01f003a001c016809d0f9634ec08d8027002a014403d4015802a007400f80070042021c0028912804300b404e87cd0f621f243c082d3098603fc22e80e9012a0032003c007003e1acc0168027004200bc0da8149000a2452017c6a5005a03fc169832f0c160d7414b879901461e0477981a48043007c00e802d05a61acc013814d13ea246c002832f00a2202c3d0857f071d007e0138a9f08ae0484117401d8d66001c00a816b05ba056a00bc02715190056003802d002a005c00f8067014605ac06a40178242034401682d3004e005c2e48501085a01aa00bc121005a0b4c261804f06b6067c280852b0fa601fc4e8401582420344003802d05a6130c359811b004e005c00e804f06b600845368a8b13f6098442081b30e8232e425980148043048401685010906115c4f7401d824200b401385c90a02120c216891c802f0484068802d05a61acc08d80270732005c0c6811100920a8448c4017805a034416983990986009c027835b000a0cbc063829913e9001e01682d3004e019400e80d1023e001c6cb879d004200bc00b839913ea25ec002402f804200b403282d3003a034408f8d970f3a001c01389fb10ea271a010c02d00ca0b4c00e80d1000e009c54f801f805a0b4c068811f1b2e1e7400b804f06b6371c056401d803e00743598005035205ac01082dd03120402010c02d00ca008416984890986009c4fa888b018d00861d38416803f009c54f8121005a0b4c26185010a561f343d880651b2e34542428677082e0864501401d8242019401682d309861acc013801d0b8e140429585a90f9a25043d88d971c16105c242801f12390076016811b004e063403282d30092007404e800d0f9a1ec46cb8d15091a121407b86770432246200ec121004e041200bc1210d6600b4013800707320442003c121005a140412940058d66009c0178007001e001401981210252023405b841908d601da002c1430196009c0c98017001e032405981d3006605bc090815d004602dc0d4816b035e068c0e180050831005605181a4800f1acc0138161000e00540ac81910126042408e802303a6062c00e81290116089410882a30d3e13542bd8034803b1acc0848143035205ac0d7820101ce070c14581f5018239f40bc4015804e05840194007824200742a78199004200540cb819b000e33dc0588159185e2f445fc8bf107e63012017c6b3004e00bc0b0805b000e0564019405b804e0584084803302b2024c0c8820b00b60304081828b040206ba02dc023039100be0a180cb005a0b4c3598027001e00cc0ac81910126082c01782130692043c0ab841d004a05ac0e6835b00fa018c02d81d901be089c0fe402f8286032c3598027001e00cc0ac81910126082c0178027005a046c08b815900460ccc01283eb087613c40fc85b704f20a2a03ecbbf18ae02ec23d4037804607e423681d2805b0484016803700e3115c09c402d80fa1ba4038802d01da05ec0138895001e046419781c480fb070401bc02711fe01c403e803701d605ec739817b018614740188027025a05ac11e403781d601c40ee810700a6030c28e817b046e383c0768037020d01f644a8071805a01f40e381b1015601c411a80eb030102ae05581b9004e2bfc4e441c78242009c1e141c581d60bd413181a902d609ec0f981fb040206b45cd41b9804e251a0d8c121004e067c0be83c2833f009c54f41819cde074a03ec1b9024200b40e0819f030202ac23f845714d201f40d889f08383115c0d5c12103a205f453b419f8302115c090819f08fe07420cfc12114d21fd464d4181824206020a6c121004e0eba0a4c121004e0fc2018c027006102ae013803108ae048409c402d804e23fc22b812111d1009e0138445024214440a481d0804f) (ReplayFast.packedGroup 5 0x7d409882a900c6037403983eb034613f2004c121001200140b581a9004600040ac80f3012206dc28e802d0236009c0c68143012602dc0be816f001600fc105821b01b61dac0fa82310d360a04051859f022e019c55d8058801700140b581a9004600040ac80f3012200b408d8027031a050c05b851d08da054c0c84009805a046c0138001031a001428e8143012603cc0b581b70352008c0c5815901220d6c0bc8007001206f40c84009836e062c1ad81790352024401f80db037a1dac14081a0800f212401f821b04ad0006013800502fa147400080cf02ea04fc047813b0d321a2c1448e4d0536057c106810b0386039c0f94001800a03cc3748009000e00040b581a9012e15c4198875f0e5a17e42ea822a801305ac00280230a3a03cc00482950522036a004c00501e606dc013851d003605da003c005000e36bc0a1800901020e22004c00501e639a434c8daf0286051427c82370126008c28e802b042e083404085f302a20782003c0e5000a03cc013816b036e006c0e94005800a03d40038165025e050c004819d0336029c28c800a801304bc0a280270046024c0b5801b0049001e0908027005a046c0028023012606a407a847f02d60634003800d03220044012800903ea070c0078013012206bc3468c388013028c06e80e700822044346810b00110046016811b004e06340b58199033606dc06b848f001e05bc0518d0300ce026c5de8bbb05da2eba006c121000e009c0028155004606a407a847f016e05ac28b846702a6024461c86770d1a00240ce848f0022034c125813c801300b408d8027031a008c04981a902d6062c0d780e703ea07ec0e1828103e1001e013802d023600140aa818d0046024c0d480f508fe02dc0b5851708ce001c125800d00c2028c0e689531d222b7433b868d019a00240a9801901f2004401b81af0b4a0172008c839106e0ed441a400d82420194013802d023605540118093035203d423f80b702d602940508055001a003c00880dd01ce30dc0f78137102206144eb81a705b1004607a81ad035205ac00880138252037a008c121004e00b40aa80f508fe06ec048804101f230e456e80990cee04d40088b0508ba2712008c121132a110c4c9400d8242055401181a9016e05ac28b84670021001e0908027005a046c0028155031a008c04981a901ea11fc05b816b0a2e119c00380a50142011c089805500a6205c1ad84c1001a00460c781530082024456e881101f21a340d780e7047604d40b3822c801b06a40b58027001e30fc6228bd301b208e462f8c4b03de03140c24007805a046c013818d000a008c04980f508fe01840e6895315ba))) (q (q (ReplayFast.packedGroup 3 0x6fc0988209039a20ec1c68449163e2b3c1228b74801300b408d802700020634002809301e605ac0db802303160564004881700520484002816b035203cc0db81d3016e00b408d8027000206340a1851d0126008c0c58009102e003400581cd007601940ac809101b602e43e88677030a07bc00884f10296092c22e800e80230484002802d0236009c000818d0a3a050c04980f302d606dc0d480230316002440b80b90122036c34c868b021602dc006800b039a05f434d811700ae07e40c185a50111003e013800502fa00b40958b05138900360d48091036e070c06d80b9010a0652005c12102d6008c07981b70a3a) (ReplayFast.packedGroup 2 0x2e000812108b221b2004c121000211640048ae903a1002600081210bb50016000812108c2117c02f853e80030484002800100e1001e09082e2800b00c4000c121000a1474079802d0236009c05b8001031a050c049816b035206dc0488159004600240a7884905ba001c09280a903a614f402681530baa)) (q (ReplayFast.packedGroup 1 0x1e429780bd134e00140bf85230016113422c88e914ca24dc10980fb00de00f40708075000627c4166806c8007048435582eb0ffe17ac00380030245) (ReplayFast.packedGroup 0 0x20484230853f0002048422c813900020484004851108be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23908 : (runProg 6 (evenMask 217) (s23908,get4 s23908 0) p23908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1065 u22 22),(R (R Z5706 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1878,(R Z7324 u16 16),Z1878,Z1878⟩,Z2763⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4698,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1337 90),(R (R Z5849 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2206,Z7792,Z2206,Z2206⟩,Z2958⟩,⟨⟨(R u43 Z525 43),Z5051,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1466,(R Z6256 u16 16),Z1466,Z1466⟩,(R u45 Z2331 45),Z3301⟩,⟨⟨Z809,(R (R (R Z5498 u22 22) u63 63) u127 127),Z809,Z809⟩,⟨(R (R Z1623 u87 87) u127 127),Z6536,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2553 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1140 70),(R (R Z5749 u63 63) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1943,(R Z7358 u16 16),Z1943,Z1943⟩,Z2785⟩,⟨⟨(R u8 Z308 8),(R (R Z4952 u22 22) u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1356 90),Z5869,(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u107 Z2235 107),Z2999⟩,⟨⟨(R Z587 u16 16),Z5258,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1513,Z6356,Z1513,Z1513⟩,(R u45 (R u43 Z2395 43) 45),Z3317⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5537 u87 87),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1664,Z6676,Z1664,Z1664⟩,(R u113 Z2604 113),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4512 u63 63) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1164,Z5777,Z1164,Z1164⟩,⟨Z2048,Z7457,Z2048,Z2048⟩,(R u40 Z2850 40)⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4991,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1407,Z6020,Z1407,Z1407⟩,(R u43 Z2251 43),(R Z3078 u64 64)⟩,⟨⟨(R u45 Z634 45),Z5301,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1552 90),Z6414,(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u49 Z2496 49),Z3433⟩,⟨⟨(R u84 Z971 84),(R Z5575 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1742,(R Z6847 u64 64),Z1742,Z1742⟩,Z2665,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4620 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1275 u26 26),(R (R Z5816 u63 63) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z7682,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u78 Z486 78),Z5029,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),Z6152,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 Z2313 109),(R u109 Z3141 109)⟩,⟨⟨(R u78 Z720 78),(R Z5451 u22 22),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1575,Z6454,Z1575,Z1575⟩,(R u113 Z2519 113),Z3498⟩,⟨⟨(R u84 Z1028 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1807,(R Z7184 u16 16),Z1807,Z1807⟩,(R u113 Z2708 113),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1091 u87 87),(R (R Z5716 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1886 u104 104),(R Z7333 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2771⟩,⟨⟨(R u65 Z232 65),(R (R Z4708 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1343 90),Z5854,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2218 43),(R Z7814 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u107 Z545 107),(R Z5210 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1472,(R (R Z6289 u16 16) u64 64),Z1472,Z1472⟩,(R u45 Z2337 45),Z3305⟩,⟨⟨(R u78 Z819 78),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1627,Z6574,Z1627,Z1627⟩,(R u113 Z2557 113),Z3583⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4324 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1152,Z5757,Z1152,Z1152⟩,⟨(R u70 Z1979 70),(R Z7366 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2816⟩,⟨⟨Z341,(R Z4960 u22 22),Z341,Z341⟩,⟨Z1361,Z5903,Z1361,Z1361⟩,(R u107 Z2239 107),(R u107 Z3033 107)⟩,⟨⟨(R Z591 u16 16),Z5282,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1517,Z6372,Z1517,Z1517⟩,Z2435,Z3326⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1671,Z6692,Z1671,Z1671⟩,(R u113 Z2614 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4550 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R (R Z5785 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z7565 u64 64),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u40 Z2859 40)⟩,⟨⟨(R u65 Z434 65),Z5000,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6116,Z1411,Z1411⟩,(R u107 Z2271 107),Z3095⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5308,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6424,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2507 113),Z3460⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1756,(R Z6862 u64 64),Z1756,Z1756⟩,(R u84 Z2670 84),Z3758⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4640,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1281 90),(R (R Z5827 u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7687 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z496 78),(R (R Z5035 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1447 84),(R Z6168 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2317 109),Z3158⟩,⟨⟨(R Z748 u16 16),(R Z5458 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,Z6466,Z1583,Z1583⟩,(R u49 Z2524 49),Z3517⟩,⟨⟨(R u84 Z1032 84),(R (R Z5679 u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1827 107),(R Z7297 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4064 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1127 70),Z5727,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1890,(R Z7338 u16 16),Z1890,Z1890⟩,Z2775⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4726 u63 63) u127 127),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1347 90),(R (R Z5859 u63 63) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),(R Z7847 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5221 u22 22) u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z6304,Z1490,Z1490⟩,(R u109 (R u78 Z2359 78) 109),Z3309⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5521 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6590,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2576 49),Z3598⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1156,Z5761,Z1156,Z1156⟩,⟨(R u40 Z2006 40),(R Z7388 u16 16),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4965 u22 22) u63 63) u127 127),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1384,Z5978,Z1384,Z1384⟩,(R u43 Z2243 43),(R Z3047 u127 127)⟩,⟨⟨Z613,Z5288,Z613,Z613⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6392,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R Z2483 u104 104),Z3351⟩,⟨⟨(R u90 Z927 90),(R Z5561 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1677,(R Z6767 u16 16),Z1677,Z1677⟩,(R Z2650 u20 20),Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1221 8),(R (R Z5795 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z2061 40),(R Z7642 u64 64),(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z2871⟩,⟨⟨Z459,Z5007,Z459,Z459⟩,⟨Z1423,Z6124,Z1423,Z1423⟩,(R u107 Z2275 107),Z3101⟩,⟨⟨(R u109 Z663 109),(R (R Z5420 u22 22) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1561 78),Z6436,(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2511 113),Z3465⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,(R (R Z7067 u16 16) u64 64),Z1774,Z1774⟩,(R u84 Z2674 84),Z3763⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4648 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1287 90),Z5833,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R Z7747 u64 64),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5043,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1451 90),Z6188,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u109 Z2322 109),(R Z3182 u64 64)⟩,⟨⟨Z767,(R (R (R Z5472 u22 22) u63 63) u127 127),Z767,Z767⟩,⟨Z1599,Z6478,Z1599,Z1599⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨(R u84 Z1036 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1841,(R (R Z7306 u16 16) u64 64),Z1841,Z1841⟩,(R u113 Z2726 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4118 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5738,Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z7344 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2780⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4922 u22 22),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1351 90),(R (R Z5865 u63 63) u127 127),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u107 Z2230 107),(R u90 Z2990 90)⟩,⟨⟨Z559,Z5252,Z559,Z559⟩,⟨Z1505,(R Z6348 u64 64),Z1505,Z1505⟩,(R u109 Z2363 109),(R Z3313 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5527 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,(R Z6628 u64 64),Z1658,Z1658⟩,(R u49 Z2590 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4414 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R (R Z5767 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z2043 u104 104),(R Z7393 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u40 Z2843 40)⟩,⟨⟨(R u8 Z359 8),(R Z4974 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1393,Z5996,Z1393,Z1393⟩,(R u43 Z2247 43),(R Z3074 u64 64)⟩,⟨⟨Z617,Z5294,Z617,Z617⟩,⟨Z1547,Z6404,Z1547,Z1547⟩,(R u49 Z2490 49),Z3417⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5565 u63 63) u87 87) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6778 u16 16) u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2660,Z3713⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4584,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,(R (R Z5810 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z7672 u64 64),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2879⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z5019,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R (R Z1439 u20 20) u26 26),Z6134,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,Z2294,Z3105⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5445 u22 22),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u78 Z1565 78),Z6444,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2515 113),Z3491⟩,⟨⟨(R u84 Z1024 84),Z5657,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1780,Z7141,Z1780,Z1780⟩,(R u49 Z2687 49),Z3794⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4682,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,Z5840,Z1306,Z1306⟩,⟨Z2201,Z7778,Z2201,Z2201⟩,Z2947⟩,⟨⟨(R u43 Z516 43),Z5047,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1455 90),Z6220,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u109 Z2326 109),Z3207⟩,⟨⟨Z776,(R (R (R Z5487 u22 22) u63 63) u127 127),Z776,Z776⟩,⟨(R Z1619 u87 87),Z6488,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2549 113),Z3555⟩,⟨⟨(R u84 Z1040 84),Z5699,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1853,(R (R Z7319 u16 16) u64 64),Z1853,Z1853⟩,(R Z2756 u22 22),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5707 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1879,(R Z7329 u16 16),Z1879,Z1879⟩,Z2764⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4700,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1338 90),Z5850,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2213 43),(R Z7793 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2960⟩,⟨⟨(R u43 Z530 43),(R (R Z5053 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1467,(R Z6260 u16 16),Z1467,Z1467⟩,(R u45 Z2332 45),Z3302⟩,⟨⟨Z810,(R Z5499 u22 22),Z810,Z810⟩,⟨(R (R Z1624 u87 87) u127 127),Z6540,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2554 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4250 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,(R (R Z5751 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1949,(R Z7360 u16 16),Z1949,Z1949⟩,Z2786⟩,⟨⟨(R u8 Z309 8),(R Z4954 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1358 90),(R (R Z5870 u63 63) u127 127),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u107 Z2236 107),(R u43 Z3002 43)⟩,⟨⟨(R Z588 u16 16),(R (R Z5267 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1514,Z6360,Z1514,Z1514⟩,(R u109 (R u107 Z2409 107) 109),Z3318⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z5541 u63 63) u87 87) u127 127),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1665,Z6680,Z1665,Z1665⟩,(R u113 Z2605 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1166,(R (R Z5778 u63 63) u127 127),Z1166,Z1166⟩,⟨(R u40 Z2050 40),(R Z7487 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u40 Z2852 40)⟩,⟨⟨Z406,Z4994,Z406,Z406⟩,⟨Z1408,Z6024,Z1408,Z1408⟩,(R u43 Z2252 43),Z3083⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5302 u63 63) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1554,Z6418,Z1554,Z1554⟩,(R u49 Z2499 49),Z3434⟩,⟨⟨(R u84 Z972 84),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1746,Z6852,Z1746,Z1746⟩,Z2666,Z3733⟩⟩,⟨⟨⟨Z139,Z4630,Z139,Z139⟩,⟨(R Z1276 u26 26),Z5818,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2102,Z7683,Z2102,Z2102⟩,(R Z2890 u104 104)⟩,⟨⟨(R u90 Z488 90),Z5030,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1444 84),Z6156,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2314 109),(R u109 Z3150 109)⟩,⟨⟨Z724,(R Z5452 u22 22),Z724,Z724⟩,⟨Z1577,Z6456,Z1577,Z1577⟩,(R u113 Z2521 113),Z3500⟩,⟨⟨(R u84 Z1029 84),Z5666,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1815 107),(R (R Z7187 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1094 u87 87),Z5717,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,(R Z7334 u16 16),Z1887,Z1887⟩,Z2772⟩,⟨⟨(R u65 Z233 65),(R (R Z4717 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1344 90),Z5855,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2222 43),(R Z7832 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u107 Z547 107),(R Z5211 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1473,(R (R Z6292 u16 16) u64 64),Z1473,Z1473⟩,(R u109 Z2356 109),Z3306⟩,⟨⟨Z822,(R (R (R Z5505 u22 22) u63 63) u127 127),Z822,Z822⟩,⟨Z1630,Z6576,Z1630,Z1630⟩,(R u113 Z2558 113),Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,Z5758,Z1153,Z1153⟩,⟨(R u70 Z1988 70),(R (R Z7369 u16 16) u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2819⟩,⟨⟨Z344,(R Z4961 u22 22),Z344,Z344⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,(R u107 Z2240 107),(R u107 Z3035 107)⟩,⟨⟨Z608,Z5283,Z608,Z608⟩,⟨Z1518,Z6376,Z1518,Z1518⟩,(R (R Z2458 u16 16) u64 64),Z3327⟩,⟨⟨(R u84 Z922 84),(R Z5556 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1672,Z6696,Z1672,Z1672⟩,Z2626,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4552 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1209 8),(R (R Z5787 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7577 u64 64),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,Z2867⟩,⟨⟨(R u65 Z440 65),(R (R Z5001 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z6118,Z1413,Z1413⟩,(R u107 Z2272 107),Z3096⟩,⟨⟨(R u109 Z657 109),(R (R Z5309 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 Z1558 90),Z6430,(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2508 113),Z3462⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,Z6864,Z1768,Z1768⟩,Z2671,Z3759⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4645 u63 63) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1283 90),Z5829,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7701,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5039,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1448 84),Z6180,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u109 Z2319 109),Z3176⟩,⟨⟨(R Z749 u16 16),(R Z5459 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z6468,Z1584,Z1584⟩,(R u49 Z2525 49),Z3519⟩,⟨⟨(R u84 Z1033 84),Z5681,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u107 Z1828 107),(R Z7298 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z5728,Z1128,Z1128⟩,⟨(R u45 Z1892 45),(R Z7339 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2776⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4728 u63 63) u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1348 90),Z5860,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),(R Z7850 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z556 107),(R Z5223 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1492,Z6314,Z1492,Z1492⟩,(R u109 Z2360 109),Z3310⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5524 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6592,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2578 49),Z3601⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4384 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1157,Z5763,Z1157,Z1157⟩,⟨Z2034,(R Z7389 u16 16),Z2034,Z2034⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4968 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1385,Z5980,Z1385,Z1385⟩,(R u43 Z2244 43),Z3052⟩,⟨⟨Z614,Z5289,Z614,Z614⟩,⟨(R (R Z1541 u22 22) u26 26),Z6396,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,Z2484,Z3357⟩,⟨⟨Z936,(R Z5562 u87 87),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6769 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2651 u20 20),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1223 u20 20) u22 22),Z5797,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z7656,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,Z2873⟩,⟨⟨Z463,Z5008,Z463,Z463⟩,⟨Z1432,Z6128,Z1432,Z1432⟩,(R u107 Z2276 107),Z3102⟩,⟨⟨(R u109 Z664 109),(R (R Z5429 u22 22) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6438,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u113 Z2512 113),Z3467⟩,⟨⟨(R u84 Z1021 84),Z5653,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1775,(R Z7117 u64 64),Z1775,Z1775⟩,Z2675,Z3764⟩⟩,⟨⟨⟨Z182,(R (R Z4669 u63 63) u127 127),Z182,Z182⟩,⟨(R u90 Z1290 90),(R (R Z5834 u63 63) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,(R Z7765 u64 64),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z503 78),Z5044,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1452 90),Z6204,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u109 Z2323 109),Z3185⟩,⟨⟨Z772,(R Z5477 u22 22),Z772,Z772⟩,⟨Z1601,Z6480,Z1601,Z1601⟩,(R u49 Z2530 49),Z3546⟩,⟨⟨(R u84 Z1037 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1847,(R Z7307 u16 16),Z1847,Z1847⟩,Z2731,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4119 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1135 70),Z5739,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1930 109),(R Z7345 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2781⟩,⟨⟨Z300,(R Z4923 u87 87),Z300,Z300⟩,⟨(R u90 Z1353 90),Z5866,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u107 Z2232 107),(R u90 Z2991 90)⟩,⟨⟨Z565,Z5253,Z565,Z565⟩,⟨Z1506,Z6350,Z1506,Z1506⟩,(R u109 (R u78 Z2364 78) 109),(R Z3314 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5530 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,Z6640,Z1659,Z1659⟩,(R u49 Z2591 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z5769,Z1161,Z1161⟩,⟨(R Z2044 u104 104),(R (R Z7394 u16 16) u64 64),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2844⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4976 u87 87),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1397,Z5998,Z1397,Z1397⟩,(R u43 Z2248 43),(R Z3075 u64 64)⟩,⟨⟨Z618,(R (R Z5297 u63 63) u127 127),Z618,Z618⟩,⟨(R u78 Z1548 78),Z6406,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2491 49),Z3418⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5571 u63 63) u87 87) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u84 Z2661 84),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4586 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1245 84),Z5811,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 Z2066 40),Z7678,(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2881⟩,⟨⟨(R Z483 u26 26),(R (R Z5020 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),Z6136,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u45 Z2301 45),(R u45 Z3115 45)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z5446 u22 22),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1572,(R Z6446 u64 64),Z1572,Z1572⟩,(R u113 Z2516 113),Z3493⟩,⟨⟨(R u84 Z1025 84),Z5658,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1781,(R Z7151 u64 64),Z1781,Z1781⟩,(R u49 Z2688 49),Z3799⟩⟩,⟨⟨⟨Z194,Z4684,Z194,Z194⟩,⟨(R u90 Z1334 90),(R (R Z5842 u63 63) u127 127),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2202,Z7787,Z2202,Z2202⟩,Z2949⟩,⟨⟨(R u43 Z519 43),Z5048,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u84 Z1456 84),(R Z6242 u16 16),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2327 109),Z3208⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6492 u64 64),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2550 113),Z3557⟩,⟨⟨(R u84 Z1041 84),Z5700,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u40 Z1856 40),(R Z7320 u16 16),(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R Z2757 u22 22),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z5712,Z1077,Z1077⟩,⟨(R Z1884 u104 104),(R (R Z7331 u16 16) u64 64),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2768⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4704,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1341 90),(R (R Z5851 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2214 43),Z7798,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u43 Z531 43),(R (R Z5055 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1468,(R Z6264 u16 16),Z1468,Z1468⟩,(R u45 Z2334 45),Z3303⟩,⟨⟨(R u78 Z815 78),(R Z5500 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1625,Z6560,Z1625,Z1625⟩,(R u113 Z2555 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4252 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,(R (R Z5752 u63 63) u127 127),Z1149,Z1149⟩,⟨(R u40 Z1955 40),(R (R Z7361 u16 16) u64 64),(R u40 Z1955 40),(R u40 Z1955 40)⟩,Z2787⟩,⟨⟨(R u8 Z310 8),(R Z4955 u22 22),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1359 90),(R (R Z5871 u63 63) u127 127),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u107 Z2237 107),(R u43 Z3009 43)⟩,⟨⟨Z589,Z5270,Z589,Z589⟩,⟨Z1515,Z6366,Z1515,Z1515⟩,(R u109 (R u107 Z2419 107) 109),Z3322⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5545 u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1668,Z6684,Z1668,Z1668⟩,(R u113 Z2612 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z5779,Z1167,Z1167⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z7511 u64 64),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,Z2853⟩,⟨⟨(R u1 Z414 1),Z4996,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z6108 u16 16),Z1409,Z1409⟩,(R u107 Z2269 107),Z3089⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5305,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1555 78),Z6420,(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u49 Z2505 49),Z3437⟩,⟨⟨Z982,(R Z5578 u87 87),Z982,Z982⟩,⟨Z1754,Z6856,Z1754,Z1754⟩,(R u84 Z2667 84),Z3735⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨(R Z1278 u26 26),(R (R Z5822 u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7684 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2891 u104 104)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5031,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,Z6160,Z1445,Z1445⟩,(R u109 Z2315 109),(R u109 Z3151 109)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5453 u22 22) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,Z6460,Z1578,Z1578⟩,Z2522,Z3501⟩,⟨⟨(R u84 Z1030 84),Z5670,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1818 107),Z7261,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1124 70),(R (R Z5724 u63 63) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1888 u104 104),(R Z7335 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2773⟩,⟨⟨(R u65 Z239 65),(R (R Z4718 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1345 90),(R (R Z5856 u63 63) u127 127),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2224 43),Z7843,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u107 Z548 107),(R Z5218 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,Z6298,Z1477,Z1477⟩,(R u109 Z2357 109),Z3307⟩,⟨⟨(R Z828 u72 72),(R (R (R Z5507 u22 22) u63 63) u127 127),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1636,Z6586,Z1636,Z1636⟩,Z2574,Z3586⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,Z5759,Z1154,Z1154⟩,⟨(R u70 Z1989 70),(R (R Z7376 u16 16) u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4962 u22 22),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1365,Z5964,Z1365,Z1365⟩,(R u107 Z2241 107),(R u107 Z3041 107)⟩,⟨⟨Z611,(R (R Z5284 u63 63) u127 127),Z611,Z611⟩,⟨Z1519,Z6384,Z1519,Z1519⟩,Z2480,Z3328⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1673,(R Z6732 u16 16),Z1673,Z1673⟩,Z2628,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4556,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,(R (R Z5788 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u40 (R u8 Z2059 8) 40),Z7601,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,Z2868⟩,⟨⟨(R u65 Z446 65),Z5004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z6120,Z1419,Z1419⟩,(R u107 Z2273 107),Z3099⟩,⟨⟨(R u109 Z659 109),(R (R Z5311 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1559 78),Z6432,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2509 113),Z3463⟩,⟨⟨(R u84 Z1018 84),(R Z5584 u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1769,(R Z6868 u64 64),Z1769,Z1769⟩,(R u84 Z2672 84),Z3760⟩⟩,⟨⟨⟨Z176,(R (R Z4646 u63 63) u127 127),Z176,Z176⟩,⟨(R u90 Z1284 90),Z5830,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7737,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z498 78),(R (R Z5041 u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,Z6182,Z1449,Z1449⟩,(R u109 Z2320 109),(R Z3179 u64 64)⟩,⟨⟨Z756,(R Z5461 u22 22),Z756,Z756⟩,⟨Z1586,Z6474,Z1586,Z1586⟩,(R u49 Z2526 49),Z3521⟩,⟨⟨(R u84 Z1034 84),Z5682,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R Z7302 u16 16),Z1837,Z1837⟩,(R u113 Z2720 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1131 70),(R (R Z5731 u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1904 45),(R Z7340 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2777⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4730 u63 63) u127 127),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1349 90),(R (R Z5861 u63 63) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),(R Z7851 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z557 107),(R Z5230 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1493,Z6320,Z1493,Z1493⟩,(R u109 Z2361 109),(R Z3311 u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5525 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1653,Z6612,Z1653,Z1653⟩,(R u49 Z2579 49),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4402 u87 87),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1158,Z5764,Z1158,Z1158⟩,⟨Z2035,(R (R Z7391 u16 16) u64 64),Z2035,Z2035⟩,Z2840⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4971 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1391,Z5984,Z1391,Z1391⟩,(R u43 Z2245 43),Z3067⟩,⟨⟨Z615,Z5290,Z615,Z615⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z6398 u64 64),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R Z2485 u104 104),Z3395⟩,⟨⟨Z954,(R Z5563 u87 87),Z954,Z954⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6770 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2652 u20 20),Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4576,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1238 84),Z5804,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z2063 40),(R Z7659 u64 64),(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2875⟩,⟨⟨Z474,(R (R Z5011 u63 63) u127 127),Z474,Z474⟩,⟨(R (R Z1434 u20 20) u26 26),Z6130,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,(R u107 Z2277 107),Z3103⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1563 90),Z6440,(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2513 113),Z3488⟩,⟨⟨(R u84 Z1022 84),Z5654,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1778,Z7129,Z1778,Z1778⟩,Z2681,Z3767⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4672 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1293,(R (R Z5836 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2177,Z7772,Z2177,Z2177⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5045,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6208,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u109 Z2324 109),Z3195⟩,⟨⟨Z773,(R (R (R Z5480 u22 22) u63 63) u127 127),Z773,Z773⟩,⟨Z1604,Z6482,Z1604,Z1604⟩,(R u49 Z2531 49),Z3547⟩,⟨⟨(R u84 Z1038 84),Z5693,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u40 Z1849 40),(R Z7308 u16 16),(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2734,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4120 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1137 70),(R (R Z5742 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1931 109),(R (R Z7352 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2782⟩,⟨⟨(R u8 Z302 8),Z4930,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1354 90),(R (R Z5867 u63 63) u127 127),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u107 Z2233 107),(R u90 Z2992 90)⟩,⟨⟨Z579,Z5256,Z579,Z579⟩,⟨Z1507,Z6352,Z1507,Z1507⟩,(R u109 (R u78 Z2365 78) 109),(R Z3315 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1660,Z6648,Z1660,Z1660⟩,(R u113 Z2602 113),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1162,Z5770,Z1162,Z1162⟩,⟨(R Z2046 u104 104),(R (R Z7397 u16 16) u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4977 u87 87),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1401,Z6000,Z1401,Z1401⟩,(R u43 Z2249 43),Z3076⟩,⟨⟨(R u45 Z631 45),Z5298,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1550 90),Z6410,(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u49 Z2492 49),Z3420⟩,⟨⟨(R Z960 u20 20),(R Z5572 u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2662,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4588 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5813 u63 63) u127 127),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z7679,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,Z2884⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5023,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6140,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u45 Z2308 45),(R u109 Z3137 109)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5448 u22 22),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1573,(R Z6448 u64 64),Z1573,Z1573⟩,(R u113 Z2517 113),Z3495⟩,⟨⟨(R u84 Z1026 84),Z5659,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1782,(R Z7157 u64 64),Z1782,Z1782⟩,(R u49 Z2694 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1335 90),Z5843,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,Z7788,Z2203,Z2203⟩,Z2952⟩,⟨⟨(R u43 Z521 43),Z5049,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1457 84),(R Z6246 u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u109 Z2328 109),Z3209⟩,⟨⟨(R u78 Z806 78),(R Z5494 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1621 u127 127),Z6508,(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2551 113),Z3560⟩,⟨⟨(R Z1063 u22 22),(R (R Z5701 u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1867,(R Z7321 u16 16),Z1867,Z1867⟩,(R Z2760 u22 22),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1089 u87 87),Z5715,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1885 u104 104),(R Z7332 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2769⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4706 u63 63) u127 127),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1342 90),(R (R Z5852 u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2217 43),(R Z7802 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u107 Z542 107),(R (R Z5056 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R Z6284 u16 16),Z1471,Z1471⟩,(R u45 Z2335 45),Z3304⟩,⟨⟨(R u78 Z816 78),(R Z5501 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1626,Z6572,Z1626,Z1626⟩,(R u113 Z2556 113),Z3582⟩⟩,⟨⟨⟨Z35,(R Z4322 u22 22),Z35,Z35⟩,⟨Z1151,Z5756,Z1151,Z1151⟩,⟨(R u70 Z1976 70),(R Z7362 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2810⟩,⟨⟨Z320,(R Z4958 u22 22),Z320,Z320⟩,⟨Z1360,(R (R Z5872 u63 63) u127 127),Z1360,Z1360⟩,(R u107 Z2238 107),(R u107 Z3028 107)⟩,⟨⟨(R Z590 u16 16),(R (R Z5276 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1516,Z6368,Z1516,Z1516⟩,(R u109 (R u107 Z2421 107) 109),Z3323⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5546 u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1669,Z6690,Z1669,Z1669⟩,(R u113 Z2613 113),Z3633⟩⟩,⟨⟨⟨Z88,Z4537,Z88,Z88⟩,⟨Z1168,(R (R Z5782 u63 63) u127 127),Z1168,Z1168⟩,⟨(R u40 Z2054 40),Z7535,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u40 Z2856 40)⟩,⟨⟨(R u1 Z420 1),Z4997,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,Z6112,Z1410,Z1410⟩,(R u107 Z2270 107),Z3091⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5306 u63 63) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1556 90),Z6422,(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2506 113),Z3439⟩,⟨⟨(R Z988 u87 87),(R Z5579 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1755,Z6858,Z1755,Z1755⟩,(R u84 Z2669 84),Z3756⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4636,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1279 u26 26),Z5823,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7686 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2892 u104 104)⟩,⟨⟨(R u78 Z492 78),Z5032,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1446,(R Z6166 u64 64),Z1446,Z1446⟩,(R u109 Z2316 109),(R Z3153 u127 127)⟩,⟨⟨(R Z747 u16 16),(R Z5455 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1580,Z6464,Z1580,Z1580⟩,(R u49 Z2523 49),Z3506⟩,⟨⟨(R u84 Z1031 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1819 107),(R Z7295 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,Z5726,Z1125,Z1125⟩,⟨(R Z1889 u104 104),(R Z7336 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2774⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4720 u63 63) u127 127),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1346 90),Z5858,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2225 43),(R Z7845 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2984⟩,⟨⟨(R u107 Z551 107),(R Z5219 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,Z6300,Z1489,Z1489⟩,(R u109 Z2358 109),Z3308⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6588,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2575,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4367 u22 22) u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z5760 u63 63) u127 127),Z1155,Z1155⟩,⟨(R Z1990 u104 104),(R (R Z7382 u16 16) u64 64),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R Z348 u72 72),(R Z4963 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1383,Z5976,Z1383,Z1383⟩,Z2242,(R u107 Z3045 107)⟩,⟨⟨Z612,Z5287,Z612,Z612⟩,⟨Z1523,Z6388,Z1523,Z1523⟩,(R Z2482 u104 104),Z3339⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5559 u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1674,(R Z6747 u64 64),Z1674,Z1674⟩,Z2645,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4560,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1211 8),Z5792,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z2060 40),(R Z7631 u64 64),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2870⟩,⟨⟨Z455,Z5006,Z455,Z455⟩,⟨Z1420,Z6122,Z1420,Z1420⟩,(R u107 Z2274 107),Z3100⟩,⟨⟨(R u109 Z660 109),(R (R Z5312 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1560,Z6434,Z1560,Z1560⟩,(R u113 Z2510 113),Z3464⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1772,(R Z7056 u16 16),Z1772,Z1772⟩,(R u84 Z2673 84),Z3762⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4647 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1286 90),(R (R Z5831 u63 63) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2155,Z7741,Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 Z501 90),Z5042,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6184,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R u109 Z2321 109),(R Z3181 u64 64)⟩,⟨⟨Z758,(R (R (R Z5463 u22 22) u63 63) u127 127),Z758,Z758⟩,⟨Z1589,Z6476,Z1589,Z1589⟩,(R u49 Z2527 49),Z3524⟩,⟨⟨(R u84 Z1035 84),Z5685,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1840,(R Z7303 u16 16),Z1840,Z1840⟩,(R u113 Z2725 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4117 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1133 70),(R (R Z5737 u63 63) u127 127),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1913,(R (R Z7342 u16 16) u64 64),Z1913,Z1913⟩,Z2778⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4732 u63 63) u127 127),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1350 90),(R (R Z5862 u63 63) u127 127),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u107 Z2229 107),Z2989⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R Z6346 u64 64),Z1503,Z1503⟩,(R u109 (R u78 Z2362 78) 109),(R Z3312 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5526 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1655,Z6620,Z1655,Z1655⟩,(R u49 Z2588 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4410 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1159,Z5766,Z1159,Z1159⟩,⟨Z2038,(R Z7392 u16 16),Z2038,Z2038⟩,Z2841⟩,⟨⟨(R Z352 u87 87),(R Z4973 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,Z5992,Z1392,Z1392⟩,(R u43 Z2246 43),(R Z3073 u64 64)⟩,⟨⟨Z616,(R (R Z5291 u63 63) u127 127),Z616,Z616⟩,⟨(R u90 Z1546 90),Z6402,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R Z2486 u104 104),Z3412⟩,⟨⟨(R Z957 u20 20),(R Z5564 u87 87),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6775 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2659,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4580,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1240 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z7666 u64 64),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2877⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5015,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1435 u20 20) u26 26),Z6132,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,(R u107 Z2278 107),Z3104⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5443 u22 22),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6442,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u113 Z2514 113),Z3489⟩,⟨⟨(R u84 Z1023 84),Z5655,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1779,(R Z7136 u64 64),Z1779,Z1779⟩,(R u49 Z2682 49),Z3793⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4676,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1299,(R (R Z5837 u63 63) u127 127),Z1299,Z1299⟩,⟨Z2178,(R Z7775 u64 64),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R u90 Z505 90),(R (R Z5046 u63 63) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6216,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u109 Z2325 109),Z3206⟩,⟨⟨Z774,(R Z5482 u22 22),Z774,Z774⟩,⟨Z1610,Z6484,Z1610,Z1610⟩,(R u49 Z2532 49),Z3553⟩,⟨⟨(R u84 Z1039 84),(R (R Z5697 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u40 Z1850 40),(R Z7317 u16 16),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2748,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1138 70),(R (R Z5746 u63 63) u127 127),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1939,(R Z7354 u16 16),Z1939,Z1939⟩,Z2784⟩,⟨⟨(R u8 Z305 8),(R (R Z4936 u63 63) u127 127),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1355 90),(R (R Z5868 u63 63) u127 127),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u107 Z2234 107),Z2993⟩,⟨⟨(R Z586 u16 16),(R (R Z5257 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z6354,Z1510,Z1510⟩,(R u45 (R u43 Z2383 43) 45),Z3316⟩,⟨⟨Z883,(R Z5536 u87 87),Z883,Z883⟩,⟨Z1661,Z6674,Z1661,Z1661⟩,(R u113 Z2603 113),Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4510 u63 63) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1163,(R (R Z5773 u63 63) u127 127),Z1163,Z1163⟩,⟨(R Z2047 u104 104),(R Z7433 u64 64),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2847⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1403,Z6016,Z1403,Z1403⟩,(R u43 Z2250 43),(R Z3077 u64 64)⟩,⟨⟨(R u45 Z633 45),Z5300,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z6412,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R u49 Z2495 49),Z3432⟩,⟨⟨(R u84 Z970 84),(R Z5573 u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1731,(R Z6828 u64 64),Z1731,Z1731⟩,(R u84 Z2663 84),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4610,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5815 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7681 u64 64),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2888⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5028 u63 63) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z6144,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u45 Z2312 45),(R u109 Z3139 109)⟩,⟨⟨(R u78 Z713 78),(R Z5449 u22 22),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1574,Z6452,Z1574,Z1574⟩,(R u113 Z2518 113),Z3496⟩,⟨⟨(R u84 Z1027 84),Z5661,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1784,(R Z7171 u64 64),Z1784,Z1784⟩,(R u49 Z2700 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4696,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1336 90),Z5847,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2204,Z7791,Z2204,Z2204⟩,Z2957⟩,⟨⟨(R u43 Z522 43),(R (R Z5050 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1459 84),(R Z6248 u16 16),(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u45 Z2330 45),Z3210⟩,⟨⟨(R u78 Z807 78),(R Z5495 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6524,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2552 113),Z3561⟩,⟨⟨(R Z1064 u22 22),(R (R Z5704 u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1877,(R Z7323 u16 16),Z1877,Z1877⟩,Z2762,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23908 ok23908)
