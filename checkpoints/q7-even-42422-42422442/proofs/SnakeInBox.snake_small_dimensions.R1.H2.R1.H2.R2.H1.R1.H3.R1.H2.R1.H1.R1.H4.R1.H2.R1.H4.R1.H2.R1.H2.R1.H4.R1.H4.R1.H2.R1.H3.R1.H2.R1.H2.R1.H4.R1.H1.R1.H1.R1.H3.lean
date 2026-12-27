import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 7231970434992514236436) (lf 57349)) (node (lf 125905692598437) (lf 900819991971561526) (lf 125905692598437) (lf 125905692598437)) (node (lf 9224218816401005428890) (lf 100059853537308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925351) (lf 1117009263874179136) (lf 1925351) (lf 1925351))) (node (node (lf 22541666230281) (lf 3359055) (lf 8560081973902582349860) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 4295196688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613893) (lf 9371765731446508404766) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 855787288863948860) (lf 7181262891) (lf 7181262891))) (node (node (lf 783713206178758790) (lf 13086752803) (lf 8560226103384309628990) (lf 783713206178758790)) (node (lf 61026184060967) (lf 116553870213136) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 783720897457799212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 7010609499510527197192) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056275853262868) (lf 109964249595932) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4094058517) (lf 7822257240352062128152) (lf 4094058517) (lf 4094058517)) (node (lf 1728711) (lf 7822347324439237607470) (lf 1728711) (lf 1728711)) (node (lf 8523735103) (lf 8560054939110678544396) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1335435) (lf 3211569) (lf 801732003874881574) (lf 1335435)) (node (lf 96218610196615) (lf 109962102112320) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 113254932676636) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1144050653250650188) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3473751) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 33538393350187) (lf 1116979577059786768) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 9150485867354883948574) (lf 1630279) (lf 1630279)) (node (lf 13429720636300764741676) (lf 720654014831771656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389073414974177288) (lf 10939269136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015240155303) (lf 1144050653250650128) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 7379535393577343860780) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004498644) (lf 9002947931467330224136) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378259) (lf 774708756708950046) (lf 1946378259) (lf 1946378259)) (node (lf 11437512780695877238806) (lf 1143997876692156440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 954863182198341686) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 8560136003903971360780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 846773497706807344) (lf 9463472261)) (node (lf 57727649128487) (lf 1144024269602144328) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 1117009263874179100) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047274535) (lf 950356287794053132) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3342697) (lf 8560136020396645777450) (lf 42333143932939)) (node (lf 59927477723173) (lf 900814488306286608) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 7379472340983537303592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 738678308946083848) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946361877) (lf 139646432993296) (lf 1946361877) (lf 1946361877)) (node (lf 8781505959783715618958) (lf 7600770210677578252312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 696403) (lf 9371846803936382615596) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 1116979577060089886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16711606425) (lf 954849988058529820) (lf 16711606425) (lf 16711606425)) (node (lf 1007691) (lf 900822184887844922) (lf 1007691) (lf 1007691)) (node (lf 3162383) (lf 846764700405825550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 1062952876890751036) (lf 9597689991)) (node (lf 128104447402121) (lf 774702701744422928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1144019321196298414) (lf 9150359766565317345310) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139051561) (lf 116009886548010) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11543879812) (lf 3424633) (lf 8707709977384637136946) (lf 11543879812)) (node (lf 103915728511117) (lf 900819985864507408) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 92364077531176) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927409) (lf 6936723444023752441864) (lf 16040927409) (lf 16040927409))) (node (node (lf 1677910023) (lf 927848735823216664) (lf 1677910023) (lf 1677910023)) (node (lf 11879702697) (lf 9150359763266782461976) (lf 11879702697) (lf 11879702697)) (node (lf 972894631594852500) (lf 9371765740242601426990) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816755) (lf 1098966279404814348) (lf 17114816755) (lf 17114816755))) (node (node (lf 855771350710796430) (lf 94563100622883) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550600218) (lf 900814488306286620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778271) (lf 9371873833230728282170) (lf 778271) (lf 778271)) (node (lf 3522841) (lf 801728704534691860) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 747687708834709540) (lf 548871)) (node (lf 1026915284316102818) (lf 927841589735833654) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222026797) (lf 954863182198259740) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 1117002666804346952) (lf 1990891) (lf 1990891))) (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 7010609514903689986084) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 116553869918224) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734412128261) (lf 7600896314765679738910) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726059) (lf 720652915320127496) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837191354310790) (lf 4496523280) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 25841409253391) (lf 954873077803057168) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 7822203208151649861676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 8707709954294892953608) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 113262784528412) (lf 88520954929301) (lf 88520954929301)) (node (lf 7852154901) (lf 83567984508952) (lf 7852154901) (lf 7852154901)) (node (lf 1630359) (lf 9371900848231422787630) (lf 1630359) (lf 1630359)) (node (lf 140204511772862) (lf 6936768482219049484300) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 936839992696242214) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 113260637044800) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956091) (lf 109956263641116) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 9372062998708729348180) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3440987) (lf 8560145025396877279270) (lf 9597722763)) (node (lf 24741897609229) (lf 837761893560287248) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 1116979577060163614) (lf 15503794375) (lf 15503794375)) (node (lf 1941733) (lf 7674485120582419595272) (lf 1941733) (lf 1941733))) (node (node (lf 10035389090457605734408) (lf 13086851088) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403519221903) (lf 837753097467166744) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 9150422824656682041388) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986896951) (lf 6051171644292049518604) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671579283) (lf 86865713848350) (lf 10671579283) (lf 10671579283)) (node (lf 16577388723) (lf 9150539907251877609496) (lf 16577388723) (lf 16577388723)) (node (lf 1777817) (lf 7822320307239519846454) (lf 1777817) (lf 1777817)) (node (lf 3514795) (lf 8707718963693170966540) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3195197) (lf 1062946279820984368) (lf 10000375941)) (node (lf 57727112224777) (lf 136352529055820) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216607263) (lf 756691603112132638) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577798375) (lf 855760900584882188) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3260781) (lf 8560145027595900534826) (lf 42334217707533)) (node (lf 97318390292645) (lf 1116987273641295888) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 9150359772062875484200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911023) (lf 855771899257929736) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704491029) (lf 878288798956634136) (lf 5704491029) (lf 5704491029)) (node (lf 26941189365777) (lf 756688305382555672) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 1144008871808434220) (lf 1728707) (lf 1728707)) (node (lf 16712114409) (lf 8781316788803793485836) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399830) (lf 774711505823563816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16644489368) (lf 783718697226534940) (lf 16644489368) (lf 16644489368)) (node (lf 1728715) (lf 1116994970222854202) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 8781415869095107444750) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 6936723459416915230756) (lf 10134610055)) (node (lf 11342749833) (lf 900803493189845008) (lf 11342749833) (lf 11342749833)) (node (lf 35738356260913) (lf 783713200876404766) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712016103) (lf 950362886474530852) (lf 16712016103) (lf 16712016103))) (node (node (lf 25840603766799) (lf 3539321) (lf 8707718984583891894322) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 1116992771199516688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 1144006672785080360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906513073) (lf 8781397851398063046664) (lf 15906513073) (lf 15906513073))) (node (node (lf 3691241495) (lf 89620801110044) (lf 3691241495) (lf 3691241495)) (node (lf 7717969971) (lf 7822203197156533583896) (lf 7717969971) (lf 7717969971)) (node (lf 729159) (lf 900815587818078254) (lf 729159) (lf 729159)) (node (lf 16846250171) (lf 7010501415318493364236) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 103916399648939) (lf 1116987273641295900) (lf 103916399648939) (lf 103916399648939)) (node (lf 1769632) (lf 109956263641152) (lf 1769632) (lf 1769632)) (node (lf 3473693) (lf 936836693356052500) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 846766900637040676) (lf 1204357)) (node (lf 1368103) (lf 102265520652346) (lf 1368103) (lf 1368103)) (node (lf 33539064438813) (lf 900822184887795740) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 9150539933640156676168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 8781496945983028166692) (lf 79791760605869320014209028)) (node (lf 129205167055019) (lf 783713199668314128) (lf 129205167055019) (lf 129205167055019)) (node (lf 125908377215173) (lf 900806791725056030) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846250155) (lf 6567671468958578475016) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854089) (lf 94568939094032) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810447) (lf 116553870311440) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 819749694476828716) (lf 61028331806735) (lf 61028331806735)) (node (lf 13724918087124272316500) (lf 8560145008904202862600) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805780629) (lf 116561319460892) (lf 10805780629) (lf 10805780629)) (node (lf 7852040213) (lf 1143997876692058136) (lf 7852040213) (lf 7852040213)) (node (lf 5973385289) (lf 837769591349788726) (lf 5973385289) (lf 5973385289)) (node (lf 8523817025) (lf 8560081960708442816524) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 792727003643379754) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 136350381572160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356146207) (lf 1144024264971190300) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443613413) (lf 792708307583631368) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403045515) (lf 3514795) (lf 7231916403891613597738) (lf 10403045515)) (node (lf 59926403964941) (lf 927833887449874448) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 9371873817837565493278) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 116553870237712) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904783) (lf 927825091356753944) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 927836086473326636) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130791) (lf 7674485122781442850828) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 900827138461597726) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 774706000279355420) (lf 12282290327) (lf 12282290327)) (node (lf 778333) (lf 954863182198439990) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 8781587004781436207116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 882803394237464626) (lf 13221666949)) (node (lf 11342766245) (lf 954876381639639118) (lf 11342766245) (lf 11342766245)) (node (lf 105015911243935) (lf 6420241643651337650206) (lf 105015911243935) (lf 105015911243935)) (node (lf 16040911047) (lf 950352989393338382) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3211631) (lf 7674692308155511570480) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 95661806960656) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 7822203205952626606120) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485231) (lf 6272631650169745866760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954846693886673028) (lf 878301993096364056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605737) (lf 6420241640352802766872) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 9150539918246993887276) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 792721504743063564) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 819749701120606252) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 927833887449874460) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 9150485882748046737466) (lf 1663131) (lf 1663131)) (node (lf 3490065) (lf 8707709957593427836942) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 6936741473815424745508) (lf 13356032135)) (node (lf 15637815465) (lf 1116976278524854288) (lf 15637815465) (lf 15637815465)) (node (lf 1441187619047702576) (lf 9371729702649489375262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712016041) (lf 950362886877184042) (lf 16712016041) (lf 16712016041))) (node (node (lf 43432789794823) (lf 3359103) (lf 8707746011679214305340) (lf 43432789794823)) (node (lf 8707709974640019669132) (lf 102259682131984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 1071986469257216176) (lf 7674611221371986198536) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12282175639) (lf 107213926793244) (lf 12282175639) (lf 12282175639)) (node (lf 92487031319406406267060242) (lf 819738699360550936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 679959) (lf 1116988373153087534) (lf 679959) (lf 679959)) (node (lf 16779215084) (lf 8781388846397831544844) (lf 16779215084) (lf 16779215084))) (node (node (lf 1368227) (lf 837765192699297838) (lf 1368227) (lf 1368227)) (node (lf 105015911211163) (lf 95661806960668) (lf 105015911211163) (lf 105015911211163)) (node (lf 876645) (lf 1144024264971190336) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 6567779561946705330196) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1062939682751217700) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 107214866579514) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094009373) (lf 1116994970222805020) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 1117005965339246668) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803497552822404) (lf 3490133) (lf 8707800041680603316260) (lf 900803497552822404)) (node (lf 8633913990596238000266) (lf 900806791724777488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 954873085387358340) (lf 1116979577060065310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930564993069) (lf 7674476113383164837896) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44531361882121) (lf 107214597963792) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510375) (lf 1117005965339246608) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 7822239236948668891180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114405) (lf 8560172030501967134728) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877001) (lf 139648916504604) (lf 14563877001) (lf 14563877001)) (node (lf 34638307680295) (lf 9150485864056349065240) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 9371783759039157452854) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 7010564465713276665868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1044928582776586282) (lf 4630618117)) (node (lf 26940786663461) (lf 109964249628744) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 139646433067036) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547813) (lf 87970326142988) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3342691) (lf 8707664936990316838954) (lf 13624500363)) (node (lf 33538393350157) (lf 783720896249823248) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 6420241649148895789096) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538450182190) (lf 7674512142180183867400) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 136347495456784) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 6346391613663047041048) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 900814488574951468) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 6272559594774731063308) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478020865789331144716) (lf 927848736225869854) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135802505322663) (lf 86865713807388) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 9150512902146787754038) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 6936642382528994508814) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1098976176351641650) (lf 1006706695)) (node (lf 97318121824393) (lf 1144027568137027662) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833775) (lf 7379472335485979164702) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266164902) (lf 846758099376635924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9463480452) (lf 3178869) (lf 7674701315354766327856) (lf 9463480452)) (node (lf 130303739125901) (lf 1116988373152940048) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 837761893963087912) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960233) (lf 7674584199774221926408) (lf 16040960233) (lf 16040960233))) (node (node (lf 116558434312324) (lf 83567380529176) (lf 116558434312324) (lf 116558434312324)) (node (lf 91880723694654925561987088) (lf 7379472332187444281368) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 819750793988456494) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089211) (lf 936836692819181580) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282383) (lf 94562295316515) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576115755) (lf 783720896249823260) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 1116994970222952506) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 738678309751390228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541129293831) (lf 3440973) (lf 8707628904894762926116) (lf 22541129293831)) (node (lf 1400875) (lf 94560953008144) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 819741998700740638) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1062965521945559082) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 3539327) (lf 8781713131959281877052) (lf 96217938911371)) (node (lf 34637904994347) (lf 1144016568389681168) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893197963) (lf 9150512894450206359592) (lf 13893197963) (lf 13893197963)) (node (lf 1990771) (lf 7674638242969750470664) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 107214866432028) (lf 12282159239) (lf 12282159239)) (node (lf 1089973376620322978) (lf 9150404799263056248856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777875) (lf 9371846805035894243374) (lf 1777875) (lf 1777875)) (node (lf 16376496316) (lf 6936741460621285212172) (lf 16376496316) (lf 16376496316))) (node (node (lf 3020234789) (lf 954858789453594670) (lf 3020234789) (lf 3020234789)) (node (lf 7010609527555859234970) (lf 954858784151683100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 139646433067072) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 7010555462912068419604) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 7674692292762348781588) (lf 90117)) (node (lf 125905424130181) (lf 900827140072210486) (lf 125905424130181) (lf 125905424130181)) (node (lf 9224227823600260169882) (lf 900819985864507420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1144030862041055296) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 3408207) (lf 8707655926492527198244) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 109955994845200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412161093) (lf 837756396404949022) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 1062965523153518652) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 136352529055779) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61027123601455) (lf 136347495432208) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162629) (lf 7379481350381815316524) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 10939367452) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852236851) (lf 9150422813661565763608) (lf 7852236851) (lf 7852236851)) (node (lf 2023635) (lf 9150512897748741242926) (lf 2023635) (lf 2023635)) (node (lf 115457101795695841518534718) (lf 8707628891700623392780) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3244337) (lf 846768000148668454) (lf 1597579)) (node (lf 127005338443943) (lf 109964249595968) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 116553870213148) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 9150539936938691559502) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3539287) (lf 7010564480006927826982) (lf 2885787659)) (node (lf 26941055131661) (lf 1144001175226662928) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 9371846796239801221150) (lf 5302198343) (lf 5302198343)) (node (lf 13429720636300764741676) (lf 6493893499862860808200) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 82209907429028706310520840) (lf 4496818192) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 97318524477583) (lf 756688302966538264) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 837764093791649836) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 8781695088973470040072) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 878296495940796446) (lf 1946378251) (lf 1946378251)) (node (lf 11437512784544503480342) (lf 7822347312344609701912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368537) (lf 1144014369366474806) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 8707709956493916209164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 855780696961564720) (lf 10000343173)) (node (lf 57727112241161) (lf 113262784528460) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638307647519) (lf 1144030862041055260) (lf 34638307647519) (lf 34638307647519)) (node (lf 7449927719) (lf 846753701330124812) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559941) (lf 3178861) (lf 8707709972986590625834) (lf 15944059559941)) (node (lf 59926403915789) (lf 94563100622864) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 774711499985092648) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 765699906710355976) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 139651063988240) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 7822131139562495524888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942163) (lf 927836086473424940) (lf 942163) (lf 942163)) (node (lf 8121131113) (lf 7231790286609372577804) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038557708) (lf 1116999920575774750) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16711491737) (lf 1116979577059786780) (lf 16711491737) (lf 16711491737)) (node (lf 614427) (lf 102259682181178) (lf 614427) (lf 614427)) (node (lf 3211535) (lf 6936714440123032567822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 1071960076145508412) (lf 10134560903)) (node (lf 11879653541) (lf 819738698689216528) (lf 11879653541) (lf 11879653541)) (node (lf 1144019321196298398) (lf 9371720695450234617886) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66527500509225) (lf 116010423418930) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3449251) (lf 9002857882564526833714) (lf 1171471)) (node (lf 103915460010125) (lf 100060658843664) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906121) (lf 927833887450071080) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040730801) (lf 7010510420318724866056) (lf 16040730801) (lf 16040730801))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 3691192343) (lf 3691192343)) (node (lf 11879686313) (lf 9371720692151699734552) (lf 11879686313) (lf 11879686313)) (node (lf 1098997070630109332) (lf 837765192497971246) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114816747) (lf 6272631652368769122316) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805829785) (lf 94568939356204) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124557991190806554) (lf 94563100622876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564335777) (lf 9150539925943575281722) (lf 14564335777) (lf 14564335777)) (node (lf 3375389) (lf 846764700808478740) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 765702107344224292) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 927848737836482614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026781) (lf 1116992771199516700) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1144024264971223112) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 7674692301558441803812) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 136347495137296) (lf 129204361732267) (lf 129204361732267)) (node (lf 97926681079912863791333380) (lf 7822257243650597011486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846282987) (lf 6051162634893771505672) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 13086457872) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 1117002666804314128) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 9150368781461153497132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679253) (lf 8781496930589865377800) (lf 7852679253) (lf 7852679253))) (node (node (lf 10805780631) (lf 116553869975580) (lf 10805780631) (lf 10805780631)) (node (lf 4093943829) (lf 927825091357048856) (lf 4093943829) (lf 4093943829)) (node (lf 2023575) (lf 9372062977818008420398) (lf 2023575) (lf 2023575)) (node (lf 140204511707326) (lf 7010555458514021908492) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1062940782262845478) (lf 1089541)) (node (lf 127005338427527) (lf 113262784528448) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356211759) (lf 927851479636181020) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443580645) (lf 630578720192692232) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3490139) (lf 6567833617236861780010) (lf 10403029131)) (node (lf 59926403964965) (lf 92363272028176) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 1144001175227039774) (lf 13490512007) (lf 13490512007)) (node (lf 15906676909) (lf 720657313366704136) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 113262784528400) (lf 1543675923) (lf 1543675923)) (node (lf 105015105904807) (lf 83567178907672) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416623758) (lf 9371783753541599313964) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800631) (lf 6272532573176966791180) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 89620801388574) (lf 10671579275) (lf 10671579275)) (node (lf 12819292327) (lf 9371900836136794882072) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 9150485880549023481910) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 8781505939988143390732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1098975076840013872) (lf 11074117765)) (node (lf 57727649128457) (lf 139646433067043) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 7822176178857304195102) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257863) (lf 950363984375562252) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3309933) (lf 8707718980185845383210) (lf 42333143932933)) (node (lf 103915728511147) (lf 1144008871808172048) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485877768) (lf 9371720700947792756776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718415) (lf 882793497022201864) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 7822176175558769311768) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 7822347323339725979692) (lf 1990867) (lf 1990867)) (node (lf 16712114393) (lf 738678309214519308) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613777399822) (lf 878296496611885096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136351657033880) (lf 92363272028188) (lf 136351657033880) (lf 136351657033880)) (node (lf 2056403) (lf 1144016568389730362) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 6936768483318561112078) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 7010510435711887654948) (lf 11208351879)) (node (lf 15637749925) (lf 83567984181264) (lf 15637749925) (lf 15637749925)) (node (lf 4362592317) (lf 783713201681711134) (lf 4362592317) (lf 4362592317)) (node (lf 15638257833) (lf 950352991003951142) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789811215) (lf 3187075) (lf 8707718990081450033212) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 1144014369366392848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 900812289551695912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638077617) (lf 6494019600652427411464) (lf 15638077617) (lf 15638077617))) (node (node (lf 10268893331) (lf 107212987154460) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 9150368770466037219352) (lf 3959840787) (lf 3959840787)) (node (lf 974937) (lf 95662612414510) (lf 974937) (lf 974937)) (node (lf 16846332141) (lf 7674584201973245181964) (lf 16846332141) (lf 16846332141))) (node (node (lf 352291) (lf 1144008874291871788) (lf 352291) (lf 352291)) (node (lf 103916399583387) (lf 1144008871808172060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1704096) (lf 927851479636181056) (lf 1704096) (lf 1704096)) (node (lf 3490077) (lf 1062937482922655764) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 882795697656070180) (lf 1335429)) (node (lf 30239724216359) (lf 107214866481210) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575917) (lf 102259682131996) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 9371900862525073948744) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3391829) (lf 9002857874867945439268) (lf 110511187370119)) (node (lf 6862972516324592599178) (lf 819741997224149008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117111478853765) (lf 86866519392286) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 107213926793232) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123585063) (lf 136347495530512) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 7379517379178834346028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114419) (lf 8707718961494147710984) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876937) (lf 136350381572124) (lf 10268876937) (lf 10268876937)) (node (lf 1387172460931465236) (lf 900803493458673688) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 8120901717) (lf 7600896327959819272246) (lf 8120901717) (lf 8120901717)) (node (lf 25770786880) (lf 8707655913298387664908) (lf 25770786880) (lf 25770786880)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 801734202898137130) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 136352529055808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956079) (lf 113254932774940) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906676933) (lf 950363984107126792) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3162467) (lf 7674638261661448142890) (lf 11476787339)) (node (lf 33538393350181) (lf 954855485616750608) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9150539910550412492830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 6936642379230459625480) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 116561319460880) (lf 12013707411) (lf 12013707411)) (node (lf 131404458746027) (lf 954846689523630104) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523123217) (lf 954857684640202796) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 8707502790911056789516) (lf 16712130743) (lf 16712130743))) (node (node (lf 837756402512576650) (lf 89620801486878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577388711) (lf 783713199668314140) (lf 16577388711) (lf 16577388711)) (node (lf 761939) (lf 1116992771199696950) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 8707908114877520871436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 936846589766008882) (lf 13221798021)) (node (lf 92919941079177) (lf 954876383787122766) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866543) (lf 6715389548831227346974) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911015) (lf 792711605313208334) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 8560136023695180660784) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 95662612267024) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 9150368779262130241576) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452463) (lf 6493992579054663139336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558434312338) (lf 878304192119652376) (lf 116558434312338) (lf 116558434312338)) (node (lf 26941055115281) (lf 6715389545532692463640) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632900) (lf 9371900847131911159852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833403) (lf 846764700271607820) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014166282395) (lf 878301994438541356) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399027) (lf 954855485616750620) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 9371846811632964010042) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 7231979438893234110478) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7010528450110397169700) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 1143997876691730448) (lf 128104984289417) (lf 128104984289417)) (node (lf 1597507) (lf 6863008537417445982238) (lf 1597507) (lf 1597507)) (node (lf 136904835670185) (lf 950363986388828202) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863667727) (lf 3383707) (lf 8560226102284798001212) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 927843783054671888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 954855485617045544) (lf 5302231115) (lf 5302231115)) (node (lf 130857723101360) (lf 6936768480020026228744) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10671546515) (lf 100066497314844) (lf 10671546515) (lf 10671546515)) (node (lf 102816619585683) (lf 7379517368183718068248) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 1144009971319963694) (lf 581655) (lf 581655)) (node (lf 16779215036) (lf 6936723446222775697420) (lf 16779215036) (lf 16779215036))) (node (node (lf 1400995) (lf 878304193596047406) (lf 1400995) (lf 1400995)) (node (lf 138001528610987) (lf 900815587817930780) (lf 138001528610987) (lf 138001528610987)) (node (lf 876647) (lf 113254932774976) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 6936714443421567451156) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1098968479770247204) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 954870335869190202) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658630518499585654812) (lf 1144016568389681180) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047258149) (lf 1144027563506122828) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812293645844612) (lf 3539285) (lf 8707908128071660404772) (lf 900812293645844612)) (node (lf 8633913991695749628042) (lf 86866519113744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1026930679425286276) (lf 1144001175226941470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162339885) (lf 8559919828922833928200) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 44533509398541) (lf 102265520603152) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015240155307) (lf 1144027563506122768) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644899552838074382) (lf 9150404810258172526636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114389) (lf 8560226073697495678984) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969714099905612644488) (lf 139646432993308) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579116744491030) (lf 9371846792941266337816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901657) (lf 900819985864589366) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 7010609501709550452748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1062942981286101034) (lf 2483200005)) (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 954876376337989660) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 738667310273036300) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7010609518202224869418) (lf 7453250302387237781643)) (node (lf 59927477755949) (lf 819749693805658128) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259986953) (lf 6715389554328785485864) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 8559955857719852957704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677893651) (lf 136352529055760) (lf 1677893651) (lf 1677893651)) (node (lf 8781505959783715651750) (lf 711652308303462424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 7600959372857044434988) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 6493920523659648335884) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 954870333990141982) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9076653868811560468630) (lf 900806791724777500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 9371873831031705026614) (lf 778267) (lf 778267)) (node (lf 3244301) (lf 738678309348737038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 855787294031331388) (lf 2617319431)) (node (lf 128104984289447) (lf 1144030866671910996) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833759) (lf 774706002426953758) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 950362885400789012) (lf 1908841) (lf 1908841))) (node (node (lf 94567463469188) (lf 3252619) (lf 8560145030894435418160) (lf 94567463469188)) (node (lf 103915728511141) (lf 1144009971319816208) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502109321) (lf 837761894768394280) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960209) (lf 8560027915313891016712) (lf 16040960209) (lf 16040960209))) (node (node (lf 1237015) (lf 107212584779800) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 774702703892070424) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704738771141) (lf 7600878309163263246382) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 1044923083876270092) (lf 2056435) (lf 2056435))) (node (node (lf 720663361889681550) (lf 94568939257900) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94902964506261946789871642) (lf 819749693805658140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241755165) (lf 1144016568389828666) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 747685509006147604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3457357) (lf 8781415881189735350308) (lf 40133852209159)) (node (lf 32438747504683) (lf 95660598853648) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 7600878300367170224158) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1071972721200316458) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 3178881) (lf 9003074060844199149628) (lf 113810124955787)) (node (lf 61026184060971) (lf 109955995140112) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772246155) (lf 9371873823335123632168) (lf 15772246155) (lf 15772246155)) (node (lf 7852679219) (lf 8560081958509419560968) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 10939269148) (lf 1253401) (lf 1253401)) (node (lf 1089971177395601554) (lf 837753097870065688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 954858784151928878) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 7010528436916257636364) (lf 2089087) (lf 2089087))) (node (node (lf 3020201989) (lf 878304194132918326) (lf 3020201989) (lf 3020201989)) (node (lf 9224227824150620029098) (lf 1116988373152940060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 954876376337989696) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 6936777493816350752788) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 8707709960891962720276) (lf 155653)) (node (lf 125905692565637) (lf 100066497495094) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548349) (lf 100060658843676) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1144050653250650176) (lf 1892547) (lf 1892547))) (node (node (lf 40134926016521) (lf 3440975) (lf 6936777502612443775012) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 5100503056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 55530505183301) (lf 7379535385880762466334) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846266603) (lf 5239505895649074839560) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837190347636870) (lf 107212584452112) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 61026184060943) (lf 139646432968720) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 783720898263105580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 7674692286165279014920) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056275853262856) (lf 13086851100) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 3422855189) (lf 9371783742546483036184) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 9371873826633658515502) (lf 1728663) (lf 1728663)) (node (lf 140204310388927) (lf 8781415867995595816972) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335443) (lf 3309873) (lf 855775199403425830) (lf 1335443)) (node (lf 100616656707719) (lf 10939367488) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 136347495432220) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852564517) (lf 9371900865823608832078) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3359067) (lf 8560136018197622521894) (lf 2885804043)) (node (lf 59926672416811) (lf 774711497837576208) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 927828389892030494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 6936615357632695353352) (lf 1941739) (lf 1941739))) (node (node (lf 10035389090457605750796) (lf 13086752784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403519221927) (lf 774702701744455704) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 7600896322462261133356) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523817079) (lf 5460875833932270125068) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959660571) (lf 783715955963707422) (lf 3959660571) (lf 3959660571)) (node (lf 12819292339) (lf 9150512885654113337368) (lf 12819292339) (lf 12819292339)) (node (lf 1777865) (lf 900819986133090358) (lf 1777865) (lf 1777865)) (node (lf 3326211) (lf 8781496932788888633356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 882802294725836848) (lf 11074084997)) (node (lf 26940786647049) (lf 116559171977292) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 1144050653250650140) (lf 69823216672815) (lf 69823216672815)) (node (lf 6912794663) (lf 950362884863918092) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3195245) (lf 8781496949281563050026) (lf 24740957921293)) (node (lf 59927477723149) (lf 927836086473162768) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874249) (lf 7600833269868454576168) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 792721504474628104) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677893637) (lf 89620398440472) (lf 1677893637) (lf 1677893637)) (node (lf 1450033) (lf 6346436649659320827928) (lf 1450033) (lf 1450033)) (node (lf 679955) (lf 954857684640301100) (lf 679955) (lf 679955)) (node (lf 13872496543863466164312) (lf 7674512144379207122956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 1302559) (lf 1302559)) (node (lf 12215189656) (lf 1144001175226662940) (lf 12215189656) (lf 12215189656)) (node (lf 1007643) (lf 927843783054721082) (lf 1007643) (lf 1007643)) (node (lf 3244303) (lf 8707601871202370748430) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 936856485370658884) (lf 11208302727)) (node (lf 97318121808009) (lf 837753097467133968) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019321196232862) (lf 6715398556030482104350) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282196222757368004648) (lf 950352990869733412) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43431850270731) (lf 3473785) (lf 7231979458684443410482) (lf 43431850270731)) (node (lf 130304812884133) (lf 927841584031383568) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 954855485616947240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709713) (lf 7674593206973476683784) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080563219) (lf 1116999920173121560) (lf 2080563219) (lf 2080563219)) (node (lf 97318457409704) (lf 6715398552731947221016) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098995421161226388) (lf 9150422825756193669166) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816699) (lf 6493992581253686394892) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805821592) (lf 94563100811308) (lf 10805821592) (lf 10805821592)) (node (lf 105016045559987) (lf 927836086473162780) (lf 105016045559987) (lf 105016045559987)) (node (lf 1769680) (lf 9371900854828492554298) (lf 1769680) (lf 1769680)) (node (lf 3391773) (lf 855771900063236116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 792723705108496420) (lf 1106053)) (node (lf 1026913085091496068) (lf 954870335600754742) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4094124077) (lf 1144014369366392860) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 9150512912042392404040) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 8560136017098110894116) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 139646432673808) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 9150422816960100646942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 6272523563778688778248) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 89620801110032) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743823) (lf 1144024264971190288) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 9371729710346070769708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121131093) (lf 7231979435594699227144) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893321) (lf 116559171977244) (lf 10268893321) (lf 10268893321)) (node (lf 7852236837) (lf 954846689523925016) (lf 7852236837) (lf 7852236837)) (node (lf 1108004269683425430) (lf 837769590544482358) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140204243271870) (lf 7231916387398939181068) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1071947981517602854) (lf 872488965)) (node (lf 6715398561535624495238) (lf 116559171977280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211743) (lf 954873077803057180) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241477) (lf 950352988990685192) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3539291) (lf 6936768498711723900970) (lf 11476770955)) (node (lf 33538124898317) (lf 900812289282998288) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 7822347315643144585246) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 6051198663690790535176) (lf 1941677) (lf 1941677))) (node (node (lf 3422724115) (lf 116553869975568) (lf 3422724115) (lf 3422724115)) (node (lf 96218744414351) (lf 900803493189877784) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 900814488306450476) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 6493893502061884063756) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550660251) (lf 86865915412510) (lf 12550660251) (lf 12550660251)) (node (lf 12819292311) (lf 9372062965723380514840) (lf 12819292311) (lf 12819292311)) (node (lf 14564270233) (lf 9371846809433940754486) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 7674728317161321299980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 846774597218435122) (lf 13221601413)) (node (lf 10920940892388331929608) (lf 139646433067075) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 105015911309471) (lf 9150341752166807830558) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 882782498349154316) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3342701) (lf 7010609521500759752752) (lf 42334217805837)) (node (lf 97318390292621) (lf 819750793317302288) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 783718698434543656) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718383) (lf 936836692550746120) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941189333009) (lf 9150341748868272947224) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 9150512896649229615148) (lf 1728659) (lf 1728659)) (node (lf 16712016089) (lf 747685508469276684) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551960982613777367054) (lf 92369916002344) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136351657033880) (lf 900812289282998300) (lf 136351657033880) (lf 136351657033880)) (node (lf 1728667) (lf 900822185156345914) (lf 1728667) (lf 1728667)) (node (lf 3440913) (lf 7010555459613533536270) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 128104447385737) (lf 927825091356721168) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592305) (lf 7822203200455068467230) (lf 4362592305) (lf 4362592305)) (node (lf 16712016101) (lf 950356289807319082) (lf 16712016101) (lf 16712016101))) (node (node (lf 43433863553039) (lf 3219847) (lf 7674728343549600366652) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 102258876825616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130857723298000) (lf 6936741458422261956616) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10671562903) (lf 92369915805724) (lf 10671562903) (lf 10671562903)) (node (lf 7718002739) (lf 9371729699350954491928) (lf 7718002739) (lf 7718002739)) (node (lf 729111) (lf 927837185984954414) (lf 729111) (lf 729111)) (node (lf 16846332093) (lf 8560027917512914272268) (lf 16846332093) (lf 16846332093))) (node (node (lf 417827) (lf 1144021519279570988) (lf 417827) (lf 417827)) (node (lf 138001394393259) (lf 819750793317302300) (lf 138001394393259) (lf 138001394393259)) (node (lf 14497218720) (lf 954873077803057216) (lf 14497218720) (lf 14497218720)) (node (lf 3522845) (lf 1071944682177413140) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 936838893184614436) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 900827140340645946) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575901) (lf 927843783054671900) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 9372062992111659581512) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261111943) (lf 3424597) (lf 8560145024297365651492) (lf 110512261111943)) (node (lf 8633913991695816810658) (lf 837756396002066448) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 125908377182341) (lf 927828389891932190) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 7010393326728413020168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 107214061027344) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 139646433067024) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 819749695282135084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641320661) (lf 8781505937789120135176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805780617) (lf 136352529055772) (lf 10805780617) (lf 10805780617)) (node (lf 1387172460931350548) (lf 7600959361861928157208) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 5973385241) (lf 7822257256844736544822) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 8781442889593360089100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 846770199171924010) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 139648916504640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956063) (lf 116553870311452) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676901) (lf 950367282642059272) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3195235) (lf 8560081977201117233194) (lf 13624270987)) (node (lf 26941055082509) (lf 1116985074618007568) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9371900839435329765406) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 7010429355525432049672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 136347495194640) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 1116976278524887064) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 1116987273641459756) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783987) (lf 720657313635139596) (lf 17114783987) (lf 17114783987))) (node (node (lf 33537051025429) (lf 107212987531294) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642841255) (lf 819741997224149020) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1144014369366573110) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 8781713105571002810380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 1062947379332612146) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 1117005970372755534) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 6862963501421172195358) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577781927) (lf 116009215361044) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098436) (lf 3342703) (lf 8707709976285125509168) (lf 81000834017453136398098436)) (node (lf 130303739125925) (lf 927837185984806928) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 819747495453573160) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773255855) (lf 6936714436824497684488) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954846693886673028) (lf 83567178965016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605713) (lf 6862963498122637312024) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 9372062976718496792620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255332411) (lf 855771899526365196) (lf 8255332411) (lf 8255332411))) (node (node (lf 88521357582479) (lf 837764099630121004) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638710399019) (lf 1116985074618007580) (lf 34638710399019) (lf 34638710399019)) (node (lf 137453047988378) (lf 927843783054819386) (lf 137453047988378) (lf 137453047988378)) (node (lf 3358995) (lf 7674701296663068655630) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1122313) (lf 3375437) (lf 7674611236765148987428) (lf 1122313)) (node (lf 15637749897) (lf 86863432089616) (lf 15637749897) (lf 15637749897)) (node (lf 565315) (lf 819741997895434270) (lf 565315) (lf 565315)) (node (lf 9150634525732254580904) (lf 950367284923760682) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 8707800054874742849596) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 954865381221548048) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 1116985074618302504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857454665904) (lf 7010555456314998652936) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10671546503) (lf 107214597963804) (lf 10671546503) (lf 10671546503)) (node (lf 133603213631667) (lf 819738700165857304) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 900815588086579246) (lf 974871) (lf 974871)) (node (lf 16779149500) (lf 6494019602851450667020) (lf 16779149500) (lf 16779149500))) (node (node (lf 1466531) (lf 95668450885678) (lf 1466531) (lf 1466531)) (node (lf 102816351084699) (lf 95662612267036) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 116553870311488) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9002749779680795328532) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 765703206855852070) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1116999922454822970) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685107373) (lf 109955995140124) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 1117009263874179148) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294652502150) (lf 3359063) (lf 8781713118765142343716) (lf 900812294652502150)) (node (lf 1417261) (lf 927828389891653648) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7600959365160463040542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639370194860933196) (lf 8707493781512778776584) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 44533509398537) (lf 107214866432016) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510351) (lf 1117009263874179088) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 9371765739143089799212) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641205973) (lf 8707800026287440527368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 139651063988252) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 954846689524023320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777877) (lf 100060658925622) (lf 1777877) (lf 1777877)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 1098971778305130538) (lf 4630683653)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576082975) (lf 1117005965339246620) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 950349690724188172) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3211625) (lf 7231970447087142141994) (lf 1155085)) (node (lf 59926672416781) (lf 837764092583575568) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852101) (lf 6862963506918730334248) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 8707529810309797806088) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46730922074131) (lf 139646432731152) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781442908838841073806) (lf 7379409281792660979736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712335) (lf 7822320301741961707564) (lf 1712335) (lf 1712335)) (node (lf 16577781943) (lf 6567707499954620760076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606868) (lf 1116979577059827742) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282306713) (lf 86866519113756) (lf 12282306713) (lf 12282306713)) (node (lf 680011) (lf 9150539923744552026166) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 792721504877281294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 882808891795603516) (lf 2617368583)) (node (lf 11342766217) (lf 1144050657881211000) (lf 11342766217) (lf 11342766217)) (node (lf 140200551768223) (lf 7600833264370896437278) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755017) (lf 116009483894820) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11543879818) (lf 3375481) (lf 8781587024572645507120) (lf 11543879818)) (node (lf 97318390243469) (lf 837769590141796368) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 7822257249148155150376) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960177) (lf 8781388844198808289288) (lf 16040960177) (lf 16040960177))) (node (node (lf 1677910035) (lf 900827138058944536) (lf 1677910035) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 7600833261072361553944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704470204565) (lf 7822239238048180518958) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 1062937482385784844) (lf 2056427) (lf 2056427))) (node (node (lf 855771900802187414) (lf 94562496806956) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124558541550665770) (lf 837764092583575580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 7822347331036307374138) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 765699907515662356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271621) (lf 3490125) (lf 6936768495413189017636) (lf 13745036271621)) (node (lf 25841543503883) (lf 100059182235664) (lf 25841543503883) (lf 25841543503883)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 8255299691) (lf 1098994318964588586) (lf 8255299691) (lf 8255299691))) (node (node (lf 96217938911367) (lf 3211649) (lf 7674728344649111994430) (lf 96217938911367)) (node (lf 34637904994343) (lf 5100797968) (lf 34637904994343) (lf 34637904994343)) (node (lf 1053955576127045770) (lf 9371900844932887904296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 7010564463514253410312) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261021641035644936) (lf 13086752796) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1089973376418857106) (lf 7379535382582227583000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023641) (lf 1116988373153185838) (lf 2023641) (lf 2023641)) (node (lf 8523833455) (lf 7231889365801174908940) (lf 8523833455) (lf 8523833455))) (node (node (lf 88255274378863047984037892) (lf 100066497396790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150620029082) (lf 1144009971319816220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1117005965339246656) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 9002812830075578630164) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 9002857866071852417044) (lf 90119)) (node (lf 774711505958748292) (lf 107214598144054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575931) (lf 927841584031383580) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 954873077803089992) (lf 1892515) (lf 1892515))) (node (node (lf 40134926082057) (lf 3457359) (lf 9002812838871671652388) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 113254932381712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336097181701) (lf 837756397210255390) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837191354310794) (lf 10938974224) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34637770743847) (lf 109956263641104) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 7600842279266732589100) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 8560136001704948105224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275853246472) (lf 113260637044764) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7852154917) (lf 900803493190172696) (lf 7852154917) (lf 7852154917)) (node (lf 2023623) (lf 9150539919346505515054) (lf 2023623) (lf 2023623)) (node (lf 140204511772910) (lf 6567833600744187363340) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1597587) (lf 3326257) (lf 882796797167697958) (lf 1597587)) (node (lf 127005875314855) (lf 13086851136) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 139646432968732) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 9372062995410194464846) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3391835) (lf 8707709970787567370278) (lf 5033517067)) (node (lf 33538124898341) (lf 783718697226534928) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 954849988058906654) (lf 13893181639) (lf 13893181639)) (node (lf 15906726061) (lf 7010402333927667777544) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750792) (lf 109964249595920) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015240155279) (lf 819738698689249304) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 7822257251347178405932) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 720654015100207116) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 878304192522305566) (lf 3959676955) (lf 3959676955)) (node (lf 12282388647) (lf 9371873814539030609944) (lf 12282388647) (lf 12282388647)) (node (lf 2040025) (lf 7600959378354602573878) (lf 2040025) (lf 2040025)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 1044931881311469616) (lf 13221568645)) (node (lf 57727649128485) (lf 116561319460940) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 6346436652957855711262) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040927463) (lf 846753702135431180) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3244397) (lf 7231979454286396899370) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 954857684640038928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877828) (lf 7822194198753371848744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911055) (lf 846764700003172360) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704458261) (lf 107212584484888) (lf 5704458261) (lf 5704458261)) (node (lf 35737416622125) (lf 756688304577249304) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1116987273641558060) (lf 1745107) (lf 1745107)) (node (lf 16712130793) (lf 8707529812508821061644) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16644489384) (lf 774711497837576220) (lf 16644489384) (lf 16644489384)) (node (lf 104576584825608356753915930) (lf 954865381221597242) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293455) (lf 6936741461720796839950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 6494001601647080685604) (lf 13355786375)) (node (lf 128104984289445) (lf 83567178874896) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019320927797406) (lf 6862972508620426952734) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13282128667113555558440) (lf 950356289404665892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43431850270727) (lf 3506553) (lf 8560145031993947045938) (lf 43431850270727)) (node (lf 130303739076749) (lf 954863182198259728) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 1116985074618204200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709681) (lf 8560036922513145774088) (lf 15906709681) (lf 15906709681))) (node (node (lf 2080563207) (lf 1144021517937393688) (lf 2080563207) (lf 2080563207)) (node (lf 3959873587) (lf 783709902341521432) (lf 3959873587) (lf 3959873587)) (node (lf 778329) (lf 9371783754641110941742) (lf 778329) (lf 778329)) (node (lf 16846315707) (lf 6936714439023520940044) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 1116987276527599660) (lf 303139) (lf 303139)) (node (lf 105016045559979) (lf 954857684640038940) (lf 105016045559979) (lf 105016045559979)) (node (lf 14497218720) (lf 9372062984415078187066) (lf 14497218720) (lf 14497218720)) (node (lf 3440925) (lf 882793497827508244) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 801730904363253796) (lf 1138821)) (node (lf 1026915284114751620) (lf 1144021519950659638) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094124061) (lf 102258876825628) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 9371873840927309676616) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209030) (lf 3244369) (lf 8707709969688055742500) (lf 79791760605869320014209030)) (node (lf 102816082649227) (lf 774706000279355408) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681115943859833552900) (lf 9371783745845017919518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 6493884492663606050824) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 107212987154448) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585067) (lf 113254932774928) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 6863008545114027376684) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 7674701293364533772296) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954912905) (lf 116553870237724) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852236821) (lf 1116976278525181976) (lf 7852236821) (lf 7852236821)) (node (lf 1777753) (lf 7379535399074901999670) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678910) (lf 7674638245168773726220) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1098969579281874982) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 116561319460928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956087) (lf 1117002666804314140) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241445) (lf 950356287525617672) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3318163) (lf 7010555475006696325162) (lf 13624254603)) (node (lf 59927477723179) (lf 92364077334544) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 9150512888952648220702) (lf 13893165191) (lf 13893165191)) (node (lf 15906676909) (lf 6272559592575707807752) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 116559171977232) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971431) (lf 83567984214040) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 94563100786732) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 6936615359831718608908) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 107212987432990) (lf 12550627475) (lf 12550627475)) (node (lf 16577454263) (lf 756691601501437980) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 927841584031563830) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 8707800028486463782924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 855781796473192498) (lf 11074183301)) (node (lf 97318121824421) (lf 139651063988300) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 9371702681051725103134) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577847527) (lf 1062926485121818636) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 7231970450385677025328) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 837765192095219728) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 783718699239850024) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040714415) (lf 6125057697579801018376) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572884127876) (lf 878297595049787416) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737416622097) (lf 9371702677753190219800) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 9371873825534146887724) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 765699906978791436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86441664369572064459407374) (lf 107213658521640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16644374680) (lf 92364077334556) (lf 16644374680) (lf 16644374680)) (node (lf 2056395) (lf 7822320309438543102010) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 7674638246268285353998) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 6494019616045590200356) (lf 11208417415)) (node (lf 11879653513) (lf 954846689523597328) (lf 11879653513) (lf 11879653513)) (node (lf 4362575921) (lf 9150368773764572102686) (lf 4362575921) (lf 4362575921)) (node (lf 16712016073) (lf 950357389318963242) (lf 16712016073) (lf 16712016073))) (node (node (lf 43432789794827) (lf 3416479) (lf 8560172059089269456956) (lf 43432789794827)) (node (lf 8707709976289488486540) (lf 900822184887795728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 9150485872852442087464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130857723297968) (lf 7010528434717234380808) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10268893319) (lf 94568939094044) (lf 10268893319) (lf 10268893319)) (node (lf 63225610002451) (lf 6863008534118911098904) (lf 63225610002451) (lf 63225610002451)) (node (lf 680007) (lf 954858784151830574) (lf 680007) (lf 680007)) (node (lf 16443613373) (lf 8707601870102859120652) (lf 16443613373) (lf 16443613373))) (node (node (lf 1351843) (lf 878301994572759086) (lf 1351843) (lf 1351843)) (node (lf 105015911276715) (lf 837765192095219740) (lf 105015911276715) (lf 105015911276715)) (node (lf 843877) (lf 1117002666804314176) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098966279941685268) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1044925284241702948) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 102265520750650) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738221912093) (lf 954865381221548060) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 954876376337989708) (lf 7852597349) (lf 7852597349))) (node (node (lf 756688309476966532) (lf 3473749) (lf 8707718976887310499876) (lf 756688309476966532)) (node (lf 8633859947400709554314) (lf 86865713807376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276696404162) (lf 954849988058808350) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 100066497314832) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 954876376337989648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 7600878308063751618604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662549) (lf 7674728314962298044424) (lf 16443662549) (lf 16443662549))) (node (node (lf 14563942553) (lf 139646432731164) (lf 14563942553) (lf 14563942553)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9150422830154240180278) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 9002803818478277361676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 882798996190953514) (lf 2483134469)) (node (lf 1384489) (lf 139651063988288) (lf 1384489) (lf 1384489)) (node (lf 34638576148527) (lf 136347495530524) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443547845) (lf 950340894631034892) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3309923) (lf 8707655929791062081578) (lf 11476885643)) (node (lf 59926672416805) (lf 1144006672784883728) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 9372062969021915398174) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 7231790284410349322248) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 136350381572112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 1143997876691763224) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 1144008871808335916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 927831144039825438) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015642742935) (lf 837756396002066460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 7822347328837284118582) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 720657313769357326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1071954578587369522) (lf 1105927)) (node (lf 11879653543) (lf 1144027565989544014) (lf 11879653543) (lf 11879653543)) (node (lf 105015642808479) (lf 774706001621647390) (lf 105015642808479) (lf 105015642808479)) (node (lf 15503777959) (lf 950352989795991572) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567463469188) (lf 3482023) (lf 7231979457584931782704) (lf 94567463469188)) (node (lf 103915460059277) (lf 954858784151683088) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912455598217) (lf 9371765736944066543656) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372022478413690945710) (lf 7010501413119470108680) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558232961156) (lf 89620398735384) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737416572945) (lf 774702703086764056) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 6863008546213539004462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255266875) (lf 882793497290637324) (lf 8255266875) (lf 8255266875))) (node (node (lf 105014166282391) (lf 878304193461829676) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064487979) (lf 1144006672784883740) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 954865381221695546) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 8781505941087655018510) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 8560054952304818077732) (lf 13745036271623)) (node (lf 8560081976655523119240) (lf 92361661317136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 581699) (lf 7379517371482252951582) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1044951123436044330) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 8707908141265799938108) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 1116994970222805008) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772278987) (lf 1144006672785178664) (lf 15772278987) (lf 15772278987)) (node (lf 129757943038128) (lf 7231916385199915925512) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12282224791) (lf 102265520603164) (lf 12282224791) (lf 12282224791)) (node (lf 837769598262853778) (lf 7822239225953552613400) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038938879508502) (lf 9150485876150976970798) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 137455329968316) (lf 6567806579146423091212) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1351717) (lf 107214061174830) (lf 1351717) (lf 1351717)) (node (lf 138001260109995) (lf 927837185984806940) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 136347495530560) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 6936768486617095995412) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 792724804620124198) (lf 1204363)) (node (lf 100617059377319) (lf 1144021520219095098) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685099180) (lf 5100797980) (lf 12685099180) (lf 12685099180)) (node (lf 7315693637) (lf 1144030862041055308) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294652502148) (lf 3424599) (lf 6936768496512700645414) (lf 900812294652502148)) (node (lf 26941055131685) (lf 954849988058529808) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 7822320294045380313118) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639370194860933164) (lf 8781280757807751200776) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10035244958226898321416) (lf 4295254032) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403519221931) (lf 1144030862041055248) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967695) (lf 837764092986343468) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 8781587002582412951560) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 878294296917508126) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503578646) (lf 1116976278525280280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 927841584031465526) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 7674692288364302270476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 801737501433020464) (lf 4630814725)) (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 1144027563506122780) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449944167) (lf 950352989259120652) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 3309929) (lf 7674692304856976687146) (lf 42332338626571)) (node (lf 33538124849165) (lf 94562295316496) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 774711499179786280) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 8781316786604770230280) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509587) (lf 139648916504592) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651726) (lf 711652309108768792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712329) (lf 9150485875051465343020) (lf 1712329) (lf 1712329)) (node (lf 9372063017957968363702) (lf 6936642381429482881036) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020038606860) (lf 1116982328389730334) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16711606441) (lf 927828389891653660) (lf 16711606441) (lf 16711606441)) (node (lf 679963) (lf 9371900852629469298742) (lf 679963) (lf 679963)) (node (lf 3326221) (lf 801728704132038670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 936852087324147772) (lf 4765048839)) (node (lf 15637749927) (lf 83564762955792) (lf 15637749927) (lf 15637749927)) (node (lf 860289795624386718) (lf 7822194193255813709854) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500738633) (lf 116009618112550) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 94567463469188) (lf 3408249) (lf 7010609522600271380530) (lf 94567463469188)) (node (lf 130304007577765) (lf 100059853537296) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 900812289283194920) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927441) (lf 6494001586253917896712) (lf 16040927441) (lf 16040927441))) (node (node (lf 2080579607) (lf 107212584878104) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 7822194189957278826520) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 9150404811357684154414) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056379) (lf 1071944681640542220) (lf 2056379) (lf 2056379))) (node (node (lf 855771900802154638) (lf 107213926957100) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665754) (lf 94562295316508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1040479) (lf 9150512904345811009594) (lf 1040479) (lf 1040479)) (node (lf 3490073) (lf 792721505279934484) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209157) (lf 3539277) (lf 7674638258362913259556) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 102258473926672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 9150404802561591132190) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 950362887279837232) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198828687) (lf 3277185) (lf 8560172060188781084734) (lf 113811198828687)) (node (lf 26941189316623) (lf 113254932676624) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 6715398563727063498796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 7674647250169005228040) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573011789929414664) (lf 109962102112284) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094058533) (lf 837753098675372056) (lf 4094058533) (lf 4094058533)) (node (lf 1777815) (lf 1144009971320061998) (lf 1777815) (lf 1777815)) (node (lf 8523800687) (lf 7674611223571009454092) (lf 8523800687) (lf 8523800687))) (node (node (lf 95119098552453) (lf 107214598045750) (lf 95119098552453) (lf 95119098552453)) (node (lf 9224227824150619963546) (lf 837769590141796380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 1144027563506122816) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7010609506107596963860) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p32342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b9420d827f1dfe08dc0f7868f052e0cd41998ea91e1e01741cc8215100a201c3cb879b10b622ec3cc8829116a0014107802b0096014c0278e991e2e3ae40508475025a002a002c26b1e360944772864104fe3bfc11b86130c6a18ec31c8f1d1e2e3c8423a86fb0cca17d41b8870d0d3200142475157853a087477c81ef001e02b41078e990c6a0af478e441b843a106c128913e88d344e478b441b85ea087477c81ef04a209ac772830105fe3c7c754868f01660a5c16a86f684ff07bc13f8eb9009e11a410785fb220a04cc20d42818cf60a02234c27f1d7208dc10e81ef08d23bc4128826b10923b9489f8f1b072e0ed4320910510221c043cb8f211176185c33287411d9a06441e446858d0a1a1c2ea43b5853a08748bd8ef885f33bc477c913f05f20ed478748499de20a7411b821d22fa3be2234c27f1d7204cc02781ef08d2106c1bb446985a23c1414e8133009e08dc10e8ef903de0fbc1468f0f08d22124306802900ae09441358ee51e360bf4320821906b6236640288eb103d2126099804f03de441420dc3bd029d0fa6258802884ff08dc10e8ef904fe3bc41f4829d05a20b4c7828e99036e0e3c79082511dca23641f78f0f05fa11a41ad88210f36212420d48d98e023c1410e8ef903de0de41d28f0f08d2303a1f4c1ef11b217e42fd86391e420e3c78283e906fa007c14c48d983de083c007801111b20df4304829891b307bc107871100963a6410e8ef907de0fa47878f05036e11a45ef471180963a64007821d1df207bc15c82bd1e0a3c741f4917084ff087477c81ef230209fc37cc2a3054a3a6478e804b0c6a083a13fd159072e46041358f1b04f20874128913f03de09fc2fd86350c76080c8ab837b1e3a3c5c00f850701b63a6213fd1851e42185c10e8ef903de083c008804b00a60dec74c8f170df209fc2a888110f2e23643a18710a30b07bc31c8701041e00441bd518184f208dc10e829d04a209ac89f8f1b23023c7433d86150502460e40887971186446a8c0c29d043a3be417282e71e0a3a6413f88110f2e207c237835aa2ff11bc20d515984f208dc10e8ef922b20a748bec25104d63b9489f8f1b0c82085c403879b102645ee13f82811d3219ec1738f1ca2b309e411b821d1df207bc128826b1dca44fc78d8641042e201c3cd881304fe3a64025820f0c6a3c7433d82a5050109fe05182a304fd08768ac821ca2f3201c8bbc8ed1025459e12781ef063245dc10585f70bf2459a8bbc00d001e08c430082968f6f45bc3db517588f6014c31d849aa2e713cc28a51718d120a628b7c8eb1021459e1188017052d45660f782df05b60b741648f1d1e0a3a64778916722b23c5c31d8263041945b645787bca2d74554142516991b6217a8acc2dd1d3200e416f8f1d0a0e187c23a82db1e0a0b247789167014619ec0f5829d03de098c10685fb0c723c8435188c3118e1e5c3cf881110be0a1424783d107ae154477f91591d71459e051867b03d60a740f780110056014c0278f171d7211d430f8507036e034c3db87bb0f2e1e7c408885f050a123c1e883d70aa23bfc79091658e020df210ec26303de3b6478b91650412013c75c804b1d3200ac008800f08ea07bc2fc85fb0c2618bc31a86391e363c7479085070aa2123c42d885f0f2e1e7c40288b3118e0874778867b05621a8a10ec29705ea0c7c18e83191e3e3aa477286790c7e01740f485f5043a1bec1cb837b1dfd4596131915f83de081a76cc1ef00a618ec10547ff91b61ffa4f1c9e3070a3b648af820f04123be4135825113c23c6a8b1c69301720a628afd15f1d72098c10482070bf218e40078f2105320e241c78eff07d23c128b0c6390e020df4008820ea2bf013c1318206a2b304cc1be49e581660d1432d89e3041e17e431a8297066a1bc24f0d1591dca196c1a282410c820bd44f089e313ca0044015804b00a6013c74c91531e2e3ae430c915d1de20cd437a515d8146456c3cb88051022085c13f839706ce0f441bb8efea2b71edc42d80d30292123a8accee513c60d14682913f05fe0c047548f1f01661a3c14b51578c2618d478e867b05024556350881111d6230a8a9ce991d520434561515183d601741848218a29f1f248a6c8f30fdd452e3198770821315dc3f988e3113d041e0838017021145263808720a28f016c3208218a28b178c3c385cf0a49450e472914191ae21ba89fcee51df20bdc778513d8a8e16742c64edb848208e476d44d9815a0b3406b44cf89b2133c2c6513b8d220a5a3b4c7690ece1842277c1ab005113a6277857b09d144e623d855d0c6e127a345c68d0d16175289bc8ef112544d62ec8555037644ce44a88e30fcd44c620a8470a25f13cc2855013a026098c82248899e96098c7a847a98f522222896c5a50a721792895c75f051210741ff5129894e14aa893c7650f154496347829aa24717842cd815f039a0614890c7ef11e61f5a88fc73b08c923de3fb88b111ed44760d2840f07bd223634985d487f72174476888c87f30fec2e983f8a23719ec34f51198c7e19fc35d511782e606a40f04235867208d2357c5e1033e16c2353c6a70d5e184288ac1ad03b9444e211911186ce0e7a887c367080e0e4a2d8c42d2219159e2a085670b62155a886c1690391442e05580af0ba9442630585f9220f013c107510582660dea881c1e703f9) (ReplayFast.packedGroup 6 0x9fa77fc57b0afa451277cc0a506120a0a778c07104613aa60598ea88d4719e43514ee58be61a82766d10b01bd3ae60fa870106f5218645788609d530c7414b4ccf88361fea4f2c4a909d9278e0c883ce93c31e0435c48cd88ea154424648b983ea00641bd469f8cf21a7a42fc59f0b1921260388232908f195c2c6481380a244e2408c1b1035e00a23dcc8ed0f711ef640a880922a11eae3af84008f2b1e5400547a786060d6a3ccc79900151e8e05981008f3f1a442ea47978096083e0f7820e8e2311d43118551091d1be60f791068def061424fc7ab0fc10ed60f7863504190dc6036858c86db11ec24f42fd80e2163217cc69f06b608d4462420783de012c1718206801319ec0f580a30a0e002213fc06b046108d64768820843b08b411780170c020a6a102c639040707bc1044009a2aa0a0a002c1ef06e200141e88009046a0a74102820d00220874790820322ca0b541728eff1de20f5c782421d801207bc102820d009e3ae40258e990056004411a829d06b23c5c23a8371000a0f4410e862307120e3c77f8f0506ee0b4417282f91de23c7417e80a30a0e0a0c8b7915a840b08d414e800906e200140f7863504fe3bc41028e9905c63c141eb87111dfd081611a829d001218d413f8ef1043a3c7431c8f2105fa081430985f706b23c5c23a837103de00e405185070d42230c46387970f3e204442f8283091e0bd489f854f0aa208c475c801902ad08d6004821d1df207bc10482070c6a012c78e83b50469085e0f791608013002411b8371000a0f4410e8ef903de09441358ee51e36190410b8639041e0044015804b00a6013c8b28e991e2e3ae477f84750c320e04782836d1de244fc1518ea886db07bc1b8800507a218e4107801122ca3bfc0278eb900963a64029800f043a3be414c86891e3a0af44f1421784d63c6c0048371000a07bc79082171dfe1bdc7828711071e3bc437c8eb8842f09ac78d861704a23b943208009046e0dc4002821d03de0db41b383891d72013c10786350c763c7478b84750df23bc489f867b042e17d440388ed11691be6884804f06e200141e881ef053202b48ab86f88def00241b8800507a2107a004c371000a08740f7829d00123bc437b8eff04a209ac89f8f1b0e223c1417182e51d323c74051867b0c2a1e6e8c182828e230f441ea8f0f074a0de41bb870102663c841c78eb88def0024778829d06e200141b383d71e0a0b8c1728e991e3a028c33d8ef1046e0874128826b1dca44fc78d8641042e45e414144698f4e233220dc8eb10090dc60f48ee504a207ac77881ef06e209fc31a82d504110dc60f68eff03d63bc40f7829d0e22081a13fc203046a09fc7904005843a3be40f7800506e20a7410482070c6a012c78e83b5857a3a621b8c005043a3be40f783710c6a082410682e505ce0b54008804f1e0a3a647788eb9071e0e040db8f211dfe1c041bd82f9076a20443cb884722fd0dc600283591e2e11d40f78f1d04063c8430e82fd046a09fc7788371041a00ac025804f1d323ae4051850722b645bc1424371800a080c790823504fe3bc417e8f1d0c3a0d6478b821d03de17ec1b48e9905c63c141c1838f1dfe3ae488d910511860be43cb881107690da6051850722d50d660f780530c76083211ac2031e423c7410e8ef903de3b6410482071e2e17dc317800d0096013c78d8e991d72141c8a9838913c21bc477f83a704690bf61018f211e3a087477c81ef0cee19e433d8f1f1de209fc76c82071e2e003c02582971d320cd4283915284ff3c7410e8ef903de0b441698f051d320e0c1c78eff1d72013c099820d0bf618bc31d910506fa3c6c78b83a7074a0a242838ee504fe3c3a101cf1d043a3be40f786390412083400880150056012c029804f1d323c5c75c8507040619dc33c867b1e3e3bc41688f0507023bfc380916506f618441f78289074e191c7878ee51e3609fe12082fd199d080e78e861f0a0e11d431c821d0d42231c465879f0f46217c3de848f0a9e052406980a31de20b4478283811dfe45243a486f6800b080c002800985aa09ac10e86f6800b080c002826b1e3609447728641083609fc77f82371de221241da836910261e6c403821900120d6478e861506e10d661288ee504d63c6c32082370836080c77883b510261e6c403821900120004408879704fe3bfc0ff8005043a3be417282e71e0a3a641c083831d723c84234885b0c320d64247854f1d9a06440ac4359908e207c8bf8415018e0d62101c00504d63c6c1288ee50c82106c13f8eff046e07bc45c80110056012c0298203009e3a6478b8eb908ea18641c083891e0a3c844f28ef11d534574283876f1e3927963b789e39e2e3a6478e850713c522e6002826b1e3609447728641083609fc77f81ef041e184c31a863b0c723c7478b8f2108ea1bec1b88ef10df220a605680d690131e7c40446f983de083c31d8f170c6a3c7410e8ef91d32141c4f2915286e30a0433d8819042b17d43d388b8800b087477c81ef053a001437c8ef0800b0a741358f1b04a23b94320841b04fe3bfc11b821d1df207bc8ab80051e3e085410785f90c2618d431d863905323c7478b8f21057619e423a86fb1e0a17d41f388b51e1e1e6c1cc8807042d085613f8eff043a3be4025804f1d323ae415e82b907123c74782876f1e4100168ab829d04a2)) (q (ReplayFast.packedGroup 6 0x34442f281e10baa058c296851f01c613c45e38d310fc2177428b88591115157e9138b570ebe05042cd855f11ce47d44588d2d0fbe021c0c3455f8e4a277c8fa8d2d0cc61d14384870d0ee234cc35485470b3a158c2af8051093520d639287730e1247d43a286631a59084e9138b570b36108422a844d08a234dc6888d010e4a058c1098834a44f078c8ff52259976317a911c74f23a246d2910c5c50b6e06f290fccc310a148761ab834b157132ee2a38cbaa3db15042c981490e1a17642ab51e9818e14c409251e38cc6165c04284a30a66132a8ecc0c70385332e06381491e81331e39886690e9d331633686a90ddd33062c6874f0cde12ca248c4910abd32fe3978788997b1b343c54cbb8e36158a65cc84d2261311e2ca91ec906b0e8c41a88f30fae2f1e0a08180968b14ec894481d91ae2072552d121039127265e38cbf1976478c62389c9197a47a42138ccb0e761d643c3878908b232e4358819f0bc2476420291f50d96330466284a301e6072c3f787f511e6235c3f18887154a146c2ce85a90b6a331c5a281430379478e65f8cbb23d2332c8e2c73b238927264e48cbea3b32f1c90f8b45197e32ec8f18ccb0e761d6490e87890b3a116c66391d9188d487e2d4921d9976478c665873b0eb2486e2f2878724331b6c3ba521782ee48560d681e0a42706942079211828206f2907c0c7037548360a58028a4171c5c308520982921764386917ca32f17640a1815f230d332639d91a8939332ec4e48cc90f22465a8ecc15f033e2724664859b0bb2050c0c091870fae1f6438488f311de1fbc3f29191037a476465e5207a26e237a902c1a707bf0e7c1ef8837906e21064778840a40715042418552a40323cc41a51ff8b5217a28fec6d123f147ee251889d91e622742bb51f98e6a1ce430851f78b46158a8fac53f23e716942f2485790b2215a8f8c8f523df235c44351e78106061265dccbb139216a41e64cbb997632fc5e391e7188e1abc3fa88d7110e2a962f08aa4a3cf27248f381e3079947b60a18180a3d71c9c88851e993921e4466451e7978e27246648cbb0bd216a42ce8b45198e058c8f2c5d902861c348c351e3939233243c88cbea23b0d9c88e51e188aa44528efc54b0ba94776041817ea3b71a943ae8770a3af18bc10447f990b21fe28c1c7f3073e45ee47188389987238c3ed49cb8e621cb430849c99392272c6238bc7197e32ec35787f511ae221c8bd8ccb0bbe169c552c5e50a5a14f429f8aa51986331466084f301d6128c28a49cba3ae272639985a7230627244e5874f0cda19a42f286e50ef21dc43b4841ea3af45fc0f185a722f6332c8eb8cbaa3b310143af8772a3af2d140b1872b154a2f1c2ef85e50a7e14f466180dd1982027466291d5818e166404184a31c5606148e9c5770fae23cc44e517ba2f632fa8e8c54b0ec21c1a8e7c5470ac547360b49190a39721548b581caa393151c2af51c782660dda8e2c45b2351470e0d2840b037947060de91bfa2c21f628abc19f02be455c0e451bba24206028d5c15f232145ee8d58c47154a1cbc8bd88f3110246dc65c91bb237b1d643c351bb8e5e460c35886cb198a177407685a70e9e19bc6608533094614628dbc45d013f1b343c6409d813a003404f517b8e5e2a948d58c47236e460c42685a70e9e45ec21091a8a2f745ec23851b98eb21dca8bdc4050e5e460c4e489cb0cda45ec3b087870db21de28dbc34f236e32e422e878ca3571d648d551b58cda45ea8d5caa523562d140af872f23061e243c38421236a1fbc479884d236e1dcc2028470a3572a9439787590f121e1c21083c1197605a48d591b50fde23cc4268471236f0d3c3668cb8a36b17848c881cd197a03a40758cb9198a114c36a878ea3671b443698610a3631cbc8d85183a306332c39789c9139646c638987190eb2469a8d7c14322fb15048be51ad8e5e46a28d5c415178d46a63ac8788a34f1e1c8d2c6bf0d8a18428d1c1e30bd1462645887eb0379460e5e38cbf2312311c38d8cc7082a460a8c3c5950a82461a8d0d1850aad20f642c883ca33f22c442a519d8a8216540af814703021f5c3ec88f311de1fbc44981c90b72155a8cdc689052d23c647988f0a31332fc8bf871b198e1c245e3841523110a461488610a33308a41dd5197999646562279138a327129c27651918bc2109c0d381c8a31f031c0418e88a31b224c8c5c8ef10d522564718894a30710d48c15189829217642a081e3168a2a942ca8557112a238c3f381c3018e330a8c3c5570302461644988ef0fb1460e2ef85d90a821c240cf8149037a1f943f388ef11c61fc444a81c90ada155a8c0c89311de1fc28bfc5a70bd145f62ab889511c61f9c0de517b8e5e19a430887630d7e1e1a8b8c7130e3218428b5c8b10fed458647787e4a2bb1fbc479884ca2b3067c3579157837a45563f788f30fc5454e0b6911483fb00fc0fe51458b36061289fc08b100b201447587ac8cab195c32a858ca2731d9488dc73b0f113bc630b87430cc921260f886571091211e0f888470766163432b8ef0908f07c411783c70e62211a884c60b0c02019411851078092037a882c0ad01b13c862c484e69e3f18b426786748503079c1ec82ab05013c7634480ad05b20a6211ac2350ff9038605b85d481bb037400780e09e3719fc18880a505053c5e191864d04b6) (ReplayFast.packedGroup 6 0x8fc1d1522d8eb210b491651e58eb21e1c36d841f0ee93c8e4718839222534de0798f229a3f1d644efc45d1979276e33089db1a7e1e446a049db9392061c33088d3034a1794913852d0a7a1f4c2f08427249e1e445658d4f06ae23fe0758cb891a734a43c88d2a9193489c62a47df8fce330c0be46618fbe169c2f2852d23ca2d5c3a081871a3e06944ed89df139247d429e8d2d157e02746988d2f01ba166404385dd0bb6031c2798e2b0f2623fc46988c90cc2171c3a887531a6e1cbc8d887870dbe1d3a330c4f30946177445388a511de23cc435888310ea132c289850d0cc21a7a8f2c7df0b5e27242f29227248a315a88dc5af0eb21cbc8d887870e9e1b6420f87789a6b1d4c21d911c89df06a427747df939234d488d91e51a6e1d643ef8c57247f239c1e651e5830e34d488d8d1f034a177c3a98b57139247d46968087157e02748f2923f0a7a21a46988d2f01ba23cc2ed84f3018e229471585c6a3cb17942ce8d330bb2050c0be87d911de1f940dd80c71a5d46865e387d911de1f94909511ba44e315c69a91a1139132e60429256954b196c3a248e788b6446a443cd1110d122062a085548ac7031c0df4187830e071444088351392239c4408187038a47d4925857d0b1e167465c8aa50ebe4794443819f0bc244c4426884f11e623bc3f788930392158c0af8b5e954b1d7c55291e588421e245b18d551aa6057c8f24aa5910e067c2f09251154a46545b18d530e1a4672928c19f0bc216c40b487270fde1fcc47988e30fae224441c856307462d7c11f91449973061c0e288811972492a443c415110d32e62ce8881030e32e447352438bb248de0a19186997310d420a8791110f17845b08d51028217648ab488191ce061c443888119722722917cd41245647660428128997316a42f2819f0ebe14f48ec922f0ebe32e4210842d197e0f0468e522f959648dc8b951d98ebe0d5c90e922f159522064e488e7110e061c21a85a90bca14b40cf91f50a7a22048b98cb9833e178465c88f30fde1abc0e580eb0782345a8b9cac3082a47642ed917308e1220621a819f06ae2b045628ac3082a128c2ed84f323b206f43f188f31101476609c814919762b1a440c5e10fde220445281c90a2615c43be85c6a2e706f4729d161109d221e0c3819f11ce16a42f28e53110e07144e4853d01ba45cc5648d551a9a351c1ab9258a2e716a42f28187033e239c72988870b2e4762443c56d0bc210d40e487f511ae221c2b4852d0bc214f43c88ac91a9a351c07591729ca716a42f292510a5a061c47385e1139247d429e8e53159234fc6a68d4706ae03ac25184f3248647a2729c0dd23ea061c473819f038a2724729835724aa350469d8d3924b348cc07580c706ca041c796525586ae021492988f30fde1abc92a80eb24af478c093886d11c61f328ecd1f523b2350292acd4f232a345a929c08510d21f248f18129018e350a729c5e1038a27245658ac51582465491984a315760d9490e8ab9020e16c4393816901e6394c0845251830e239c4e484350bca067c2f0853d0f22493e5648d4d1a8e491e1ab80eb0396453c8f451cb86ae03ac791d1cb08e1239e0c381c50ebe272492387df1a6a20d60f2917e8fbf2d5c0af819f0bc207142cd8f230fae1f643ef88f311de22c43f787e511ce07242108b570b36492c2be859d0f1234cc69b85d9028620d4926c4050379492e0f285e8a493128c2655247830e27242d485e5248b2afc29685e123ea14f46968d311a5e021407584a309e6031c09092438a2a490668887c8a41f176c90751a18b52179455f852d0bc247d429e923f1a5a34c4697886901d6128c27988f3234148fe8fa853d1a5a478c69845638bb2158a91ec5a119752a962f08d1316a6021c0af8aa5030945f62ec917ca47705248be5239829206f291bc421197d48d68bd83a28f43002c45787a0a4671d7c917523182be06028fbc54723ed48be2298cbca45b10842188cbd19fd48ae5659229818e3522912cabb018e3452886c5e1088e44328ecd195078d3c8e0af8bc68ac715040a4870d0aad061e4e4818718ae158c2d385e5082a2a3c1ab8f230a5a47d462c8c5b010a466e2ed80c70252070c89cd1610f953c8e09c814924493ba68a087dc9a03176c8ec4563830e318462b89c90fa6079454785630bd5226645888988fa7318462b89c90b521794547856386ae14b48fa853d18b2317462d808523c6031c4388129041321643e941878ac645fc0f18187035a1d7c680844d242e05dc89c82089c6305f4717ccc30f9908264e485a70e66466c1ab80e30bca14b48fa853d013a157c06e81270f921f343e788f311c6235c44087db10a638bc1b286e30dd61ba4191874f0eea0eec38c840503ea08242388e310f022d8c76ec14102f938c67918edd047a3ba2717ce311c5e3a3c2ea858d018e13c425085151a85466e07185e51392298456585df0282466a8d0c8810a29466e29691f50a7a2b045628ac3010e128c279817d0a2a1f5c688c8f3110134062b1917f03c60f122b1d227079d157e040808516b1084e0f9919a830f084c69a917f03c62d5c4e48abf0102169c2f2875f0abe1dc41e287330dca1d3a0bec1870ada05f22afc7090e3634cc0a085410bb216548d08186842706b43af89c9244e2d5c2cd82130abe34dc3c4878b227215f42c585830d62))) (q (q (ReplayFast.packedGroup 6 0x238623a915a91b717748cf43698c3e0da246bc533197123562ec923a919f17848ab48c58bb246ba460c541226922de2f0919c916b18fc4f04009856200220fec62703f908760f9821c8d3f185434f48b383d23be2458c23f1db522be121914690b3078c5dc41cb8bc2072a10cc1e904310a0e0f58282850b07ac142428783d60a1a245c4750915123623a848c891f11d424745598a82156228ac5dd0a29155e2a085568aa715042a941cf8bc2073a0e3c5e1038d07362f081cc8f07177c3c1451b8bba146a28cc5dd0a31144e2ee85128a2f177428b484590b22112419c8591065227e458889e8fa322c43e847eb91621faa3cec8db0f391ec646d87b0914723b4451479991da1e6242ec8ed10b91ff647687fc915b23b4462487b91ae21ea40dc8d710351f3e46b87ce901f235c40747d591c61f5243bc8e311c120be471882e90cf23bc433487391de21da416c8ef1059212e4798872825f23cc097483f91e620fa27ac84b09e91e9642587a49157212c46a48a990962302431c84b10c5129645784a48f8f22bc3e347b3915e1eca2fac8eb0be91e564758794914f23ac46747c191d61f022fac8b30be9229645b85f4914722d42fa45c7915a171a450c8a90b8d227e45585c690e722942e34867914e171a2bbc8a10aed219645185768fab227c2bb44f590e613d2252c86509491e9643384a4825f1f54097400b8f4a002a3cec79d00151e6e157867b03d61e6a8f2c641043707a410d51e182d207262f081c88b6317842d84cbd8eb232f28e3c1f5238d1c4601e87109e3707ac78d4ea983e63aa213fc1f104fd452631c9148a2cb07d48b2513b83e644ea892c1f3224908360f7820c892f11ec24b449d88f61272383c54b0e0d04de2a68136841707bc105423383e208ca149c1f3052508c60f88230845f07c4117422d83e208b22b2c5470ac915862a3856089fb11fc27e449988f6126224dc47b093512ce23e84b2853707cc14d429583e60a5214cc1f305310a5e0f9829686fb07d41be437b83ea0dea1bbc1f506ed0de60fa8378a3af113490b51d18e6a474278ec1f31e393c5e0f88f16a2c707cc8b151678592459a8e5c17708ae07828e0c4a90b19467e0e385c30a29462e2d5866f0e9d45ce02080968923151c38f8490a2a71c7c38b91a4a2471a948fc511b8e5e46da729c4d30b1934ee2d5853f0bd921be43788d70fba05f2449c89311de1f640be487d916221f2691c4a3225e132465dd18b10ed2af68c684c693b7481c3a248ff82da4782464d1c102f921b60f191528fdf17840af81c88fcb17640a191c28fc307bc8eb47d38eba1d6c3084187830e169c3e9455591c621b20dac5410286470c8998554830f47d44e486610fa606d43ac81870fc21f94473924a8fcb061c3e981b5139219841e287e18eb21cbc3c386cd197e1f84205841f0fca1fbc1e0845e8fdf05b42c687750dba487473f47e58eb21cbc3c386cb0d8a11f4259801b22351f864ea89d7223506d68fa81b48fb711c490f81848abf1aa447f41b58cc2061c4e487e1036a102c2af8d4116c6021c04e80dd2456107c749455f8cc210a49258661081606944e487d3030e1794296809d0fb6107c3f291730abe3c04779845706c91f961ab921d14c22b0422b80871e011f6e20587e506ae157c238885110a6238c46b87db0f9e04a4063922516b634e40b1859903091f965308ac115862aec2cc80870bb6058c74d8185158e1f6465d88ef02721f948e141b58cc21f844e481871a562d5469085df010e1794296853d013a2af46928d2301ba0d5c2ed84f3018e38ac74781290dc61f243e687cf1d3e23cc47188d70f021df445287db10a6171c0be81b508e11f864e481870cc21f8420587ef0bca489c2968c63084e276a3f7c9c9030e19843e987e1081606942ef87530852489c2f2853d0782037423188c906ae11c442688f30fde34ec20f8f9a9a77031c91285b118b523265628abb151e2b0c2d885db09e61fc48ac88ef0272229c65d85c70a822b1a3fbc7f7233e11c23f0cd2b1192177c2f2819f086a14f455e8d25248e348a3e9c7d30b4a1f8269bd1c311a7394c23847e19392061c33087d311a61d642be87870d961b343c484210b1e16a42ce87e1034a102c8e58d371a76021c74d91231aa134ee69e8d3b18b217640a185dd22ad448e74d8c5f1a12352c07991229a6f2d445ae8b390696177469b47e18d962d546908d271a4a021c0a184a31a4605f429784830fc2132442c887091a7169446947ed90b21fb2469c5a911a616748f2879116c234fc8e68d50a3cb2d8c6a08d53239b021c74dc5d9028605f48df91c28fa747d43e9924b0fa63a6c8e5c759247d3a6e4e481870cc21f4c46985e5013a037474d8ac91a8e2d846aa83570102031c2148e8f1d2a0d9422b83cc9d3703743c88b631a822b2c91580870cc60d5c74d86eb1d1d276e5658357159611c442988d70f9e48ba47fc6a50c211f4e8fa87d29073031c6a347d38cc2061c4e487d31a42179491381a5081614f462c8ac11a76178421391ca8fa7276c330818713921794913853d0fa617840cf88391a522b246a68d47084e491a41cc19f0bc214b4331859723ca1c8c39d922d107223fc2d887ef11e62134929847108162af247fcd1711fe2aea41cc357157a2b1455d84a3239a05a43f787f311e6238c43488390996) (ReplayFast.packedGroup 6 0x4c00a91f88387176c06681c0837306e42dc81c2a6ab139413a84e6a6a71aa438f8770a6a3053c2b0534f898644ba9a6c04d269702a406c5349917e199a9a3c1f103de09da9a2c04f0ac94d0e02780530ac14d068d4878b0d7e47e21d0c1e903da0e8299fc7f523de1fcc2f080eb09461f5499ec5bd0a294a363f880c70bb64a3299dc59b03014ce68e49339239d1c1635387748e070de438287030f114ce6028814ea66f003406c533581da3f32999c0c70a6a0482998c4f900514cbe29585290b124cb62e881e0a6571d7c2ea53298eb21dd48ad87728d0f1a1c27e5327809201342b0525b8d6e128c279925b0f05456e3ac912322b54c968fc878ca5ef012c97b5323815204128fec78923fa1e2a990c5fb06f14c2633388a9100541368269309070a0e04808504d9fc241341c5900e82e706a40b981dca63f199c045931d8f6622fa98dc4f30a2d4c6606384831e854c1e3af928f8d5a1dd241dd30710764a3a98bc28907f14c563af83fca4a746a43ac87351a5f1dcc697877482eb05d492953138b26165c5cb53118e4e1c9460651fb8bba47ea3a1c5550e86131a4edc59313b6155a91bc5d902c648da987c19f0fdd4c362cd808324cd4c1e0b49306a2d713f42ea483ba2d620ea985c0f325b34b640e753099fc60dfc7ec5307887247aa44cc55711320e4a3ddc7ff0f754c0e35682f2a6034c049829303215a0afc7ba5305853e0ad41598f78a6070a9c1548f88a60323a483e8f65055a41ba474c8e91ec60ae483852ff853e0adc15990c2a3770a9c15590d491d30a8c1508f6691bb180c39044bb809e12de31c820e8307150425b8891113644dc44e849f11be060c25d8744907b1ab4175456782be46ec3f7455980a20db225cc83d10c912de2a085670ab212e40c187d7093e227447484b6897312e4261889d11ba1d1297ec5d70aad4bee32586490b194be631c8720a5ef18d4173820ea5eb058c0c052f389062202978c53d0bd50b6616c82129133226441852ef82c620de1b3843b0e5634d441b839ea2ef45dc4104f279e4e3a8408b8fbca5a74b4c27252eda2c206fa975c8930aad4ba635886eea5cb057c9728bde82b302040be415382b200440a952e7a29a4432972cedb0fe516ae2d5866f09c94b8e0078098a5c3212c3f152598b22496296fc04b01ad0856059802880ef085403b800aa5bb1ba42f252db8a7a1b3c37a52d9a4f2146296bc0ad052d4b5690087d6a5a7011c1b652d188fe175225bc4b70e894b3e0428126a43b1b2c2924d33888603a40e64d31887a072a697c6310e411b4e07586d30a2d34b6075812098af03ac0e34bdf834e487255fc86310050d6e1ad85a90bd20d6c2d481e3157e315c5ef819f1a5e176c06391f51a5a14d469992070a7a34c427984a301d61454441916110e606ec944912e9a670d6c55f8d2f23ea34b45ef80c703c6315c0cf8d332593164496452cda39e47243b8814d25554b2e3938744a593120c0a488c0a287450c3a252c78f0e1e243588421256e1462886c19f22194b1668885148393067c0e452c389661632960c0eb11454afe0068102a57b175c89792570aa54aee2418f56a573212c43a52b791161fe40e552b58fc645346889291a522071a959d14d03954ac603684b2a55f0f0c0c352ad8c6e125a955c6a90935161e2c384eca553170428651238d52448a953c4f310954a960268498a54718dc24e52a181d6072a94fc4a322ad4a760f0929b81f203f401452998eb24a5e3978786a52b1a5c3b8470786ea1c1a949c63b06d94a462b98514a51f10e40d391e08da7170c0e346d18da61b448b8528da2c206ea945c75f0ee94a1e240850aa43b11043f74e99809a126a5abccc311b5276625180eb13b2236a4eed21d0aad27662aa84ca8cc316942f4435b957e198411b8b5713ba276474c852d250e34b4041859917be14f46978d31018e176c6918487028205f43ec87dd22c21f3c0dd81a106b54a2624081390ac149be93784c8a50f14fc74c435b824204a407380e501da0d6c3d08824a50b1434941c87b0fd14a060308098a4ff115493d527d813200640a7527b8eca1e2293cd1ef0fe9461e0a391869d332afc5ab91f5240e34cc6978bdf01ba050c0638e989f5b170c2854f45851e0ffa74ccd331a5e2afc5ab8d2d010614d42418e991e8a3eb40218498a4ef13dc360852487ef0fdc2ea527580860262939c01f029d46368c6855291b71fcc44288daa4e31e543fd526f8ae60612936c5a1247a1c6c09c91c902fe1204935c5730991148e345852309f949a666387d30ee5499e0b181849147128c28a46658cca228c45e5265808e1262931c0a901bd49862d385e4a4bf15ec2f2525d82be067c0e3525ba3e2144a92cc4831102142492bc87b112d2af62eb8483157a220292ac59d0bd132ee2638cbb0a11494e0b98028a4a3076c0d68460a49f18dc24d52478b4e17b2922c4f30a2948fe2e18514a477186c881522f8eb21e2a89ac5db028644d2916c8cb0d3d22963d088a4a45718b424d521da30a05fa90bc21f0681481e2ce85e4a35f014c8cfc63b041d467636591bca2b7454c3c3515789e6144a8a3c051093544d624188811136127c6234ef982c6311a76dccc3188d32e634b86ee91e718b424b48ef894e1392330c66117bd23b602180470ac123ae033858c91c714242898d1110e9)) (q (ReplayFast.packedGroup 6 0x1a4c27e54718a6244baa37c34f024951b62988514a58314d427992c0a8d716748e754698b4a129c29c84e6a8cf14d409454658f92049aa31c7c90249518609c8528a8bf16749939434a89f1f4ca2752d38a72129c2d292d32325517639d84590f1d516e8a781249dff1b2c29e92f11dfe1792a2cc73b0f0d515e27993f08443088413b54138eb2504c9f954558e3e473aa29c44b068151463ac928ea89f1dd43b987170d4d51368f78896a89713cc688884b0ade455aa24c0870309511e025941aa88b195411954438c0a183439f93fe81b7003406d544180c204025a5cb4b010a29ba949c053252550fe36d878691431f54450543d9dbe125a717ce2f024d50ee027820c87c707ac0f683e2a873013ca0f413382660df2a1bc22d045e01bc32a54358b3a50ce8e7924f0a5150c626b88ed093550be05c829aa85b1a2414c522b83de07cc17444d589aa48aaa15c0eb0a2950a67178120a84f018404b54259756120c5cd54238e761e32a10c6890529507e31a820ea83b0a341ff541b8c720832a0cc1f90729505e8a687a4a6e71d643ba534985d61d749b944a5894a4d223f7c43d0fdd50563ba86972551504e89187748ab318cc2ac541184b2503e032809aa81b03a40e5540b91da066a9d3c42d084e3662982d3a7260a323a8c9c5a50a72464aa04c4f301d6071ca03d2790a294aa62db92a8a28b0df41dd5121884e057c3f791212289501622c8cc8a807420c69990b6a8031c9c3928da2a17342e486590e907ae43aa85cd40121860f4c85c540187b20f5487053ff88fa15242c6483390664bf27cbcf970aa23cea9fec5f90c0219d29fdc16b026d01ce0b78072a7f34d5c10186390ee14fde2558072a60b109c98253f589da139c316836ca7e71d643668786a7e315042eb8866932326344c88028a31b25d44b9802881234634263408f811e0004048409382de024c0cd511588a244529d2c7590f1247f42be914aa6e31cec39a837a8bcf169429c85e6a6d710a42118c0c957b051c55e52f38bae4bca982c4230852320246cc24111b1158e2ed8562978f058c5e34abd8b222af2115c1f1045546ee21793a48b1315ec2c44d33853e46ea474d30511d11e960b48d32825f151409744f588f213d223bc4770f49129623b84a487bb18dc1ee5331815a4dc28c4c04523114c4e2cd931283fb079c0fe45298b3a1582248c59f092112be2958529095e4cc242fc54710bd42062ea8523816a148a471c4f311c5076e0d681daa0db16748e44ee7819a24a2767c5d30ee922c67679081116241b41228ee69eff4dac7bf53ef83ee4d7c1609368a7db0fc42ea41c18fda07029f3d37305d53d0e0638f42a5431cec9f3521d88824a82850c47f08fa4872840cecf1df6420411d90a08b5711ec23e85aaa7d7099c9e953e98b5e152423e873327cf05c42c653e3882a4f8a9f2c47b26f94f8e0a485d922b14f8646987e494b7289c2418a2e91df293c520848314b514ee29d88ee8b8b1ac432d86ee8abb03140638c5a87bb157424e43db87ba17141ed48c58b2a2312562d3e11a0e03a456253e181e603ac55c538781661a3c9c353df8ca61bd29eec63306d94f6e36486c30c2122be326824f0c5e082c006823085b302b416c41e983d222ba9ecc065012d4f5e3738774a7ab02b414953d38c5e012c10553d1864e041a9e7c3ab279b193411753cb8c5619d23f7c1a70fdd4f26317826d278f011410553b984c24ee29e2c5071a714f0e270809a845718141158028a783193411953bf80ca018419e53bd9546109c57c53a1a742326a9ddc4411b19002630f8008a77319340328232a76f155492453b580d608b29d9c4491b954ec66b680eb15a144662889118a75f019411853ad80ca08b29d5c64d04614ea60858059011123de47b8782a74f10d4217842918e51eee3dd80cea74b111c21d8c82a747016c9cb53a18872372a9cfc65304614e7602d821aa73718fc333539980ba0c549cbc643043144960599124a72b199c454880ca7270184081439d8ca609fa1cdc39d0aea0e6a9c8c0b3065a0a5a9c7c03122050b3e34482cf1d514e3631f861b26124e2e01b9102a713135c8ba51778cfe0bec1ae91770505236602e88d8a70f0cd414b48d98c820bfc1ae88d904313b962f78ee4a70b218c3da5383948e2914014538181fe475a9bfc04126954df62d0871b23914dee36384ad0a494de626e862d008e1272696c5311a594dde2ab9133241d16262c484d3033518a631486310e9d4dd67c4907d058643529b9c295053602b4179537185a64b7a833c0130042035a76fc6330c6e1de2767cedf048e09041258ece9dbf419c124823d1dbd419e8338ed2a6df4dbc860908d053e434a9b7d36f05420acc83b536fa1020a9c85a536da6da42347d082b521a54db69b68f9105663db29b6c2bf057242029b5d36b21160aa47cf536b855a0a9c7b54f7fa17e3dfc15f9074a6bf4dac9af8f7905563d9a9afc2b126bd4dae7d1908f0552430a9b4d369055a0afc83c53699f060a9c7b740b183a202c40805225a44a2f6a9b3c40f11a94d960638128a6c7422c7cf82b521a14d8606680c515c54d7e1619070a6bb012c8af52eda5da1fc28a5c71f229647229adc1a511a920ce44d88330729419e1219066a31309948af483187264624418535982822322904c59324114d5e31a82028b73) (q (ReplayFast.packedGroup 6 0x2b527f8c017001e026a1c6c3af0e8e09d41e3438b9fe20e2c7fd838d06fe3ff27f8cff11fea424c1c490849feb0e041c790869fe33fc47f983831fe93fee1c58ffb070e401a1c5c39107160e148715369802e003c04b535fa6be4da416282af1ec5556e1d993b889b3010426c44e38332138c04e5559814a3c6caabc0f70f8e205aaaac80d1032554e10c8007050555462e981e0aa9f03cc0b481ccaa9b18b433a51e78b32479aa31c0eb0da6518a449c89325e5552e688914d033e5352941c5db28d641b409c8481250606e2aa4c6371d31551e00c801f020907060e0889aaa8b04c40d9554381660a6aaa0c455035a49ec893858b270e07829c2c6190986023c9c2848aaa7f4bec2d18720aa7b02cc149553b8a9a151c0ab540b8b460534a055539834e05a421c81cea4174d4c9058770aa6f0164016810b011554d61379533832a025aa98d1ed0292226ca7cc7ed03714dd69ba94f8a7f715b42b984ca835302a404b8029288206a49fd552f8d220a62a96c6cb253154ae02295298c5e0832a93c05d05fe08629bad52726ea0acc15a8fa2a6eb549c7c982bf26e9549e16082c3056e3e22a7cd52729f23d941629374a9f30aeca7c5527a1063dbc15c908eaa4b1954961552388960f22a90c72b0745547e3488294aa3b0d7c9ed86eeaa37050446755199a224534948551189e614c40768517284b49048f45251a84a2e82470c1e302da494447051e58b7e073a084c109039d23860b681e303bd0f663b2878685a30044006837b0c0608ca05fc053208a11d40258f51008a3b140278fdf005600340f68389025a0e0482590410c7202fc81880a305a2080c14e82e5209219ec470916f0f2a0a1402c805b07b23ef480f904307330eaca8842d180963d440278fdf070241041c4904b0c7202fc81880a300a641140228ec5005608dc13582512a32411c80f87ad10b6130c30c805b011a051c24640bf809e3f7c09681ed00a641140258f51008a3b14015800f05a2080c11b826b04a2411c80f84c30c32190402d80bf23ca08641cc82f520860f9c14940bf88ea201c405885d0f321ecc24580bf0115479611b826b23ca411aa8cc053208a11d40228ec5009e3f7c01581ed025a1e54128805b203d238630f850711c1545e01686150a0e5456261848aaa270b54a0f5511866e0944116550f8292106479f5367834a4d9aa86c59b1a0a2ae42f491f50b3a340c9788d090906341c2eb80832a17348c0638bd8aa131ac42a946938d260a5aa83c1430acd54160a188cea9cb069c21381caa74f0f044fe4de19bc211042138dfe9bc3371421a8de08da734448a686d2a59f0d5c967431781d20c5a982d3a72609148e2e88522835f06bca7252f38b224bca049c5ad012550be349942e9983331c66041838b32060a9bbc5d926ed238601c88e0a67f14cc99f525b8a5e496a89ac595226927762ca89dc9a4714bc691436983d60da2a81c0eb01d2360aa80c42d0862357aa55c0eb2956145aa7fc42d29fb10c456654fb8d9a4a5aa7cc2bd1ecd2ace559808319d93f3e0418cf09e633cc408b8fcea9ef2ad40418ceea9eb15342a5837aa9e71cbc3a78671078953c6688914d01d648fe0e681cb0ae648faa46c73b08b252fca4654ef8c9e1cfaa37c0e928dd10f621e8d8ca9db0d3409352d18a924b42a75c355024953a62fe860d0e41539e2a58720a9cb0dcc9fd54e38d2e0d8437754e186aa0d5c4e454df84520d02a6ec85d11791b4e07586d30ae61462698c1a71a61536e22991fca9b31c34a424317887a0c5aa6bc83b0f0e1cec56f51df8c221da48ef54d589e64a460759290862f0d2413d83169a6303a469844ad895a1632a69c443033e4782a68c40f1b8945ae0d9916aa34b1d649a9915323a246927a2c8111e8a00a28ccc44b2331155e0a18556a99f004c012814ea6831d649a99340a99b1044a4e45018a024fc2a65d1cf0aca167c8ba54c981c6485aa29c21f28a54c5e20e931687bb01441ee48b78e1a22daa4dc42d2935531e455880ca98b013c8af52958e124a52a61c42d086a3032a60c169085a0732249c5ad029a124aa5fc1f503e20eeaa5ec2bb0a1952ee356841ea74f10d49d354b9833e05042b347078e2e1c1aa5bc23f2745089611293f6a96b051c62154b383ea07cc1fc436d9dbe0db2a58c417293952be251852f09913ba67749248a95b01240a854ab91161fe40e354a9a37e48c2a53c5430a8a529624388a49ae710f46b9528789e64a1aa51c0610051528606384831181527e2da81bea93b176c06681bea8b7516c0e5549b8862355a44fc89f108548760d3921ca93303140df5497985a14bc61d5495980614bc6035493886210b45f6410180d604022a9c4830aa6523aa48d32701b1124e24988ed264e4d0c02a548f8a5e4a7aa46d1b328b94a0e27992830a15234642e88d0a9171b34a2e52b3a5662132345c5d50d1613f2a30c48128c14ad607584f3256a06faa44cbc906ae29ea3d4c7a910a945f62c9870d22f9521e06392850ac545f60cf8149082a45f2a26c4a328ed4eee22393ba8aa751342a954858906154aa36c4f328d9154e2c985d70aa5520e225821f06c20d028e0c73d238151de07584f328ed52063198496a8ff1d64a3ed3f308be1e22a3dc53d240d51e607992c6a56f069c21380eb256e4b02a3bc1cd24f251b2a3ac3ff28e7) (ReplayFast.packedGroup 6 0x3bfc58b84a3030a2a7c0b485e10b2e1c9c1e586a30b8616f408446a3a3ea2c2477f8b170946061454f85150a5a05142f543cb8bc2221444587d50ff247920c2c185163a1e4458f875907962bd4350c1ad08aa49ec3c5858b0b06420490a43cb87962b9c0c28b1d0f222c7c68f8ad70856489c5378163151247d498991eb25aa2f1a310c45122550f2e0c28b1d0f22471458f4185830a2bd49138a8914de10548bf8621162210741e58ac6830b0f449138a89081629bc3108b11030a107a34ec45b2359192693087590e5e50fc8d8877087af10ac238915d2a9d061654486ad0a062bd40d28185162e14f477f926107ad140e3af841d0ee9061627991f5161217743568a890bb629bc2cc8153028210540de88c9030a1f8c3f381b71a22212c43b8cc306c6523c3a881810d621dc42ba86ef0e12196c33887451639061620a81410ae2468472c841d15e9051654491f5161224b449881c50bc2067c0f285a90bca2c44296853d162e13cc20a8035028a2b1c94794510ea21d7c58f8af5086a1e440958b1d1d020f0423140359512105458884f323ea2c2425185db033e24b44988185158e10743568af5084e192409585710a8a07243f887f522c221048f781bf23860f84a478515006a03042814649926624bc3a887530ee22c7c8d88b1d10762b9ca02873b28f22b5a095c42709e6176c0cf85e11096171c43387e30ff2211444181bf238653948c883e1291e00d4060812b0a0703c478d87a1102d061658884f323ea2c242518a890bb6067c2f0829d019a52c406e841f0fc61fb48a68d110d5e523c28a8ae701e6465456b8b1f089610d4724877d0b8d051614e80cd0a060374721407ba3ea2c24537859902be24cc4968931125e069c21391910fe61fd4661917b23de192458e92610a5a14f45888b17291e128c2798567030a14540a2813b036e021c03d80f301de2b5c3d0941310162c7c9d19521077e2b9a324c15f232245344268427126624bc3c88471163e5144a098ac7068e2b5a310d26116222a242ed853d162e13cc2ee817b0c422b1c94787510ebe054c57a81412426069472c92e08c432a24588817b053a033406e815302823cfa281c0cd0bb652743f187e9109621ec3a89414879705ec54480cd07961f9c6618b010a0607922c4c5a70e5e1d3a281c14102fa05ec8fa8b09036e16645e38ae7238a0efc1ebcb1f07ab1e4458e43cb880a0e1e0a081b8861b1fdc8f0428591da50d2140c147112509363de88b284670cb4326827e836f06dc559808701022c220dbcb4b172d02fe316849c8127140c260848a80e33fd41268093017e01c40db830d04660a1432687490e9a0a041c89059074e01ba142c285201e0e9c1e34285846619341c883cf078e05c41d390590c560a1433a430d836e40841868749205e02fc1c89008861b02fc8048e5f061a0f3c1e38171072240bc31587012a7e19d21c2c5a90bd90c361e783c702e20a162d685890b190a0603783a7201d08ce73183a729e906de05f8fd91fc23f6c1d38233050101c67fa824d012602fc0db8fd91fb601c4140c6e71fd501c678b8fb71caa19341688621050208c403280711d561634018874d0dd63c7c7f48fe70982044c281848b22d2223c18686e11fd90a0611983ab1fca188472a864d05a20bd418c83251fba3fb41558281103211a41428749070e3fba142ce550dd63c7c7f48fe70a061a8a119cf171f6e19349dc822f27823aac17a8319064a015c7ee8fed0dd60aac7f481130a2255620dbcff5049a024c05f81b704660a14326862b0cc219d2186c5110a6d0b462bf83b100dd0a163a48233870a0e2480d41b781263fd412680bf070a4022069c1710b5a470205fc0d3036e3f6c1c080be836f18bc0db80bf1fc20e9c168820c836f459c06981b71fba0f5c78b8fb7014a1b9c7f586e10dd619ec1578fed1fd20a1418885110f3620642f788ab0d7506de1c080d38c5e06dc0699022836f0b6c10140d38c9a3c5c8b386e101a622bc117823105ba0b6c0328f531f8240d48318ec702164f3ca11905b061a1e0456d40d38c5e0d7c10140bf8c5e02fc3a4820305b60b7c3bc40bf878e18bc05f9021074a40941068359040600ac0259027053a0b2416d82df1e9a4074811902b036e141c051867b07aa034c3db8284817f18bc3268f170dce459c1d883ab074e19d4819904f1cc63efc82a84b50dc21bac186867b1e3e415c82990510f021444281803d0c3e1af4468848a81273fd480f809304660e9c05f903e846719343178233001a083205fc62f017e0832049cfdf201a024c3a4864880df2124119806f0b19024e7ef900d203e3fd404983a7070a40fa049cfdf0c9a08cc1e580930cea18ac324c391209509367fa857d0b161d1c12683b32ab6066c1e5424d8e8e162c2be8ff5049a066c1e744d98982140c24584bd90c2232c34e424d9fea407c7ed86a10dc23fd43248747203e1b9c815902d0cf20e3481282f509ba409c01e861f00ea1c8c32d86eb06be40a49e485030f02402426c86a31392230c463824d114e45a440786bd09161c444728533097a1d1456444d985860aac7a684d920391a867ed86a10dc240b2350c7470c92137481386e72056187c01e83650dce1bac14e902b205219e428186a1118e45a42458711096a4f2c8174ff584e2097c80f44dd89ba553256ac1150a22))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c87186f90c5e18ec81c9037212644ae01984c3091a153c0ab801f220d438e838900b071a3b0c7ee802f22ea40da017c29d20e2402c34b904920a2012c25b903d0c3a00bc849c861117e134a843c62f0f2d134e11b825104d6407481c86410986199a017c02f053a41c480586972092414402584b7207a187446684c304d640e21c6d071201609a41a1c29d008a457a0c6c6e10685018e031818d012d01c637084d300e216341088343871a0d0a06bc0411fe2035a842c2710e920f3a766c76d1d9941c615582c320b23d3a832c29d040a18e43cb906504c641223dac8630f6a0232832c26320a140d681a8f531e9e0abc7ae5063a01640641579010a0b709bc0c983cea0ab011c955504b8a0a04645835045a08a03240668a5ea08b29ac0628b2ea07f141c2a88b9ca06340c406280c9186d40ee1318ed8a06b40d481d82ad20c140d616282b1206940c658980cd15153f7e82c905520623d44154900d055a41043b7829d0c6a1be47ef941f209640fc02990450aa2188406280c91869416614e80dca0ab0a7482480dd20a1412682482bd056240c2824d03b05464122828cf511eba0a947a74cab987235fc655819f20a22e842d485e523ea415458a852d0a7a382c70d859701d6128c82b8d490d5a140c6ed842729ca53c43fa884d10d21f8c8f791e30a2a146467b85b50d620d8c0df86ef0cb6492408b9130a0af03ac0cf80c506aa04943e487cb2a324584a4f5055882e4152828cd7f195605ec8be8e1f0b3a492c6bfcb151afe35249138ba11872050420a80c503721f9c66190509aff489c5d08c39028210542cd90571afe05146ed81a5162a47d4356835f1c16020c0be8e9b11921f5c3ee8e1f0b6a34448a0947b240e386c29684a30a2617149245057a0ae109458e8ddaa0af2c549138ba11872050482b8d7f23ea382c041817d0fb2458482c905b08de046c0dc505b974247d470580831872416423783551a9205146ed87e51c3e51ec70d84a3070e04340a0817d23861f5c2da92c4a0b32e84705808318723b746ed814508a2352406e80c51d2a3e2c137809c9dbb102c238885119863b7282bd227174230e41a7905710a2330c0a09051a0a205f282bcc39204611c482acd49080a102c9838ddaa0a3020c8285053a43e11c2828d1f51c15342621381a71a11413e1918100957f220c3f8923e80fb189c2468abf03f901de03e8076a01f403c979503f80a64d12467c5d90286109c20588cea05f020c2998120a05b05d42c64ab982d21cac2238ab8a057128c2998518a0531cbc9115027841204920d4c061008206a2812c45110d935661a48d58a047105c1a38470a043050c440501ba47a1c6c9be877100a24aaa807c891200f3444a474ffd8e5e49ea1fbc3f507ed155e2ec85569ff705047fac7df03713fbe0a1859526ed34b6063954b0f9234b27f6c79510b6123a7f5c04101323fa600b80d8837717640a181ba9fcb10743b94fe1a27206e27edc5db018e51c27ecc5df0bb215040d287e50ea64b827e0c0831d352c4638d8b109f7f45340e44fb7896a120c29a8f59254a419278fc53129a93b6e1a991d89d8f03a4755c4490395398e46981be9a6734cc8a7946e9cbf067c063853125693966aa587e29cab1b4494c4d59818a04a2699c43128193436238915d235534260a385669a0f1ea428b468d8d1a13f23e8c7d110a93416316874e9a073b6c3f34c51887e1adc3a9878297b318e4a1d4b518c325452459c6430cfe0c2caa945f3883645bc8a885f311652d2e21a815f28ed2c7e27994250a292c763568502962f11548d64b11a4aa0644a354b09a5360cc40b94b018286021c4494af5a3f24fca573d1630d12038414c409f8842027c93d88ea815702ac06c4ad7885a109c6cb4ac783ea07cc2014ab9a67e073a559c0b502092a7e7a8810b1d8923ae54f88eb18e6109463248eb884610ac633416f82de23aa54fc42729352a26158906e94df07c40f9833c9267358c63484391ab123b64998b5114de34344768bd903c631440cf8ab90b521d642f2852d0a7e14f46828d031a0e2b1425192c728121cec0b48cfe94df0d6c5ec8791255e342a499c93317b127762cc92f492670d6c55c91f51a06020c0a0841502fa1f648b081b9018e3412498c4a30bba16642a081430bb227740bf87090fae1f7444e91410e46492432d874e925f058c5e38141082a1f5c3ec889d22c216fc2d981bc925b020c89048ed9a0a47fc5a892550cc2342468185950bae120c4768d0b248e2ae429e80832a16341a476d1ff2a1a2d42468c8d125fe34cc85648d1a0fa423c1529070918f16540cf95069187099c3f048af80522044a0e488f894614cc07592d8908f176491c484583c60e12420c1d927a1203e12f93c0832f065c0c5858c8f7b064c3de47f785b646223dec04304de509a3dbd4370762211a0edc16d03c6076a3cdc4a30b36219424f91e68e031064a4e46bd8086055a310c035160116f612d93aa8a37450c92443d589464c2a0c2d1230dba46f20a2c1ad0c4101ee3f887f510ce47bc2b7851a806b0f5458f85bd1512102c0c28a9f23ea051477f8b0923fe2c4458b852f006a01ea351c21f067916f657a810982122c7c1eac5bd22fe0f522dec185028a2a7a084c185153e24cc49791951dfe48cc5738b1715ae53fc07981090c922c72084d1f51612) (ReplayFast.packedGroup 6 0x159a45bc59b08421c3445b89a118c61134695936717d52686227845b18aa4d9c5d8492f86b62d844978d5123ea34fc1ad842117d210542ec951b18c211346948fc1159124be903913d094214b44978d5523ea14f469f8d4d1592020c35b80ed0a320d3c9208126925f1284296844f08b61d648de8d2918c214740d394791a990f7e2b583de919b14fc903489f869e2226076885d89462c7a3fbc08323ce0d3c0768e2e8f532aec68a8d13069e523c3cac7a908e11ca61a780ed163d1be60b18599234116e68f3834f20a50dbe1ad83c3027a0dbc93085b916c62c94530834f0a7a2d740c08b5a8b7325344a5864886df0efc09e82f508420dbc3bd84610ebe16e453c91f520362f845f18673892219cc5f345b986b6050420a85b90da32aec68a91f52036344c68c86738106224a2dcd26102c616e4238834f158647d480d85f5958244d431045b98e562134427885111e24584661922103724bd43c185990d6e123406391f515810dbe09e835b078610842dc836f17d62b2c20a834f08e2213c2ddd161245206e22dcc5a724c21d64397943f0eea492c22a841e8aef215c2384491828e05045f343d5833e0f520e9c34f03031adca88413d827a0efc1e1926111da06040e9835b24c212448fa853d1a262aec68a8d170946020c5a58c5308a2343c5ed8407034a05042ed88c889230d6c930872b02c612448fa853d09b22f7453c8be122264b548f344d982c61cac2ef88371a4a3484269c599094b128c497449188a220d2246c53d1a85074e2108b5323ea14f45ac8a6116b62d7425184f303a6114459c838d82d251da0e9cb530bbe2d543a98b25034a20dc69a85db0ae2227a0c0c38d0302252c4a681d316c50e364e98d1d13a2074e229848c83030d6c21081d30302117494c8453092212944eb89d50da20e32252c1a71a12159c09c8141247a2f9a248c9a11346123672a838d883e46e20c0c16306b610841b781810fae1f648a6883f22c20e34695840717d6488488e438d8842114463181c917d5074e0b1917f0b4e498421085690b32165419089ed13d635046a984910ce614e42a3871b1a922b2c6a7874f28ee1cc43968c630fa618440e986850ee10dbe09c8147247a354a190c6cd253104f609e88ec831b15f4925413d86b606343c891f51a7e0c84630813d0b5217945f48ac90a7a351c20a83258bb6397c6a6413daa462d84694859902be46ac68487f31aa2330c09e92068643115c91383c8831b0634a9183c908ae11646aa8b6318c634ac89091f51a82020c565418d877a489c8ff8191031a086e68e8beb18c62b2c9f186af1aa61fd4a3d91f523de353c6a092c11a9106362d4875908a6107c8dc87750c621a948fa93f30e6a16e4a198720827b14fc56491e71a7d04be05283110a22555c1434071864a4e7a017c071005e0ac415282af20e21a5c14e812f20c6417481d9040825f0dbc0978f5711123b62097c797040e18ec80940d78b1a0ecca2240938c7e199c45d841b061607a2038c02f05620a94838829d0436024c03880d7025e3d448439046825f098c46182071eb5035e019861f0cf6403480b86eb09b24052038c093043600bc15882a520e20a740978e5d201a3d2c760901704de010403184e306ca04f4038809d013601940c6816e80e319bc82d80708127086c01782b1054a41c414e8093096a130c06b812f825e081c8af80451d1104be131812e81af40347a58ec104de035a13ec5a32391024e10d802f05620a94838809304fa40341038f5084fb024c10d827d040e00bc10d809304fa0c2417a861f056219ec34b829d20ca457c3fb8f61009e3a2479a803d10b6106c45381e91e9a0c841928f55116a3d7a184c29d06c909f6838802f056241647a54093805e41c4049803304fa0c241378ec08613098c13ec2a5201a04be1348ec4812700bc1529071012619041c6826320e2024c320827c812700bc1529071025e024c184838da01a094480f430984c641c4097809304fb095c804412f846e04bc01782b120e20a748a8827d0612093c1b7c0dd1e950c2606e8f4c84fb00bc1528fde825f187c9ca4093846e024c1c6802f05620a94838829d025e0dbc14e900d1ea23ef40229262812708dc01782b10cf60a940f59071053a09f4184830b012604bc7ef836f84ca3d2c7dd813d8082498a097c29d1d823a24750804b24c5024e30f847500b6134c45d88bd117e106c2fa879510ba1ecc9ce854301262d44246808d0116058c1b7872909fe165409e81250f921f3c688812f0a2e16ec252857689a7187c333421b805e0a9415790710d2e418c820826304350e3632084c30c3e4e540f4421b8d2e41c4831903500960a748af402f9e9e40dc30f838d20e2402c34b829d20ca086c134826304d63b0c8249039005e414437c84d2843740f430f84b522be080c008804f008a17ec3178fdd1d8640e401e885b0836086a37cc8bd1fba012c37c403d807a23327a7d07120161876029829d233d0e36838900b0c3a098c1c646f990ba44aa1c6c61d20e2402c14e838d118640e21c6d07120160a74a62838d1d8641c4805829d1db240dc7ee935d1e9e545c42d841b22be00441028203207a17ec10dc38920660dec1cb83a7203a016c320824304351876838900b0d2e0a7482490510096457c14e907120161a5c8249051009612dc81e861d071a)) (q (ReplayFast.packedGroup 6 0x9b4a954c618e6605dc9ff4c5f88f604e40a1852914a531760cf928d0391316e2e5858c98b31a249c84c5781d6361262ace1510ba389a629c41129312fa65f28b2097cf020c9ac4be5996e388426c8e2697c303ac3e491e897bb52a40dc497182be25c25edc0cd018a2c525d8c32304fd185e30b84c300792d8e134941a96c304347444b5f81524cdc9914b5d97e62fd42418bf881b702a406d9322910f128c24184f3295e221c28a4b5b90f6142a460c1a50b32120c063814311811b469f286d096b319c43774b578d5a0422368c5a10da12d56990820c96a73b5411f906896a323d48f7948e96971c6c3b94b398fc61f9c6888cc30a2a15cc99d4b258b224d9a565c6e925152b160cf8d329587003c1074ac182c6444255fc0e323ad2aee2988d2c951f21d42864a7982da4452537c88124ae3f6a530c72b088a496a4f6c0eb157116fe99f87d50b7e315a4f5c147246115be2ed819f0bbe13cc298940918ae52ac2b787f10efa219a4f3c19f1cb2483a4ecc59923b9275e2378b1e93ab031c7fa49d3913a2244a4249d181d614cc251815f16ae479a4d1d343096d25c62cc808313b125be2ed80c7033e4bb42d8494d82c61fda4a5c01b0042040c53742fd85fa5492048c591090614bc25180909263067c462492f8026533ca1a4913804e00540a79434911b2234201417fa37e05fa148c291067d23b6900911291af010c93e488f8882546a3a1c7431109222668187e49087222c3fc94e4907300cc5a847a98b1648cc3ac9541035a115490a878b08061b2caa393708a33020c25180ed0a66049c92085188e07414c8f343a388e2457435741cd8906348a084c3a3039a04240c3896f12e2192224cc051093107361ad8109030e0732248c7d108e1073638191f5074612441e08be117b649845889227085e1cac29e8be7176229e45f2859102d203ac99f81cc892347d41d185a7021227249308be1164a021c248937d0e3648f41e280510e6613543a7449197c62f9c24888928e73058c8f347038212061c5f546d1a6fa1c6c76f92688ce7008c01381b325a116ee69a81a5081e210c3f5884687470e8c08483c689734d5c1028778891b020446443a3874604244e4835b030e1e445f591f5280a3bfc8e28be111da2f945d8834b01e6235c53c43afa56611c21d1c109030e2fa210dc40f11910426084821b077a0efc1ad91f519920e8c3c88b631a822b2c5f58083082a05040be85bb0fb10e8e8fa8b611a7e2b245f48083082a05040be87d922c220e40dc43258bb2541210dc48d078616a41ad821b0f222fa420a92270bca31846a38ac90a7a0c9210dc109091a19cc436835b0b5217a42f28195032214b425c821b0da20ebc1d1923319fd1b465d88889246623b21d7c40506b610b41d7451d833e223a26cc5db1cbd0ebe93d8739224e1ac42d485e50a5a1d7c91991f50a3a14f435f86df0db61b8c4769347075e482c23d8528897312342d485e5021219cc436835b078612e426c8c63085a05a48fa853d0f5119ce24683c30212107c25c86731aaa34ac913883b18c519ce084848d083e13662d487590bca48643c544b993a6274468e932924a5123608483c9091a12e48d68d1c89730f24084835b091a12e420f84d917ba2fac211840706ce1c0c86f44d9879204241ad848d0972107c8d68d2b082a108c1b390df238e2d8c0a08ffe89733ff45f58d1d16c6058c6a4875f23ea350480d91351aa5123625c848d16a62f6c0a0875f0da112361ad842f091a2c945f1875f23ea406c5f0867314f112362d392610ebe47d429680dd2036054c26c8b5b091a35145618d3902c617d6041893089b313645308ccb16bd13660b181411e82031c2fa44b986b6107c93091f50a7a037426c842f09722c945308b5b082a031c7cd44d981ba2f6c6879225082a10a47cd44b98bbe1cac21784d902c62f745f08be5080e444c2cc84a31d0212e2488c083050122de3958169085a101c3a9836724091ea65658d411a9251346a7479b9df246fc3f2451da35a279c4f493411aa21d643c586cb197a1e2439d8d1b0e6a162c5f493e318c206b4aa092150806551c1bd43ad833e159a1b7c1e524a904f62ee879a82130d6c1b7813d08420eb41e481091a362fa420a922718c21ea4564410986de0eb41e485a906b604f417a88b70a3a1c8c91385e508be119c296878502120e8e5ed8c531576067c9128d32821316a49138109176229e48fa8eff02d21e945f08be505ff165c99f410985ea108420a888902d24f8c0cf86af061a1fcc1a7917b1226244408483a31dfe4ca417b82ff0602041c1f38fc8911317942968a8f23ea3bfc1a78c5918b6222462e48b78b52062c2f4451d8b524ffc2d4835b05ea108491385e908be119c0ca851c8f53067c1a7830c8a3b0f6435887650bca14b48fa919d287e1b8c36f87710eea4d1c3849153080a0ebc62f8c5d18b2154c62d43af85ea2b141d78be51a2e4f8c6a543af8f520f5c55f834f226e04248f68a78875b0d6c1b7813d077a0e941d683af125e1e4428e894b129a2d8c8fa919d237a2d645ae86b1234a2d7c386855316b514761ad88b70b3a44f49ff84a1240e14b428e91f528f635046a78acb1a9226861a7808301da13cc09392410a2914768de92070a3a47d432884b30036469245bc59b084222dc6a9844f08b6349c62f81a70922) (ReplayFast.packedGroup 6 0x139c03b87df002a009c2d38c61139e078c4c48151006a24144b385a718c201dc3ef8015004600742d580d9147623bc58b911b1436271c08289f3028603b479248ef88f6293c47781411e85259e4b38b1712a524160f189051256254a482c9890b4e31844e185a718c200d400a80271312054423d8023120a28342d5814301b2281c98c8a02920b169c630803502c61cac4c485dd002a008c00e85ab01b202644828a4723aa28f2482c1630e5617742a08595188e1f5c44e84a31256285201ac989123200d4482890b1252058c2d59135124d273e8bf84e6938f25e40638a18938716ac51d499189ce11ec00a8023003a16ac06c8925144e288c4be80c71322078c4ad89890132020c52d8e969323249451380c708f6495452d8f5692cb038ca41495f8cb649224aec34f2a2124ee0798eaa89cf01dc50e895d127625944ca8015004600742738a4901b228fc04c80c701063a2449581e492bb24ec4ae89c30fbe01dc50e8a33132a29242ed8e5f082e2c744f4495d80ee2874011801d03c6076c53c8104929f005400e809908f6009c011925502a2253c4c089911216120c0418eca929f253c310918f1479253e23d81431fce3cd424180c7124d244e85f90b3056641d2481c26b2875139e23d801508fa00742d28ab90a7e139a03bd1f500ed240607583ae8b6311ec00a802726a101de48085b10fbe257403b899512060f443ac89f70ce6239c4a389131475250e4ca89038f222672444c483036901de03b89030a5e128c1e8875913ee19cc8e28d1f122622244828729129d240e1e8875913ee19cc4af91c51226222203bc9cf00ee29044a185db034a102c23d85631cbe1fa443d87911fb6271c47785290b3a04e423991a312cd11ce04188c880ef005401180d9034a102c25185dd08f611cc00e8903149224ec52e84f30a5e176c06385631cbe1d4c3f189c31a263444425944b03c614542a185451c9e393435a86b301322594072861f00ee38aa4e7c1a508161a5c4e7852d14a6292449d84f30bb6521a529ca410d2e06942058a3916ad29063c88a4e939f1a5c0d2840b0d5a179408485eb0b52079451c89cf149128e6279852f0bb65274066928492871e444a149cf8f2235fa4aec9010b621f7c51f895d0f2229024aec981124e102c51c85db1cbe26c4913895d130247144898a5292a3152423e85a3254124062d887df08f6005430285fd003a28cc48089cf124a25446878a23013619d4331808523c63c64438849f08f6296c92a852903c604e40be895a9a1f2544480847b002a11f400e85a50a7e2114273c09709cd25464d78901139e24943ef897d144e2aec0428950920324044924c5f8a5212ec83649f78eb2489c33949018fbe27dc51b897d034a1d4c55c8a23094625f448085dd08f611cc00a8023144e03642798531018e176c62f85290272483c3f18d112896212c28a86b50d66150c2a28e4d1a13039407384852949317e51385db09e617745178a5b0a824ae47ed4ab988f611f455c49f787a227da55cc5a50a7e4d524fbca2723ea288c23f87590a9217543ef8015004600744be86730156031c9138d1f12b602644fb8105010603b47424a5581da53b2515c3390209282e08489b9a7de4d7a4b0c47b14a916c62d887df12c224944dc8d09135d26e69f489ff07a2177423d81c5034e03aca9c87f926fa25f43398a2f0ea215042ec85c709e6289a4b0c5b112c1258e395878292c3289c4c48a2f12b625f449288c112a347d451145b188f628ac6878c5f034e16c44dc895126fa25844b1815b2322101c3f89161108e251a4dcc5b11a1e317c3ef847b002a009c011801d27d24df48c68a0d1232102c2ec8e5f140d16c63ef8d0f18be069c1e8847b002a009c011801d0b624df43398759125203ac2d59383149e28e42c88ab88b63069c1e885b113721d4433949b98b5613cc0d385dd0fe21fd49f88a0b23de26e4960840b0bb6188423d8529027245644854d0f94561f7c6848d0e9a27177427985db0ac6031c06c87e31c72212a687c5ab1312251c482895f12ba258c20581a50ac6120c3f4887b1fb534260f1917e98bf1f7c23d85ab136a26c4487896b0bb6031c20581a5037e1fa443d8fdb090629569be89ba8fef14cc3fb4a2b8fbe29545154a59a2c252c252ac17b1312169c63085ab14762224529ca3d0f36280a444ca5302c62222529ca0d123223045034889834a102c00a80270046007444486212706158c521d1bf23cd28ee00a8027004600748c68991121626144c081630b2a479c04184830fba4504a5745ab8a7e16aa515c17b1069282e2ee847b14724df427993f1147926e623d8015004e008c00e937d1321262623d8015004e053c29449618e66332a495c75f1a111f7e4c48a2b1372258423f854918be47d451d8a0b14aa1e4452c87590baa0674521892b01061f7c9074a0ba3ea28ec4dc896108f60054011801d26fa294c52180d912560264063848301063a5a4dcca2b08f6343c52c8d13137226243c88a5527d24df450593e314a5344e6878a590b5205b49ff8d1314161ccc52a87911455344e68781e30b5205b41cb917f2885343e2d491a308fa15242d492a114162624515847b1372343c5298529027210548ac85db1485343e515847d0a9216a49508a0b13124f8c4dc4d09835a4b4267fc7590ce5332e2d393fe98c7))) (q (q (ReplayFast.packedGroup 6 0x9fa1d6c1511cae281c1c88e7c82a3023c02181508673095c5d8427f8c82199a047ce2d006207dc2348e6d048a286440088030f6622a450d827f1cee186c19c89ff011e394413b83ad12c24e6c73d43ad813e0a740fb8e3f05da1b6c9c68e7a8673027c0fb8a03141a0bb2047ce2d08d209fc73b861b1cda286c01882451432200c45488010f6627fc728808f067238fc08b8aac8673199c320863f1cd6258473d408f88d239b471682450062286440087b313fe394413f85810af213ac9a680311cda091450c88010f6645b404f829d03ee151c71f82ed022e1564045808f0c42395c0038143019d0cde19c8e7a84ff39b450d827f0222394450f8031048a28643fe88210ff6106c04f829d143a0eb47358e73066e16da13fce6d143609fc50fc6df1cf509fe018824514321ff441087fb0836027c14e8a1d1cd6097c326835d05ea0c1413f8e50943b0c04a5b4a1b8af21792234c4691c5928362a384b509862832234c031143639dc1248a19100611a450d8e77142a39e404f829d0af21794371869f1cf5286e2bc86eb0bc9286604f829d2206189430d8e7d140e39da501c54714051af62a3854d0d79283ea9a8e60941b520473a409f813e283438485cb142a1dc2506ce7d141e1dbc7388109057e283250ac57925b9283e0848e790586283606e8e3e940f152c2a3862b0e921c8204fce6d140e283473e876f013e39e2506ce6d02120ad471f83910a6e395a503ce7105660422501c4b509864a9473a49ff80b20444045454985da042229bc0492a7505460a88e60891701042a4854d0152528a0a8c5470a9a063c0a843fb89160fec29b49fba98e1aea4fbc51113e74e6440587c701ed27be1508fa293d327a44f78f75055e3e224f7c2c5056242b24f4cf93216e0ab486a49e393c60ad415e82a320f1278e15b8f6f053e3e0a15bc2a5056e3d8a4e9d17517b247224e7c63f0062092426289b5a612440a4d3c9b51bf12106420853d134d271e2c89202938724446ec49bb8982412a290c5810a4217524daccab1c4126c63c88e12934f07641ec499f8f2232aa4cec45f28b211924c2d11f08bd260633f830b274645e414143f387e64fb2038c25900e125e67cb8f8c92eb125c9568d0492d700744b3c53d24c12586054851f00d628aa4a9c18f1fd249d2168c58b05a1253e3b294da92930c44aac493391d624ca494c30515a9249e0199384923300b49d440918b364bd203ec5d7012100fe01f807c8c4f165481045c98b3a0a121b4c2b106d1123e313848e8aaf16542ab44e384ea138a01ec623007916de12f93ce82f31d9c2db409582f20252291c5c90a4524560228b6292170b749f540b9817251ca349c0b90d2523de850801c8fbf0d3c1a4835a8f4f007466047378b3249b2383c59b0acd19ee2ee944a8c3f14c4a04460d8b464b322fec5d724b10da633d83688b6f1cdc38342258e7a466204ac095044916ae21a93ba891f00fc247451da3e240aa273c19504ed12f68aa856287bf105ca4c43d5a6ea0bcc08443ad88da1e9a1cec26b28350b5e16b80dc80e30194038433986720e7204fc2b7021101de30f84bd091d00d619a9124805f103c1b38439034e05a4a8d83ad0b6e0f7a013c0f30862072a011c5930a82177425189d2803b027c03b801d0fbe25f458e810923ea139c4928a2701d613cc2ed89672a96397c3e48875297a47a200ec0770ebe027c0e280350e821f7c23d860d004617f400e83d523ea0674013810307b214b458e8109082e2414494892709e652c451c84a30fc61a5c8a68d110eea1dc435785130a2a0fac48c86b101e61c8448a85292906278c01744e7818a3b9a1ecc5eb0bca16a40f24027a3ea26144c0890b0a5e128c1ea819d002a009c011801d01d64b04a04888b02d21fe48c681cb232a10d44ce4077813e071401a807714261e4467f8a1e813f01dc2738a1307b201dc2738035013e14744bc895308fe15244c4875911ce286c2ea89fb0bb2050c0ce8ef9246e1f643849161249a46e228ec791143d139e495809e87b3489c04f41c78e4e058c44e409f80ee269c01a874108f6027c0e394e90a5206444c4409f87aa06744b585e9136a16742d4890f013e26ec7f78948838f0f540ce896b0ebe11ec836877313761014904409f88f61c24836870d137500d601a809f09ce25ac4da85ab002a008c06c81c7129207944a741c78b5626d448780c7002a008c06c83c3121e26c423d8015003a267c04d80851d2e120c4b0409f89ce1f7c04f88f7038e28dc3978ffd07b2332c21086b10b56056c4be8a230a3a24924b3c5310a5e249a0e3c09f09ce169c2f2852d12ce28bc47b80350fbe249407583d5106a06749f489ff02d2071c5134967a7ca139a0e3c4f30bba071c3f887f527e247bc3be931a91ef027c03b8a12813f139c04f803527d220d21eac47f0a924caa04fc4e7006a01dc3ef88f713f616ac5038a030a5e259c507872f013e0f649198ccb0d6227bc0ad83d512e9259e50385ab1406246421a80eb2582222c3fc8975123b067c0e548f789ce01dc3ef8169085a23dc2d58a19142a513448e48f789ce1f7c47b86af0fe245840cf8967125252c44c8cb1d0211259e9308b1d0a5a0424482c41720ad23de21684e70fbe11fc2a4875f0baa242c0ce91e10fea47bc2d5898525822602477c4470e5623dc88640359322) (ReplayFast.packedGroup 6 0xa123c2c9130f0a0a9c5b1478597b2422a39fc7850dfa1cfa41ec2af107a0422665c6a926fa272c028918b255512dea0f84b70ef1330602d8641263d32e677982a71dd5318e2bd857d0cb1318685a8f91055a434a5eed0cf1f1a0ab4858482585460ae486045f18f8e20922f7c5ef0be21aea5ecc913054241fa5b1d0bf053e43425a8c47d08fe149400e48d182120abe4688b51055e0a8415d9078855f420c157906e96a3234497f82c128050a96152810895ab02b478e8ac3aa5e1dd255cc0ad05312a269c386cf0d26149a4e3c5d7138d29e62cd94b894bb1d6c38b8772825f19fc0974a5b883238a470f8bab019a283a529c6cf003a4f6a527c70926cd292627981a50ea6212a520cde31832155c5c149ef8bba515a4f4c5cf26f61f4a152c9e9054a290415189ee94830a9486182b91f050a9615d82bd054a3de251fc5470ba928f6301873d228900be0a0802e9477004c0128156946f2d443c141c1829217640e091ec946705240a08b809457168c4d1487d93c621f24d1d1af13450a560a4814117550a4e14a82930bf22b0a4d1c9a32391287e0a188c890fb21f450dca1b05862a2250dcf6505563dd250cd2fb0ce91e5e31c8796941f05042cd8bdc8f1f0d1408e81111e610a2614481088ec31d8437e878e941b19549d74a07a4aa055a25ec4bd2219280e0628eda90fb278c84190b705523e4a3f5c0c70fd621f47d6856292c3176c7314933882a101c60c492795ae31fc2118c8c852f0a5c349829503621752465c19f241110f64758933087a10dc2218c82887b10f463a42b19196249c83982b11ed1249e16182ab1ef5232e7d490970552432a461d10b220d22fe67c8bd519de28e467a486382ee115c94e4861a0da451ca35485b882a203e0a48805908e200689992f28fc316642aa8cc324dd1efe19a80610a3e1dde05981048ec7022440293a28e3b186c12491028e23067c1d747078ec21d8c8d993248d7b1f8c2b68fbe891b050424642db85b63b8230bc14902822e3230ac00f24e5184e0b882fd0775173632a83ba8b4305042a8c0831fe9122e2d0848a8a7712a40cb448b89161c743a7453783220e2a275c1471845122e316862b239111a60d285db0cf61f8c90943b58022026a1d6c34519710e0e0f18cb285b70b6c85241dd82da078c0ee438182821c1a1bec2e9066f4c0408442e5a6ea0422171cbc70ad62b0216fc34508e10b6e124906885ab0cb4a9e4207832a02720aac4d724c90546086809f860a0d72047c2d50211013e03080d48057023c732802b18c6023c732802b008a027c736854b0a8e153473b82db1cea013c71f89151cfa1af41348e57076a154473c850719e609041c48e6b1cde0e9c1bd40d5808a09a4a99404f811e3994015804f04d2081a015c04f013e39b40478e650a8e38b4015817b01aa39dc16f824b02aa0b9471f8e79022e05449498e7482a3141c49340d5811e39940278e2d013e39b42a3862f140e09ac0a88e7d040e1f841ac943b001a38fc1728e751cae39e4283855119e608fc1c48e6b1cde0e9c407402b811e39940278e2d013e39b42a382e30c5e281c13581511cfa081c3f08359287600ac71f829d05ca39d472b81171cf2141c81f871110c605043df80d485c7023c732804f1c5a027c7368e770496055471f82df053a0b9473c861505b639d426195170a0e218446588bf1dca199a16fce7702aa023c732804f1c5a16042bc91af1cea13ac26182e30ede50e473e82df1cad0b8e73a8e3f013e39b473c82bd27890b7e716808f1cca46bc73a84c3013e39b412585470aa2185c6768d3d10b6094420d8ded1cd60d1c0f44155813e39b4716824b011e3994027804b05c6280c1038537041e12dc8d782511cae184c73e8e751cd6185c32094dd0ccd013e2a6854b0b96173402782df080105461359528809f39c42a5854d06fa39bc0478e650a8e0e041c181511cae39f4027815507864be216dc08f1cca08162a39292813f023c7328263011e399404f82db0b9a172c2a5854d040a0df416fc37b074a0ffa102c08f1cca027c16d8e711cde05460478e6507020e0c72b8bd91cf9027e0478e65013e081404782631cc9027e0478e651cfa027c131808f298a399204fc08f1cca027c4618e76813f395c0478e6504c63b6473a8551013e38b42c085790cb6130c275815126ba38fa0a8c5471a7a381c0668c2c813f023c7329189011e399402282652836172c16d82df0eed023e04781511cad023e730803b075a39dc30d808f032a027c137809d096a0cdc735823d0c824c2450c4337811e0654137809d075a16042bc93d9008e14fc272409f811e065419b8e51072239f401d83ad1cee027c0fb8e6d1002091c0208a190ff6106c2348e6b04ba4f62234c6412a4d0cde1c88e7d00760eb473b808f013e07dc19b8e61032a11a473682471432200c45488010082122c94081f1096a09fc7354469811e065404f8061075a39dc14e857904de4da404e9173096a38fc2348329064639ec735823d271911a629d8104866f023c1c88e7d00c200ec2a38047254612d450783ad1cee186c0478e6d048e28644018469115239ac9cd825d066d2006174876f05d9156602393dc88d30eb473b8641047a023c023880311521fec20d809f03ee151c73695271ca211a424e84b504fd11a62ff863309160bb213fc61b047a)) (q (ReplayFast.packedGroup 6 0x15ac476441791a6211a0afc15f033e050c2ec8d0303790e1e20388d324250e0601389ef0fe1086e42d8b72831b17645b78d8f0906189a08fc18d1752112410d8d87023e32cc218858e831b047c224821b031a2d0c5b4819f0f222eac77f875923ea2e8c9258b9701e615f4523418d8b36112408f821b070e0e040c691950ace2c740849023109a21448a68cc3186a24b20c6c3811dfe345420b875923ea0634a2c86b100ee176c22a884d0fc6408c0849451080a48422b3c42b086231f222ad14d1a2230d4656948f193d105e212843119150e06636819f249615f48d4842107010e1e68783870f2232d458e8c350862240408443879a2a159c3c883811969047e224821b11f20e1c5d48d87023e38a422a8eff224e26c4711411f963a47d43108d510fbe384420b80c50b32020c3ed811f1b790e1e47c844904360e1c5b487911756115477f9127174626c6358862112ba01da1c3c8f90892086c17f8b1d23ea18840848417018a0d5468787911c26020c4d88dbf023f475c0718387023d26c62159023243e4c3247cc449043623e45d48de31b0e18848fa8e1101060d3c2128edc91f3086c22488f912e347141e44127810614cc09348f99a4a343c8fa8621069e26c404180770bb6031c29a93650f9645840df87911bc9159e21284331bc9112610d8e011ade25c464b88f908922e340cf859b232a368422184eb0acd11265c68c9702be35bc7018449261e1fcc66184eb267523e664b819f1ade371c47c8e030eb2325c77f91f5031a37ec6f6873b01e6291e25192c70a5e01da47ccb8d192e1fbc3fc88f90e4a31446fd81e525e1283e8ca83c892e325c410d8d6f1c022e3477f8dfb238a47d46d08ded0c42071e07685dd0b364c3429984a30fae344499e81c692e3086c6b78e01171a25c48fa8b1d1bda18840418a0f0f9a330c275817c941f0d6c6ac853500ed25c67018d6f1b8e3414310840f0e4a47d46f68b8d01061d4c0d280770ac6031c29a87e30fd220fc47887cf07c21e0c17d81288437086ca0292331a3e063210dc21b12e2283c5d48cb31c5210d42c7d24b0b1e52e2507c21b1a4a25c410d8a0f196a291c6f28b1d14b60422523ccb5033e109c1c04a0f8f22086a4b8c21b05ea283c5d48e2923ea38443108599010625c46f18a47082e03141aa87db1b7a4e047118533173b050429047db82c610bc3ed49718c422ea48fa89711c21283e10d8a0f1a492d8e3e88124941f086c31091f505ea1e447098083141e2e7420b80c506aa2d8c1c3c7cb22c20e1a5b1c11f0252038c296853316c63892507d1f504361e4470986211bca25c60d2840b00ee05042ed847284372e34700821b246650144b8818d831a51fa4b8d4051b4211744ef91b70ba615f42c591f503c217946f6862101c601dc2968083261a031ca14421b9c022e3470187250436325c4b88dc7163a0d6c20c8a0f019a01da4b8cc9723ea37b43a98bdf08821fc43fc916111f21e0c35880770ae604241af86ad0de61bbc296853d0cb637ec4b88620843747d46f68b8d0c420f2410d938123ae05146fd80e306b6031427584191fc240ba10dd1f51bda2e3431080831b8e069403b85db09d6086a695c0ed205506fe0d2840b037d34a620b81089a4f07943304d258f222eaa37bc6f710e1348688282ea9a374b0493c921c9a3314c47ea4a8f818e176c279954b151d0ff61fe8524911f103c4474d178a6219ea68ac19f034a322a1fec5cf0ba20ff2689c5cf0ee515ce0d294cc8a3b03ac2518533258d0f6e62886b701da14720efc1b9227204a20b9c1732536077a1cdc367223a47ac1ed839b0b821d5c2b9824d0a29314e0d28c529a1f1e446c44d05884a10fc7014cf39a6a2eaa3d4c7a924fd329e21784331ab930d60af843103912e766c481451aa5291e6c381451aa124b65e38c7c8fef03140dc42ff8eca1a8203bc7f71c3e24b470e8df500ee36c439582ff173a30d493085df23ea14f470384d31c2d24b63fb8e1f0f2237d217fd22705fd1fde3fb82ff994e0bfc6fa47f7a44e2e743ac88e71b62058c6fa8d1f1dfe47d43108d7b1c2e1fdc70342ff85fe24b470e85a7148b071492542ff925a387461a862105fe387c03b8db10d5e1fd43e7926123ea14b429e8e071c2e03ac96783c319e524b63c88e1f05ff0bfc77f8db1232a385c3108c35280a375c075819f1af6109c20583af869e0eba17fc621085a05a461a81c9125a38743938eff23ea385c17f8e06925b291c52286489203457481140778c4201dc6538d0506ae0d54679810923ea0efc4808b1d1c0e38745ce892d1bad01de9138b9d0f22387439985a724c230d40a9852d028247d41df853d1c0e25d4679809d036e385c1ab8eb11d6e148437186e900723afc75e86b300ed341668287911c39341621a92610a5a47d41df853d1c0e33cc70b808501d653c4a324901a44e329c21a8c35033e18843c88e1d24c210541df853d19e6385c1ab890087e70fcc682908d058a3db2682c2c105863e821f9cfb321360afc87b43b981720fca1dbc3b707720bf267fc3b307620bf21f5c3ed07d62ace05c85d493a74d0c4e9941b299527262d481e302da066a290c0831c6204a2036c06d0b0217542908ab285d34c0417489c899db012ca94461783ea07bc1c544eb8c2e13ac5954bd9a2e21de25b1c4510d9e4cba489c5a30326) (q (ReplayFast.packedGroup 6 0x4943e5916102921fda0c6d045172629ac5a4814906aa02140ef418782124114694818d06d20dcc1ef818716e50f7e0a4864486e717642a78b9b24a22e9c0a4859114dd0da62ec8a6914da16442418149225e495c440418d97422dd453581878292206a02fd2610a7a14b42d391f5064a153c0a1837300be1ccc0bb83bf12ea054c04e82cb0e12155c44d87ed0fca061c0c680c70b1d06365778b011551061e0a1818703190b2e00e8cc70e9e19b437287710b961f4c00d87a6830f373466d8083082a0d5c0c38eb71d66077c75886ad05963af41b48eae831b2c1c57891cd155d017e19283df0286498429e91f508da1124063805f031a226c3f6858e831b050c0c692f31fb213cc6d3405f882a017a224c4770f36112457744778b2a1764570888915b911b60a192610a7a14b42d391f50bb211b423b8d911b4a0694205847288ef058c3cd8dcd0bea3752236cae30f362bc21efd1f507be0efc236862312222d046e943df828647d41ef8477018e12243f3858f882a06e2244c14309110f7e6ed879b1b690dce0a192610a7a14b48fa854f0ebe2c740d68d2901ba04240a9837307be11348eb83bf013a4fe42c780cd1c6e3d0484087811e91163e2c794e1018a077c041808119d5163e5838aaf03f2021c75643df82120374694875f028617641ef805f0b1e06e471b87e70fd2175444a887b09e212962ab92950a190f7e2ca814307be2cfc062835503be020c6d243df8bbe2b8c5838b0f07771cac25243738a9e054c58e810901ba34a40d6875f0286498429e801d23ea169c1ef8bdb0e6605dc22683bf1c6e0e844ba94bf013a4fe417e836500aa0eec1b988628df714d4042936488db11b46ed4645900206e2311cb0d16022ada2c7c0cd2449122666188951df24bcc6d6447795d6112458643df8286176423b8bdb03721f9c66188951df20f7c31344779a3a35042248d4888eb102c69b4187883e061c25c81f91fe511b667b91cd1c150e8679d846d1e81017e2ca81430bbe17642a0923702c63be4395842f0892163c3eb87d9093e219423a8623091248044789161073e54841d081bd24421bec02f8645034606843c1800b114a1acc23b4b658e921de2036d1d700da163259fc75f246e2cfc3848fe4968752b40248b3d803e036240dc41502121fdc1aa9161109e14e6217847087bf36d42418dac858f042491392610bb214e41ef81490fee1f9c41782c70e122d0c1ca42c7a44e1dc434b8109018a1fdc3f4881b16ca0b1a29cc52d1902067c82b8dbb0a722cf25b2d159168707e41e18c4e96833a6c0408fce967f050c77c91bf0fed105e2058416967b36d442d8dac95af0424564ca590fe12ad657593e315452a3e0cf885a94b74edc3e647f79a521fdc08449ef95d61abc551492d886610bc5b2484d833e165420a884c8893058c89a4325889224b449983250b521d6477f85e5244e14b44f7819f27c6211c3f18a5b0e763324a1f84210ee21c242b34a5b95ae2ba4a788db893df27bc550492d882a0c9447f84491dfe48cc8ca8a4727c624b2523c415154231fc6578c6f195210ac1a780ed08e21f448f44a45894614bc68892449483377c26c8dd893df17646468ca91dfe47d40d280c70ac632bc65087e909e6120c5ad43df833e1abc8aa83de93d71644a5048ff83c623fa496cdb915d213646d945898b12365c2158d64919f233c1a7835719a5233e56c834b15691e363c6834f06aa342a3c6cad9068e2b22192c449064a1d644968b83034a1e344738d271732216c5cf484d93d646fc42343258b2a1e3422485d9232a21348fa8cc9119e10841928c8d1942222465449b1a056490409348cf8f1a5014224854f080a102c8dc8c8d0e12233c8c08a40925b46543c648cf919e30d46b248d5a26e4bca426c75911ce1e3622483c885d322c4174458f8bb2311c8c2862686f7445c1bd4589884a108c6af45498f1a1e2c2c5955088931cbc22483c3244e1d6494b884d078251f42a4858924c21b8c46a4549802600840f981ef0eb24a5c2c78548920314c454748f980823fc406c45498dc21522476c0d905d923560f981ef0026008446a86ad0ede037c980818691ab07cc44c841d0ad522660f981ef20ce21f40c3484d88921d6494b86cb003a1b142d7872f109a2264469c3c1003a16bc397866f0e9246d4814854b0c520dda426c4490eb24a5c365801d078616bc397884d113346c43a7484d8eb24a5c8d686cb003a19b43a486d90dc240a41f283ef0d7a080c46846bd85d633b41774629803205ac961456b85d6511c177454981b221f42a444498b4e29142d386bd0c5215ac20a8759252e1b148d6854f02a63bfc2d3872f29e6492c1e287090e92112444c81491099226677f801d083e19248fa83630036004c04c9346909b396c7f181d703b216347dc884d096614fc801811502263fdc1378eb2909b003400b806701b23acc0858f3e88931764531844914c915ae3ac92970d623bfc397927f0ad6079469d456b967a2d042b58b3e8c53169c31486bd8d3a492a314c6290eb24a5c36686b11dfe169ca7987090aae48dc44d87ed0fca364c6ab8add12ba3642314c5a70e5e49fc925458f8dca49822b6c1a510b511260a4844886a30d44238456b8292403a2b3c19f108e1af446a44558c521c643b84417834a108c20b444986ce443c44c882b0ada) (ReplayFast.packedGroup 6 0x498429e91f508aa10541f184290ea606fc3f1883f09a633cc5bb44d3834a44745f38da887c7177c5c08d951b9e0f8c6ee44559b7e2eac6f28e1302c6290c0df4145a2361884930852d244e169c0d6875f08a20514563810906aa031427a873302ee4e041df845523ea0b2c06e8295036e027438984d314a61e0474f44f58c42051408480c506aa11443af81ad22364984296922723ea14f406e829509a610bc5bb8b9d1b51134e7258f8b0baa0d8437480b927f20ac214acbab1c260a5429041b5869e06d2265d1f51312169c397869d09161d64a79892f0e2a469a1c3cbab1bca0e1c67e44799f4a1e047cd43e38e56134a1c0c7cf082a0e020d0c1e324a9030e0a0808313aa16640418a4d1496386c251817d11921f5c3ec87dd0b86068c0d08d1122c2450445181b90992132c07380c30c323fb21efc0c70aa101b60d6806c87434df423d923d0e36476c6658b58870f0694246406d8e6601b2171d4cf05c50e06429847086a33ae42014325819a16ea171d23d0e36151c0d6875f0ee21a1466541db88460b8a0dac425070d04ae293801c814f19a437a405f8ebe406a005c0a70016017c19283d90a5a14f408381b504361194095848906a20e0406381db2a0634cca2d8d8308de13620edc05f0016029c19283d90a7a041c0da84650256086c1a8838103b631ba1c0c489195235f470c9503069e1adc7e686e31fad0d465508ad915ee2c4c58c8753070104ae192805f1642269c063812a836b029c02f83d90a7a14b40058b1d02121e34818812b091206d41a8819f06e7540ca2d435180be2c7405383d9021240c40da812b0a7a002c163cc6f1952076e0e98cae836b47d402f80a715422c2c5478b128257029c192805f07b214b40058cb716422b146c540a7814e04ac913805f23ea06d45c18b990ada2e7a0dac05f028606d4163808303b6102c4498dd8858f050c02f800b0cda17646e88d77069e11d20edc14300be020c1b48e9b1bb106d62ca805f0bb22c2c57b8889162504ae913805f064a2c840058d8b069e029c6f3842508164f845d640a7a44e029c005805f163a47d469481090f1a0374818812b17320f7c5cf412b963a34a43af85d90a9e050c0dc87e722c2225442785570c4e1c24240877102a625e436e858f1e91029e005805f064a2c846c589a7069e029c5d681e3108a076c330852d0a7a038c62a40a780be0c9459089a7018e050c58e91f51a52191470a400b80be0b1c053821b0bb2150400591f507b214f409581b508161d4c1a885630fc617d442d8e0c86a3002c0da840b0256029c1ec853d0a5a017c1638373043632a470c94f10fc6211a0dac12b014e0f6429e852d23ea0b1c02f8c8d1ba237646ef8a4101d6128c4eb412b814e0f6429e91f50016017c163821b161624d449c8af716322c4c55087530255002e02f82c7014e002c2d483251bce32dc59089a708161364713853d0bc9029e913800b86a20b1c02f91f5001629c45c18b99173e031c0d292c8801710540a482c705ea017c2ec8595074206943a984290fca46847ec81b526ce3a6c23a87e30aea05840ae84790e1e1c2c019883f11e20f8c1f087830d02029c45287a100161ad440b84f50506216c1aa8b0a87432bdc4e18dd086a30b1c02f83251bce2eb459089a71182188a095c40b0bb215042fa812b0fc615ca163c05f0f96052420a83a10b5240943af8b1d23ea1794084852d0a7a40c416381b9033e10d49f187e322c2159c8a6884f0e12072c1a8877101c61a5c36d86e9117e514c57489051b710e860a4805f0a9e054c58e81090742079406e90311e690e8658e81090a9e054c0a4805f08a2037481883a110030d841e742c799420b1c65447cb80be0c943e59025196e067c4d38b21018e105496484d91c2a44b471347cb80be0c945d68143109a32dc59089a7018e1f2c0a28d288f97191431147a78b2214bc443479b86aa2642396c6ad251e0d8c9a4466d886610a46b24623a3ea38522fac5dd254d16ee0dc9161109e408a2c7c78108e11576217843518fd1226219843518dd0dce21484351919086e0cf81a51919017e02f83730b5e086c244819f086a052420a93e30ace211c38487e30782331c8a68d110392056c8fa92610a7a0074165872d0aba163c42d8ae11e3e369a2c7cd9115c648746d7455da3ea1d7c58e87710212157c9b08a010c8a2812244c3c123ea10540a48489163a15740d285bb18f2216c63b455d952a321c1b48c84891310540a4810908ee206c2ae8c790c8a31da23bca9b15320b1e066864484370dcc02f832507820b1c2ec930507862ad410d847727c6335c0a4835708e9086e6478c810436313a23bd3e31b3111b66cc8ddb12de2be2163c75f07820f0c58e8ab51a52538416344498dca1bac1ea44178e621cb43534373906a017e913805e86d3031c32241df83be36642128d6084370d5c20b41df8856108c6b3418d85863d4a0c3c3630211017e19285d90a82169c8fa92610a7a017c0c3818d0e6605dc20a82cb0e12077c10d80c706e6177c0a481b90c8a1f8c5be8a491729086e532856d14d1077e5bf8b2517250636930853d23ea06340ef80c7082a0dcc10d81490b7619145be421b96de069410d41df94e6298c2dd8a64831b2e845bf85bb16e9061e930853d0a5a47d458e8d29021241140c391d7077e038c0c6836906aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48cc10f88ff28f62c74084878d018a0e8c0cf950106e50e8e903852d0b3a00fc0368c6f1952134c163c5db018e188c238421f8eca495435081e481fb00fc03680fd025223fc57483a3163a1e32094c06d007e0f2207ec453224e1b5400e8937274903e60418533025100fe005806d007e0b1ca028e2901f207140cf84350c4201dc1ec80c70a5a14f471184d901d611bca2d40f9801601b401f811f0b520e0c2f4403f858e087c22b81770b3a151c26591f5007e06b48eb80f901fa1d7c2ea80b909fa100c30082e189660ea42c6403f8b3a179429691f500da0b1c10f81a108ae132ca028177091200fc5cf8dd91c422c4c70c8e09034a10a40418141119205f42da87d70fb2330c688916110a2228c0dc810d08e100fe26584890b3a179429691f500da002c2ed86a3007e2eb40618e14807f031c2ed892f091214b4265801d0b3a151c03685df007e2e0c5cc8ba5034a1d4c21481bf09e64a0c3f1871f0e2e20fc688884b27b60f8416b8e491d0209e407193271d9a0b8419f403f818e132c036803f033a06940f085731bbd00fe06385db09121674036800b0ac61f9c3f4882f10f619b4941912f0e1212042b081390c2a524424688c9072a020c01f8dd119de0d5421483611f1519b6036866d08e63832351c5db00da2bdc5908b1914e22c2c0d28753242616643f191a10d3b15c42fa45739ba2038c16b856da48240ba265c0ff0d9e14f4997421f858e501410f844b099615b4244859d0bca14f4296806d17ca10d458e80dd0212268c818835520ae3da47c581f906c233e22b6c19f058e112c2ce85e50a7a0074a02806d162624dc5908b190bb610d42448b1d0ebe05e406e810926a640c4a4e93db1c921f8c7d5877d0be9132e10f859d0bca14f400e91f524aa079429682c700da32a44df8aa1082a32842658caf018e4a0c38b871f163a1e6c9ed80dd0212268c58f80e32906313404281f9032a3a2a10fc59d0bca14f48fa82c7280a49540f2852d00da086c24485510d02109c2b68be5043e382470c80eb29e21f241de92cf19e9087e3a98427058e01b426c85631c1a1f8c3f4914d107e23c43e794e523220f84071857504f21e0c358821f0df633e41b086a2843f0d141ab833d043e33e22b6c59d0bca14f400e91f5058e50140b8854700da2c4c49b8b211632176c3a9856d0fc615cc0de810902721ab4342d46b28aa1c5c1de8a192a391a0665489bd13822a8465b8ca1195e176c2b185df0ea613cc3f187e91a2e212c688887b0d6a1acc2a1854505ae34247ed4623909e21548b087eb251206e20d7c14b035d15463118af687bf01b45508b0b1632067c25180f3004e13cca0342c780da002c163811f1b0e47d42d485e50bd23844296853d070601dc3108e232a060d3c42e42c7858e0dbc1ef806d238a1054710806d07be47146c582c7175a16748e2814100da47d42f28e15164214b41a7855087bf0b1c0e9c06d23ea51ec1ef866d0d02074c0a08a708d0305045b5466d82822e921efc48928f647d403683df16262c6456c8b0b0bb61adca47888322c206e48e180cd13222bda244c06d09110f7e2ce85e50a5a51ec8fa806d0cda2dac6be83df1aed19b6036834f03a62e947068e190aa3020c8cd41d3869e01b40e986b701da2e7c4d88e08858f0b1c20a806d0cda489c294847b0b3a47d4a3d9433002615445f442c780da0b1c244c933163a34a2163c06d244e12243bd91f528f60b1c58c8ad9077a2a8407988cf0e2119b62ce81910bd10b1e0368be509120b1c0cf9503123a1fc43fa916123de158c6be8e090b763862163c06d058d188e5208c8c8b771adc695458f827250ca2b6d14d0bea15c48c844ad8e7a12b2216d32726860bb21d1c06d154210b41d142d789e60b5a2b3c6b10de5154639d91bd0d8a1afc3ac9195265213d6a5d920a830b061437488f689a710ac2188c7e899b1074084442d95d210b455044cb995e128c65044558e463c8a1f1c70723f90e0622e93a480db002c0368835162220d41e08380870f1f4c9474381870e0e0420a8621033e01dc25e84d912ce36da1c0c387106a31f41c083c318950e06217862100ee0d5c8fa8c9f07021bea1c3c62100ee10541c38cb507c63bfc3ac929718da32b4358895c87c70c8465a438792de13646df8eff1b6d0cbe3b4888d0c210c36216830c85c7176c03b429194a60a4216bc52f114506de210951a80db002c2d39261244e01b438d923d26fa132c0288145036e51ec8fa8cc723b613544309175255617fc76f841f078a185446b83630742036413b82ed052b0cbc36b41b7a6fa1c6c930873302ee44f424584cd10c1051691e922713120b8a036d2610a5a489c3108145052a01b48fa83bf00ee06dc2ed80c708aa06fc3f487cf26ca0d3c1ab8cd080db0a540bb81450c42169c3af806d163a0efc03b80dd06ca53840638e40852b0514310922724c20a5429e83e300ee007494c86490d6229444ae89f8852b051431092610a5a489c58b8b1d23ea14f403b8109018e0d5414a82d716d206045d142d7994e042469486210282206c1928d5c828b1884930852d244e169c88d814523ea14f403b85db018e0f8c3998177077e115c20a82cb036e0274a5f87190e26294c1c3845508523a547808e3301ba0b5c17082fd067511565c08dcf19ba28cc1ab852087c7188403b80c70bb6) (ReplayFast.packedGroup 6 0x4ca4891859726a6183439a8563083e1c243f3951d06a321dc552429180fe068400e800b082a03f42ce854700da179429682910eb251fc3068709064a0084012860b22d50c9639a87230eb24d4c366859d0bca14b499491f92246107c145869506be547427884fb085a196c9fe9491286a0bb409c81f704aa0e5419e882b105a038c68888df0a2a15a43a242918016105407e859d260a32046478cab194606940638563058e165c94187e30fce0d5c1aa8709240220fc68888770736523c31f92ca82e70074005841501fa167422f88eb0bca14b40b9834f058e32ac4d9934082e70ea4638412588ae05ca07ec00b0f2216742f2852d0ebe452c03f80c3001647d4a3d8b1d0c1a042469489a301ba1c2438b80fd232a32ac5ed85db024a2c345518b1b033e52c43f187e70fd24534688882f10f6009ca4782d7225e2b6c35880e30902520c2b08ab702725062092c52d06aa0a440cf89051a6652c452b8e0f1b0a1fa452987cf1db604944b28cfa85230d5400e852d001627146518cb109460b1c24487290842038c63882910dd60d84627866303f23db207ecb1d1a5204240618351064a067c205923308e64d8407e8acd15c60d1c4b04473833e0c3435783470fe22964569440b962a2b244f74325963a34a4084947b003a030c4868a9b15462a749a085db019a48cc2108a9120460c94427813910e60e0e943852886a32c74694810928f60d540628351033e2414699830d1b7648cc6ad4351963a34a4084947b018616741a892330706319463d8c77113e31e21c1c355003a0e0c163842108560ea64d29340870703141aa8c6b194a10ac81180ed16c50d4600580c3021203141aa87091a521d7c2ce8547195632046518cb1058e10841c187f7296204e40ce94350baa004405c83508707165c2ed87e70fd221dc3e7887b25964d3c9b241b5868e0f5a061c1a100ff0dbc34091c50b3a1794296947b23ea2624005892f01860e0c34584150bb606d42cd83a9034a074c49e8941161a2c6c27981412426468446487e30fce1fa459c85710aea05740b0807f1a2220bc43b887b0bea523c3a887550cfa4d4c4308709072a1d1430d865d09862294050912e8753002c3c88af8874716748e4886122ea18b413b41b583a629ca061c36f0d0247142ce85e50a5a51ec8fa89890a9e002c036892f07060f3c35083a9018e176c0da845706c2030c20581a503a606fc3f384731c1e13cc94181410e2e1c7c36a8b388187176c0058791082a030c6e941b58b3a47d42f2852d06de1a048e28989125e0e0c35083a90bb6031c1d1840b034a074c0df87e708e606d46bc44738b3a1794296808308e61a8ea3087e08747002c3c883a3173a374a350c06d0b3a47d41b7947b0bca1a048e28989125e0e0c1e7852d082a0ea406385db0d421a8c1b086c503a606fc5cd8ba70fc6128c9418d110e2e1c7ca3686d594a65322362c36f0d024714005879117091a8e0e98b9b174e227c5b646a18842115c163834f03a62db21d4c00b03a632aa1c1c17728f616748fa8547035a1d7c8eb844d02f217549a980b5070613f430083a925621632345c1d316291a0603683c88b93235c2e4466d810602145a746278b3a4c9c06c861528bd188e29889e68c3f01044a945cd833e187a257cb51095d1616327873e856f286c15e82b685a3161416845898a62552a2b9c0310e3915762ec8626873301ac1cc4551a2fa002a26ac04d09a901b63a0806c89a74a6435f86c52a5a00748b844cb8a9e3eda259d4b31e89024e1218092891314c458f446f8622446222ac1f31611100e7938a9f02222d821f1c59d05e60bac056949087bf227c63843bba21652421d1caf9069e359a148ca5329be0a421c1c32f0e7a17321c0d1ef05ad0dce1e582d68437233477f859d0a8e465495094590d8a12cc0068017286a551434541db98e6364c26c8d9083a71e4400540fda9fa2a4a01fd1af18bd002e005806d01fa047c2d485e9007e102c6948b1d1bc500fe07e800b00da00fc03b8dbd023e0e0c4b7862081fb0e8ca3d801d091247d407e9255007e01b41b9821b03c624bc0e983810776069403683df0ac61f8c3f39201107e330c69a81db17590f7e71092ef173d0eee0368b831bce37446ef85990bbe0eea10dc06d007e495407e91f528f612241d18373043615441ef8681116e2f921efc59d23ea0dbc3ac860d0e1200fc07e947f0e46452c036947b240e12242a88927043649541d18373003a14b41b383df137e32a45239329224647e42ed82c7083e0a2c4188345085a04e4a1a43df82d2460c35743739b2e36cc6d58373034a176c0f18be716f10e8e903947b01fa14b492a806d16262bdc2ed91f500da2c2c01f8ae90746078c37c8a70874701b401f8ae923ea2a841ef81690d5e22dc56c87f3164211549f941d383a60694036803f01fa1624903852d0b3a0e8c1638563069e1f9c6bb8b6b19861ce21d1ce191c122e7c4a68d7c83a701b401f80fd0b12481c296859d1bb235941a782c6825311741f140fda40e14b492a859d007e01b407e81d30252078ca3d8489163a2f94084855d06aa0b1c0368ca9120a38621b9cdb318fe13646dc41d381fa481c296925500da0dcc56c8b2123ea51ec58983df03c6074a1b9c06d007e04a48128ae915422c740cf86af15ae2c4a07ec489240e14b401f806d01fa)) (q (ReplayFast.packedGroup 6 0xb0c7cd478ba24e547c3c547f78fee08f41218ed48fef4234783823b21491fae1788a0a8fcb43d484582c31f3d1f7e2ce89d28f9708ec77941d383a63e223ddc12d0f391e7e59b80831861038605c83b901c10d2e3cf9489069e0d2c53b47698a7e23e239fc7690e7d1e7e5f88bcb069a2a023cdca8d0f222a023c6d4e10fbe0d4c666417582ea078236bc64f0dad00f68b4803c8ed3047408b8f9e8eab191c3178674852b1a3c32982948e7301149ec41bf8c8606fa1b8c1030e720dc222cc4592845040605981008e872a1460f8357179d1cfe749811b00090bbe39f8e93021a3a92152c2ef05491cfe08881171e5d05be04d809d0b5e05ba39cc06902051ca62bd874e8e3b45bc459406f8c9a1d340374715a0b20f5206bc0650082035a388cb53048a08e4770470f86024e5a2dbc19520c10cae19585b685ab0b549c88101035a1e7a385c4b50935137e26184de82030cb408047078c8627ec9d14235846a027a37dc11106b91be6a10875f052d1b5618f868f0da91b7e02c811301ed024e26280928dab0b3496b46c584e6193418c93ae84c3098411946b980c2026a357c0310f7615ca13fc61b0c8209fc45d88bd08361ff410c80012205137e019861913fe4c749cd44d18766163206bc0630136134426f80d68d4301049e142f785ee190433388a92aa9027e088809e8d2b54dc98e86668c6718cc74c469194f62a1c35b8a8c8d1729dc5918083179901be3a3806e8a932a145e780851851117622e86cd0a911a0602094268cfb19f49b58c1b085e2ffa33ecc0f184e10ec600443781da3082211c4370cfa2fbc2118bec886f303c5f884371801126624c84258d0210942198c1a8d032fbc2148bfc8cfb10942158bfe8ce71a44aa1465d94ce2e1c0428b468c17182c9d880e901e62bfa305ca97192a03b463445858ad22a1c0798a7a8ad303a40758bf68aa7051c2ca92fc8aa330e42418c3089f71a24a1780e181c20a6a278ca8d09cf032461c449997e2303c21f8c2689132a040758c2088ef10a454a447589e611ca171c0830b32155466182e288e7178443387f111064a42236c00b152e031c6494415aa5e26e20c6d061031a4042205c4d91bf50f7e00580c5019a2bf21cfd0911f4a0aa4862438987120e7a1ddc54707750ea60748c56873713646fe4381834a20121a8c3251556021c57d43258106020466f42e3a4d627620b6c28b05e1030e0b6940b01850b7e07682d6858f031c670429191ce0f2210dc2550de1076e906943283a73bcc0858fca837f0864a6386b88343154c3a1948e82e7176417141258a7a0f6207ec4d900ed01fe98b810880db499424c89c8801701fc005806d082a03f40cf8551023e16a431085e500ee14b429e80c712de13646998db71b0250143c88e2481fb074c07e841500fe002c0b981250c42164c386935b15290496913812482e704942d480fd082a01fc91386210bca052429f8b1d08ee0422092c125001601fc036811f0e1a164c07e9367152a25c457c4125801601fc036811f082a54c4507800b195603344c840fd80161e4420a800b01fa04940b985930e1a54c49b380c7244e321a0b9c5a900fe002c03b85db018e47d491385e5193e322c65a852d0a7a165c0df8759195a1f8c3f387e9094613cc68888770aaa21ec394850d291e478c63686970d62312ca02877106c231f438486ef0cb64b2a092c0fd082a002c0929531018a2642092c5a900fe01dc8fa92270bca327c65a852d0a7a48cc656889f18d903f6005841500fe01b408f859302921c348f6953126ce226c063849f0fda32ac3fb8b1d16fe321c5e391c51b21030e0b6812480ff002c3c891f500fe030c0e281730436076c03f87590c1a1c2407e81c50ce616742f285e900161054036947b28fe06844c2829110762b9448b8324852351ec48d832515e5076e03f81c5043601fc3ac860d0e1216742f2852d01fa071433985e90016067c20a806d28f651fc39181a1084216140ed883b0522369c6d78a090b2e158c163915b0fce0d141a886ee8523002c0ed883b01fa0714a3f859d00fe17a42f287590ce606844c2860d0e12105403684d9140a0c920edc0fd038a51fc2ce807f001617a42f287590ce606844c2947b0c1a1c2420a806d03b625bc50b83251ba906863ac93410f1607c401081ef03e61b6c36f86e309ce5244176889882e7002c03f80c3033e105407e859d00da05cc65585db03422c3457c85e928f6109c58d802715b60644586947b1636128c65584f30b3a17942968597127e05c42a391cf0a52515438b8481077a294c55b8a190cc6131c65d88710d2e215c16f86ee804f009c07983810fe906860058cab02e6030c20a84d901fa01fc2ce947b0bca378429682c706ae0ef467d41738016030c20a80fd28f611b4655883b1b76136457540c3a3ea05cc005841501fa01fc03680c31546243c486947b0eb2086c9a08a9d0c1a117ca3f8709064905ce8fa947b0016105407e807f0b3a06842f2852d02e6086c6478cb1138a32ac6518291034a176c06384f30b2e158c94187e30fce1fa438b871f1a22155443d8a5305ae478c7ed850d01c6313c240869706c2158490b86ef0272108432d84750222492210dc75904350a460058cab07be328a0b9c07f03420074005841501fa05cc1488cb1191231ec4db8ca5193a1d64a3f81a50e4e) (ReplayFast.packedGroup 6 0x67c25e436b827a002c1b5920724aa078c3c88cab178a14fc618850b183651ec246450b8016481c92a81e3178a14fc6188cab0a5a10745f58355019251ec61f92c101d6409c445436b801604f48fa87911956310c6188551244e2f141b58c1b024a123695b8c3e86d714d42c9841d17d6032438692bd024a30fa09ec36b027a38142908dc90ea6177c5c78df7080a30942ed80c7034a158c3f187e70fda123445f8def1182020c46f85c90c4e050471582e30b8e120427f906d0ede3a72246cc25091a233446f448d8bb615042fa912d1bf904f61b58521027a2e445958b7b0ea606945c491f5170e14d459580c70bb625544ac84050ac61f8c3f48d1110f6123446f947b171644bc33d82d701ce03942fa86b30d6a1214a53448d96561014a98413d827a0dac29084050b660a7428d80c70b6a237c903852d23ea17140d285630fd221ec3e780c70bb651ec2d085c10ea61d5c954850b1be237fc242848d01064ccc24380ed05f116862b187e719861f8c06385a10bb637ac0a0869d267517162d08dc08b6b031ca98451b8b36309c4be897b181e163c39286ad010614d414088df28f630841ed886f17e21c2438f87172a3a196c28d45b38a42107a2c7d1f51839144e0d285f4827b0dac2908405183e269c6e181a50e4a47d46f480830b1e481ca3d852d1be6128c1ed841f1ad61ab41af8141119205f42d985b50fae1f7409e8d1122824fec2e285128b1f237c0b98a1e890f020ca33436b86d6002c290840518322cd44ca8993188a30dc214875323ea30bc2cc80830a6a107c356891118821674a3d8c3d10de1c7c38b876d090e0d141ab834f17aa2feca8e865b0cd6492490588710516127c216858f02f9121e29a80830b32002c4c989950e0611c42ba885124b615545fd8393a492196ca8e436b86d6002c4b7436b80161484202859b133e107c14e86a3240e16742d8852d23ea25d404187911336265c60d86ad28f630fc43787090e3e1c5c4498481090a14a409c817d0fae1f643ee8d11105a450416b8487072a0e4c46780e701ca440c1b5927091272664041859b0fc252bc442887122820b5c24f88e501da479c5fe8575154a5472437d06d28d6120409c886f295d1a8e00591f512ea24444c445218a421a8c5c78df7184a10143cf91f51bdd1e7e06385a08d47148420286a317122e4459580c723ea1d7c20e8b8706b60374a9888df0a8e16748a589a328f60dbc2e48861171606b43b783ed117a21f44f1808503022d1c1b08b668d471484202841d06b61a8c06480dd0ebe47d43cf953111be151c2ce914b134651ec1b785c910c206b43b783ed117a21f44f1808306a20d846f58d69030237c23cfd1f5183a020c3cf8c2128f6237c27588928f3f3074041841d06b6032406e875f0b36143c4e881cd1772237c0d685470b3a452c4d185c907da21843b788bc8d47307c1ef8ffb010647d46f445218a42002c3518b35187a14f49038985001630dc8fa8911185d1a8e290800b0f2232ac59b8c3f225a51ec618891118851486005890f0a66107408483550f3e2cd461b90310106244407c852118821a8c3e6479f86aa14cc25a800b0f2232ac59b879f1362032448887cd0a421a8c62149b186aa002c6558b37019203e2093c7cf23ae038c093490f801647d4487493b8b7649e449d48db834e303a2dfc4a30b2e17840b487270b7e236a4d2c5d90016057c63a870d02c6461a4c4c7911885261608f8c4092f3069c28e45aba60a16aa369c6d30f0253c24afc1a50b224d9c42387090fce1d3c2aa895e921f243c61743db8e4a0f6a4bac00b121d25be3c88b3692cb196c376417f82c605fa43ec547007e0fb443e4961819207320bfc595028605fc0dc495d944a002c4c14953992e002c5e0494180162eda49fcaed001629fa49eca97001629d249ccc9100162eea49bcafb00162a0a49ac19f190524ce220843f18d124be8218f55022e3b222d5c5ab2742368a493c90d1609246e581870d0c4124364868a968b5716ac8dd8c74922f002c21a842f176911de21a847687db0fb4559490f8f2230c20e6c5d7039924362208aec920b045408d8e8491ff046479648f78caa2ec2475c4351765237e08f8c22919f30fc8f18c30917f2c0c6f785351bed22f67458e9d05563a3245dcc21150214c460f48b3916602040428b9891672c2c0438a70913f53dc5a647f78cda33c2097c059025d13965568b45156102d61918107209e02d429244d18fee13921d8c3b109a10aa67e382a91f8511fe23f8e9286ef002c5554135826a0dda272d0f31e0a130c876447f9dda0aa476a447d808a0832033c06709c904ae23e847f02551be634486f89133005c971488d80220dda444d39306810ad67348e7f056a391239fc73f1de63e2408c90d08e531ca432c4887a24646f2440d08d1f420aa486047cba11242ec1548f9a8e231f2c388909e90c709542708045281d217612a8cec81a70114032873901a6026a3a5c00b14ed0bbe3a5877883a70bbc0e9485b860e210487548558dc643d2429c2630fd5213e4209060909b2b440058a7a8e9b138c03192fa8e8f0114a0d416f8e8e1d340318e5302dd1f2e38887cb20f919e61af80dc80d701ac3bb41bf8cf21e0402e81be906301ac99147f78fee43bc2628f028fef12fc2608f0685b71fdc16d482f9fa23cbc1618fc29037))) (q (q (ReplayFast.packedGroup 6 0x107460a88b70782301a165c0c906aa124476d82b0852b10141c98109083a0a545e08d1b182d0a5614a83c10596245c08b810b0f2a0b5a1c9c0c905962f0421a836b81d653c43e481a28597175c2418591039a51c404288750da60f0c5d742b187862f4214ac7a701d62edc214829485030724930853d23ea45fc20281e516620a04594841f08521d4c35682b11646021414a8b330e3621841e2873309150ac61df867106c62c9c377872b0d6228da14ac591090607343d394af021a15dc43842818392498429e8b310a5a101420e814502122ccc82283550bae120c2c881cd225e021443f8b2310ae0efc29c8b268393498429e91f50a5a2cb46159227162213cc5dd8c2d086a03ac2a085d729e21f240d18109083a30443a981a708e5068e06494ea83070394930853d23ea14b48bf805f02f607940c18a81126e068c310871b247a05144308139127e122c21487230e6629f456092d513b9068e54384a309e60a040a38abd010e403c2fe865b14ee1ac4a718690830703948bf817b03ca498429e91f50a5a017c3a081830f26307461088fd0b32020c45681a3083e0a740e481fb8e3621ba0e4c4a309e605ec61184eb157a403c34f85fc834710740a2810912c2308a0c1c0e522fe05ec0f292610a7a47d402f84050306068c2cc8083083e072438d923d10c204e4245817d10de1c8c39987d7182a301c33e9201158107260418599039219f44888c1718121cac56092d524cd072635680830b32498429e801d0a5a169c3998177077e0b2c38c87131222263461d8c1717a610a43a983570e0611c42ba885124b615541c98bf88347039402f917f02f607940c192610a7a47d44bf8c11083e1ab40d18c2d26fa1c6c2e4862722ea21842458733078a0d8c1d183a1037b0a5417641a3885247d42ca85d7028e068c601872b25ea4b5456041a38b2a498429e91f50b4e1ccc0bb83bf059603bc38492ea8307498429e8405083a05140d680dd021203241aa81830b32020c24387db0f9234440d189111875068e0e682d7157e30220c1c17b02a61d7c29e91f5080a30b42ca81471e7638dc37483ed0ee23d1c79c8709055620ca093c53101d6049c2d38d3b0a7e19bc1e08195181a530c2768169094251da093cc312582222c3fc820929824b3c0938c0c82c314d42988c2a827b166437b94ae824f0efc5eb40ef82f60204345405f81ca017c930852d183e2a1461c8b2f244e2ef48fa853d185230cc07586d30f924b3c1e18bce80bf05ec07292610a5a45fc2028c1f150a30e40f291f50a7a30a461985990106017c20f8c130d5a10a43a980ef02fa04e40a3923d00ed03be60f87d70fba330c478914110a24924238865b068a1d0c37783bf0d62258c602405f9852020c2cc8405083a017c5f1807706aa051c3ed817d180a049c3ee40e581de04f400580e5160505760cf880481e3153c00584ea81df04f400580e5080a2c14491891f12422bf449287250bb647d449b815d0c421674a3d8aff02c2489c49e819f01de0d6c20e893f121a1d4c41d925b15be2b440788139037a1f8c8a685f50ae20722078c1710d5a16742a391f50d0903be0cf829d019a527451c80dd13461f8c34c8d11291e0b5c3be86b501e203bc0fd41618016481c2968afd0bb61c942028a67028205841ef835b083a24fc0d2875324261f8c3f385f5198615c499d41618282165c2ed81b91ff64a0c3f387e90e1221dc43d934f0e89057639285df080a057491388cb127905760058afd23ea24dc2a785970bb6247c491840514ce050c48d89db030620cc32f866302c20574462864503460f7c065927127150a1629785f510ea44ba0e1c4830286157489981c2827b039409e8a8a84f3128c471413d8f360396202813d01ca09e46fb8c25244e326426c81251bf909e6072813d001631141428c41244e2f0c21a85a90bca14b461b91f528f630bc61e84a301d653c4a3b87c902d24b3c13c42858016489c5e18435186e2f0c8fa8125185e30f425180eb28ee1e9c0b4808504f3302c1de8bd481cb04f4202836b01ca37e461392271936072e26c81251bfd03961b5813d0b52101439292270a16163c2d091f501ca13640cf8563097a1f8c3f4914d107e23c43e78ec70562107c2a3947b1b8a37846cf8d6d0ea60f840e5878306be09e407186b1067a0edc19f418f831e0a12158c41d06b616a42f2852d28f637ac6cf8a03077a338a072c4050bca47d406385db0a8e14b4648947b192a13cc94184a30eda0eec073883f1a2214548ab80e30c161ac43c0877d01ca107c641835f034a34d42fa83e118ea392413c83b706790396202947b192a039c06385e50a5a4a0c3b791f5192210744d180e481cf031c3f18875037251847ed40e586b6325425184f3135226b40638547080a344428a915701ce039430587810efa1ad435981fb033a0fb443e82b106c2112c1e341fb8bb617d451c85430a8a38ec34d81fb1149168609e836b0a16163c2d485e50a5a489c649819f23ea51ec6f48df30b2e1b4c4f688691b3a478c1de8ce08b1f16a42f2852d0bd221642c7947b1842122436985bf10d230048f183bd1795142e09e85a90bca14b42f4922706d61014285851b018e148426c819f0ac61f9c44a91ed024a37ea290d53112a5146e03b88cb1925142e60f8c2310b2163c38689c7024a22443698c20891b) (ReplayFast.packedGroup 6 0x226c3f688cb08da06e20dbc00b0a35057e0ae800b00a210140e085db039607341b7815f130a2e344a981b72359057e0ae81cd0396101441a800b1932057c5c741cd80a21d6447383c902ba002c0bf835b00a21d6412a41cb82ba002c02887590e82072c46f829106dd072e0ae8405119601440ae800b0e8225c42028b3b0e1a07320e0c0511dfe00740ae800b12ba07040e3c6491bed07060ae800b1712014477f8df30eb2070403b88cd06de37a447389df15fa36740e38d6a83830574005874100a21d64202815f1926239c0bd83c882ff05740288759053a3bfc00e800b083e465491982ff039e03340bf85a70e5e46b493092990c92492c1e1943f07ce037437181ef12421e3415b8f9282ff0574028829d083e465491982ff039e033477f840504f207ec0ae840500a20a7420f919524660bfc0e780cd04f2067c8fa87591dfe002c10f81c102fe16a406e81cb0c16041c2a3860d13461dbc7948f3305560fac795421fa32a05ec10f89a5023d09e68ca923305fe073c8fa8eff0016325464c8c910c1624f416b85211a22039a0e7d1f51dfe0074005895d1be636746b58de9192619240b480f30886067c6fb81cf0e4e165c99f8afc83f7002c1cd8b0283ef254c0e5c00b052905fe10f8b8c82c317dc46e415d80a21d640bf815d099a04240b091f505020af413c81f704aa30bc0758c251832210c9604161857a04248e292270eb23bfc8fa82811a3e072c0fb816104aa07ec61242558d5a1dc494b926109a61b8c010801303de07cc47641fb97f62cd44a68c2e83ef3bfc00e898303f5072e6008c05292a0da20bfc051039605fc5428a7f15023bfc8fa8a87126e0dec53a81a71076009c53e940514f505fe0e5841f00a210143a087591dfe47d41b1837b03ee2ee46078c21183a069c0bf873b0a3907de1b1837b07b247d477f816107020e4c27981f7087a041c22f922f0dc609541a7933484ab2ecc5f7883b17d907de1c9875928fa1cd42c1858b0afa1ab43b88709003a1d0465e86cd06be10844a586ef0c562bd450c872105160eec21682ed286607dc12a8139067a038c1c44393977e305441d8c0687130e544158d1129e2228c49c438182c21d6439d94051992516421086b107022efc60a8bf7034e15a41d7438189e60e041a780ed1a0e11c21c0cbb317de25e45f9437b8e82489c4b8436998062c9c5f684a313410d8e8fa8eff0eb2304c6198c2906c62ef40d3883b0a3a1cec6024363a3ea30a460f9227238a347c5978c0517ea108c0b185b8839713340aec29d083e0144919919502ba3bfc00e81cb05fe0f64296827905020af41b18c2512f619221b1d49306d50af677f801d120e192454542819dfe007461e89870c9109e677f801d12d219245e1415d853a107c0289233232a057477f81cb150230846008bf123ea0584279872701da0bfc60e88a31772165c2518169036b110c1e5415d80a23bfc0e5829d080a107c8fa919524660bfc1ec852d02ba29d44268a87036a29f20aec35502ba24e45df8bb51766128c279842b01da1e5428a415d86aa524c2c2815c83f7192461b41cb950a307c0288eff18660a742028355083e465491982ff180a2fd41eb8bbc837b109c68641a18906164425181a08347120c2eb827882ff12246128a811802307461081610b7d057623887d1034505165228874824f401c07340e5912e170c5ad405f81de1a2c0428b2c80a3017c005805101ca326c6fc840503962c12072c05f001601446fc80e524c214b4202922717222c1409382bd0fce155466191f51be2020c1b487371c05014602880e522fe079458880e500be01448fa8145080a057449e8621126e067c407415d81ca017c02891f5028a45fc0f28405078207ec0a480c7001606e41b4815d0fc64b9c6484145a2fe0794005840519262c440cf8077108e1f8c8a683c1221a3672028c0e500be489c8fa817f0e3605142e4862710c2107c2458733078a1c6c430923d26fa0144955917524c214f41b18cc5037a0e8a0bfd22702fe489c0b992610a5a101429e828101e20e241bd893f070224da1bdc0f10a82002c063836906f606e46f58dc10ea2144c3f14389801610143af841d06f60f7c1ad437b801603c432281b9170e37ac3f387e909e6225443d84a482ff054c0058afd171237a4041812700ee498429685a7080a14f46f9817f083a370c977895f0e6636720bfc00b15fa2e246f4808301ba0d6c1ef817f1d0e0efc04e417f80162bf45c480771bd23674041817e8597475c1bd42bd80163404582429588161882140c00b171a18843cf8dec82bb002c63a815d1b3507ee00589530c4201dc2468da0839b155c4988143113611b4a7c41c98b2207320c1c139247a52d2093c139247a13aa02fc0e524c2017c29e8183151a309c61f81c9166e489c0938bc483930394930853d030630fc8fa8c31151a017c0418599122207ec621418381ca498429e91f50a5a017c20285df030607245408a5f126e2a1c9138b1109e6128c49e86210a82175c2418591078229f445b872b02d224fc43287d5083a215c43c81090a7244bc15e85088393060c07292610a7a47d48bf805f03922cac42c8c1d18422c449608c23110622141e0913722f630044e392f30e56111c0b483888393060c07292610a7a14b402f840503920a049138b11052a2efc21a82cb0212)) (q (ReplayFast.packedGroup 6 0x14dc50342eb85ca0a5c17493a702d225ec38d8a2d0292248462e8a2485d325ec0128013029e255c463923d14590b9615e82e501bd06f620381bc85cb002c3c889930b4e179402881f303de004c01082e18dd203643f5427da4aa01440f78025002607d40ab827d07150a5e14b82bd946a002c4cc429783e607d4028842107f2037c14b8a11087610fc22089fd13ea26ac0bb94bf0e66489c400429783e607d4028842107f2002c214897681bf0144146801300420d3c06f428d83e607bc915833684fb183c2ff917f0e41085600e81f3042908a63af951e82570afc83b401d88f600742ce92550a5206442d8401d92d6007477f853d23ea17942d4827d0256237c492892b045225f45138a231182284a095c01d0a7a04ac071822912fa289c5178a23135e49740a1828c84fb25ac0058942837706ec3f8422992b6002c4a341db897e3c420d9c14702f906c66e38dc10906370a0d7c1af18ce359c21a8d62835f06bc21893b2835f323c2198c8282e31d645a5413792a21cec0b88759026e17fc30794bf291a113c22d8759004a00840d98a3f02be4674346416d801630ca09bc951002a1d648e291952916057c99486bf09e904ce6e4800b183102ee4e6800b12d900560b885a30a8e47042d18603002a02ec099813700a202ec1de83790e7a181c302801502e2168c2a3875f035e05b41f786ad05e2163488583e882db1d7c39e8605057a12c42c641378176168c3018015026e04ce0999432826f181c30185f702da0ef41b28a530452014439e8605002a1d7c0d7844b096612c49eb86588177168c2a38171095a1cf4309816d017603763749206817702ec0d880dc817705b41de81b106ca0c9c18d844b083e1cf43038605002a05c42d187751d9e173c62d813701760fa20d8c05102da0d7c39e86070c0a00540b885a30a8e51442c684b1036220442778464836300540b885470b461cf42c684b128a2181c3028137005206c49138464831f10642068413181d05fe624800b175d05b6028816c82f333340058bc882db05c42d185470caa05e4515816d05ca05b40bc8a2b02fe1d7c56a88d082ff05b400a81790a8e168c0b8873d0b1a12c451586070c0a18048858029035e0a64468416d802a151c2d1817123821cf42c684b102fe181c302876b02da18cc885920d0ac105b600a8179077a151c2d1817123824bec0bf876b145605b448982e882ff17dc8fb914704f905e600a85470b4605c48e0873d0b1a12c435686070c0a05e417982eb015a076a0bcc3bd06f105b62d1854702e212b405c873d0c0e18148e0858d0baa50cc25880b7241900560bc8051029a47dc38b817f002a004c1bd85470b4605c40098015264e4d0c0a6817f077a47dc38b805102f205b4008800f0d5a4c0c30082f10a0628f418d829a82db1edc32a86110d4e05b20bcc051029a47dc38b81710b464d0c99380150026003c084920702f20a5c0c786e9082a1dd214bc75f0eea151c2af86a50dd2089414b837c82f301440a691f70b464d0c993801100260e948b281791d9e0fd4374930082f3124c007800d0b46158423d945502f21d7c0b88547147e0e84308832f09ee0b821d0c601095a13f21cdc39b1e520b147e2439b85820afc7994395872a0b0415f8f5c872b3d2c162901887270ab4857438981661a4c89d85d4855f4dd441482ae870f1fdc55b428d91aa1fc20d8c1b1051a1eaa0ddd13722c206ec280855c8703172c97d87d286f71f4c38243798b460d649a1941b04f90dae9a1932705e504de0a581368523172c3e98651205908062fc820105210da6a848bd086c722345aa435b881e0524759434f8042004c06c922a85ff16949fa422f81d616fa116c22f045a180c45c42ed894e0ff215ed4b3115d006600c83b4838f16bc269872f2a5a071c3a742b79a420bca155c04b01b10a56182812085231aac9f341a18a5e0682140c53106d509fe23b890c81af097406b4279847a09fa037c25f00dd06e658e81b882ab50c40aa41a38a5e068a097c113025d095614e878c843f002c21241fb8496137a0bfc71f02fd01ae196806a83ef0c8c41841cf84a61ce20e6c051251d072e02891b8838f19a446941c180a20e1a0dcc0510e5906de2a68628836b090c660418fa60250b49ba417f892a15920afc759133a48ba0aec6b70a31049e2cd944881cf2f140058c9a81c310a4499405182ba01443ac817f1dfe002c202835b02be16a49138127036a06dc0fb8547240e4954466818f0776039c0fd872f235a4a6419083c3287e1afc37187df01c20bb20dbceff001606dc0fd91ad06421084305819f108e455448e41b79dfe002c64c8c95127a4a6419083c30d6231a4624834d2a2106d609380511dfe00740ae800b12ba071a093c15f244e01442d4815d001605fc1ad87591dfe007420281b9036e07dc92a88cd031e0eec07381270c1a06d426c8921127e454ca6b41b5803a3714514883b22a651646cf41279dfe002c8ca92330c16049c57f8afb15be2b442cb84a305ae05a439381b4824f067c00584d90ac6367c6b694170fc5039e46687591dfe002c64a846d127a24e407381271a221ac416b94590f0e182c63a873524660d7c1bc8c8306ce3a440888f86836f1d6477f800b1be62bf464981b701d6067c90388cd0a5a37a428e85bf0e7636720dcc15f244e0574202814923da) (q (ReplayFast.packedGroup 6 0x1c6461d850b094618f4250924b1666020c09e848509920efc5e9809d06ae05745ae86c908ae148429bc46b0f023c2a290cf011dea104c1af44c980162ccc2cc8c3b0946262c4c785df18120f14395816324ce08dc3eb87dd1a2222748a085210a86492435986648943002c91383c112a6302448b838c827b002c61d853502f604f43f0816310a2221460485210b760efc3c08bf917a6027428c835f06ae3bda158c01b00fa002c48885910906169c29a80510bca50f48bf85150a7a1c243898719138e142c44b873122820ac4a5784c9166212840ca8e35032d0ac6042829f05622cc214fc89710f6224468884830bae51c408582d680fb002c28d8a85120e14dc296853d0a7e2a1c49b84f309460eec28a86210e121c4c38c85d70906271c03e8891112e226c32d8d1110f6215c8ab85090d621e0435b8697109a1bbc1798345053d14de930851a8a4301dc61d8c2d292e4a7a28ec6cf09bd146e3c8800b151514661aa829e8a2b169c02880210ef2331c289c75b06c9142e1b28435852e1dd2219c7a7021a0722214c00b086a10a42198bc3026640945fd45039bd6020c5c545019bd6002c61544fd99723b4a21bc43717e1133611e8ee280bf0d44005805e887b0a9421e883c895f37bc0058c2e895b19349ef435186a21972245cdf90a6a37c200cd129003212ba002c48b000a1334256436b86d60492256c4ad1d4513d600584f511d62ff227bc53d09bd13d6218843301cd0dae277853d0bca4bc42bc857b24ee0dac29385cf083a07321b5c1d106d62644aa144ef8a7a1296367842b09bd122e24584a489db337c29a8ce0885703fc092408f8856023a26fd25f0a55136602d913f14391336266878f000913363c78904897b3dfc18d8fa68977417c7ac82bf202904d60bb813489730f1433883c887f712fc01c86190a0a0fea25bc62115f6120c57e44b380161aba256c115021e3a3a245c11309151296798811d11fd126e5768b05087e2b420d7c0e1035d08b61d3822c8927124c19f42fd8dfa0bf202ac14d00a90cee323864d067501ee2ee807a892b045c7a0449387560cf20a5c14b005112460058b3683471ac40d1448b8f1e3cc40858f8e889b06b43b787ab07fe113475c4489835a114498a447b8cb206f21dad0cd1f360a8c85d41b58c32130c0da429d853a0ed21c4c29d157108a614e822886d70a741c4410986d604221d1c3a302110abe14e82ae8403080408442b7856e042223bc29d0f1511c614e86f888db0a749e342d5853a0b5201fc29d007d07060e0810887c70f8c08441b9837204221cac3950211084e14e821288bf1af408444558ad60422227c29d096d112e14e8a88888f0a744614441853a1e5a21ec29d25bd10ee14e89a2885b0a74573442b853a50b206dc29d01b5109614e8c5888470a7425c4421853a1ea220fc29d2a5d0bce1798108883b0a7434941cd839a042220bc29d2871105614e8828881b0a749e4440b853a4f4a202c29d270d0ff614e926287df0a7425d43eda60604221f5c29d1d510fa614e9106842f0a7410b41f583ea0422173c2e7021107fe0ff8108841f0a7410742d385a6042216ec2dd02110b261648108859b0b34084428b85160422101c29d0405082e14e820a86bf0d7c0844299853a0a621f3c6ab02110f862ef872b02c6474c4ec43d782ee47021e5c0511dbe1c7c83643bb80a21c6c9be8edf10c10aee2c4890109b203ac3e482bb23d10a7e209847085270a7485693d528420a4c9ba402b80560eec150829f1cd10eee73f82a71ccd0ede1db8f8705423dda1dbc2b9055a42aa1dad42d15850ebe459889e86cf29f41b38a7e8703106c38e401d803a0e021d1c01d289d0a4600e8290874300744434175803a05d2061c01d018504a600e8128838300740e04395803a105a1c5c01d17b10dfe00e89e886f700744e54365803a157a1a7c01d26510cde00e8454865f0074814430d803a253a0d4c01d03510bce00e951c85e300748ef42eb803a504a170c01d10210a5e00e87d284fb00748fc41f5803a1a9a0dec01d0c2100a600e802881bf1f9406f82c1058a3daa0c6c2a11da105c6649800b177903860708d73193504de83d82bf1f09037e84c82bf1f5d00961ca818c804301443b9401b8042009400d801302e2002c0fa918d026e251414b91c5232a25a44bb81bd068a037a0fac13700a20a5c3ac839707921cbc2d3921a826f05c40058051052e1d6413e81e312d20bc40f781f50a6e04dc4b9890705c20baa178c1f303ea06740d3840112ed0bae0b88297061a104c174d45102110b86028834506aa0d3c08441378c1e17fc09b83c10e4105c614b860f03de17fc0fa8051124225ec17582e104fa26ac29b83d905d228440b889fd274e04dc3904171881e067c21c91e110761fc4518916102e2211c51642e9833e01448ca94b313fa10848f087f523de0ba2175c05103de009400981f5029e413417081e485d347d429e8a2514424b0451442e58dd21faa14bc2e5052e26ac170c025002609f40f1814f12f601440f1892112ae05040f78013004207d44ae80d9018e3cdc79e837f1e7d0a5e172897b052e014430781ef002617fc0fa82e9146229e44ab85a923fe14dc17085e50e4214a429f849a85c3014406f81f303de004c0108a3b05c2481a174c2e5052e01440f78025002607d417482eb0c2e) (ReplayFast.packedGroup 6 0x70c36e86e91efe137c09bc0ef187e2a342988c388193024c028835f01920f7c15387eb085e1b7437481371efe137c2888aff1be614d48fa8500854f070c153831b063e0d7c06483df00a210ec23c831f054e10ec18d835f01920f7c02883f3058a1e0421982c11ee10fce153835f03f214b418d8093142a0f640bb91cb242a174c21642a786320c6c18f835f01920f7c0288361082e10647b38f9b1ee63e7c7d286e90dd61e041f9823d19d10326049805106be2a0460f80c9054e0c7c18d84ef117610a420b8c26885301441af8429058a1e0423a8432885301441af86e91f621e0425e42a78fd61b743748f7f09be22ea049c35f01260f7c15383cd88522a02153c35f01260f7c0e1812b81de13c2049c31d06be01443f586e91efe1b9c0958329026e0c9c1918361054e1e0422c800b08d63d4c7b38f731ef2186c11e809317ae11fc0659405032a0f3222cc1c308772c146fc848b0a6244b46ff44298192307a20bc45903f1019e022809d012e14fc2d2806683f307e402883610bee17ec2ff83650bf20e2c1e341f986c207e41e343c58b5217921cfc39f215208ec788439f84921332190c0cb08750bce20b909483f30d7c1b08203078a0bcc190842903f201441af9059073e12dc5408c1f01923d9c7b58acb031d12de20c83df1ecd0e7e1af9059064201440058413073e3d9c07784e688530d84214848d801610ee0778bd688530d7c1b08ce919aa2aac5e58ce108321234913817e882f41ac1218ed6873f002c190807d15190bce2969260858b10a417982c505823da2179c81b21110b2e2768aaa857f300456f9227024a367463a82bb1b3d0ad634b8964850b03240628c1e83c3007458241c386c2070a0e3c01d160a002c54641c38d9a1d64a2e94fb078d04d60f082cb026906861cf82b505720afc733416780a24dca0b2c60b00161612065c5a70036071a060ca670016297a00ec07d15fa247c490801d0e82014425c926123ea145436887930a5a14f457d87090c4212dc47d88fd15fe16444e392bd0a821f0444888971a22450416b948f295e0164050877f0d6e00b43cc80f502ca47ea00ec0510a3647d400e8a6712422c0c57e9227150224f41ec8125033e14b457f80c107962974285801515be05a488688370fe22bb48b087011321030657e84f315f6128c0cf85db0b2e1c9448f85df0972188425b854103421df4450886710960a140b2816710d621d406680c101961e84263922d0a1100760bd805101de248454091f515fa176c0e181cd13222d5c3a8875b127e103c0a0888f25de2a5c56f8177082e481c1e5947b0b3a14b400e8aff05e611a435b884c882f12dca1e81532001070e54081c308321aa454083df23ea24dc82c817b00a2050479f8153228e105c46b92071f3a112474986e909864db20e1ca8107be416457e85db23ea24dc02887750ea21d7c49f8411034a390c0e18621240e51ec2ce843b15fe11241f9828509863fea264c68f0ddd12e6491800b121112862e5877488db09a423643d3971a002c599439f873e0ad2151cbdd05460ae485e43b787a60eda1c9c4a107250a865ee82a11ef90f967c083e51f4112b61da84a11f150a9e3e58f7b054e3da21cfce41056638f2156d0d1057e41fa09bc39f026e0ab41538f70831b13f4159818d1da5128615c82a11ef511d67b882c11f4910a684b8fa9057e43aa019c4c3107200cc3da42a9855210ba095c88102560ab421444339f6a43e415f909c87530ea465880ed18e110be7958f29054e3cba214c2a71ed90d1e02883468813198c77d42e585ca0df21f2c2a11f2104ae0958f8087370e6c41743e38426003ca89434784521dd2197c2f30cd61f7a053c0a7068e19a436484ad065d029e38987190a16294c05343e18d960e820ddc19f03764c3a149c60105250eee52986ee874b02cc10943478ee6144c3bc42938c12142a13dc347081209ec149435796ae061c5ac432f8e621ca2100c187040108be299822e836b00cc0da42f780360a5a0e3c759197e134c19792970e5e1d3c36c877907ca0e940e384b885ab14c423a42b181660b52113c24105ed06ce02883e2833b09d43a640d3844e034a0b7c27502dd051629884830866045c0888145225d057629e80ff0a3904f60ce91ca81df47d43c8807d0016014407785470b3a481c92a853d027a06cc4c98c3d14ba0f2c28582b1002a1cf459a81e50b92020c0bb92fb227a194429b807d01060f2c0288a5d0016481c29e8c3d132614b41ab817d027214a424087e110a222140ae43578016264c3eb8cc31a2221440aec5bb0a320572158c4a3001630dc605842f0792489c1c68bc283670eec077413d877630ba077c79100fa002c09e8c29185e25fc616851524c21c2429e850101de2cb491383c1122e24e46018281116e264460840ef8bae002c2a991871136058c24f8c0303660efc077413d8f2201f40058051027a30dc03b926122fe15042c8853d1866128c1588b2f03ca054c041814703660f843eb8c051a220efc2dd809d17ea3acc22b846b1d690ac60058791186e498429e8c330a5a01f491383c3177a2f3c2a486d301d60d5ca32413d8f2201f4005813d18820ac459a8429244e2f0c0928c3d1a360a044c881328563244403e415d97f62d5c179413d80fa14d43c8800b00a2169c158898d0bca50f428a853d0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2403780a5025e43d209dc0d7214d04be0c38768814b01440378fd100860b348618f1b103222ac188867f00ba3c24288846f21ee024c35d83e30c86429a037c05100ba0ccc784405d80a2010c7e8908f20b2014416690c3014a0c4478d8815102e1ffc3e3857321ee01740fe90f109aa43d428886de80bb014416690c31e3620543ff857321ee014411d90a7046e430c741805d07560e9c85c812f0dd643d202ec06f078d010e0288fd1211e0f543f580430dd6017207bc05116c9017602887eb07aa423c74190f700ba08dc124823d1e1204ec853405d80a2017487890f70c7e423c30d8fa301ee3c24261869481ef01443f583d51d0603dc12c813b86324eb429f853d19fe066404e40f780a2423c87b8fa3006e0f548539399100e1ff4199923a80bb014487b83d500ba3c2426b80bf84de081c830405d80a2423c1ea824900ba1eb43d7841b0ffa4e642b990a704ae0c2202ec0511f46042c25c908f0492016401b80a107aa022c48c84b502f602fc80280f7214e095c184805c81ef00dc05081e72732201c09d8798817f014484782491f46042c02c8037011612d41ee842280bb12cc1a8404380a207cc7e88fa30d6243d40878511017e3c2402190f707f6017487840d180322ac202ec051008e3a0c137806300322ac411e8093214e283426d940e8087014405f8f091fa23e8c87a810f097214440f980370142079c35882730d8a429c02e831501ee1f143e191690f3a1ee40ab90f10a0a2c3c24780d1003204fc021900482af481c9bc40bf80a23f4487a85111f46043c05086b1044a43dc0db80bf096a055a0dbc0511fa23e8c87a810f21e226ec2829129161d02fe02890f51d0606dc11b823b214e0c6432693cd27560b441d9800d240e133c05f41b780a23f4428886b1036e429c12d84e4844b186c31f8249098a1a52110c05d062a27ca0dbc05d062a27da0bfc17f21e106d620582d2814f029c1ae418f847e016c180876283130144125824521ee102c847417fa2ea4a4c0c7885e82af481c479413180a24182081c25d214d029e02890f7036a1874878406980a208fc12590a7046643da02ac05126e61d64010802b00160a9c82c950e809301449b18051055a0acc15c8f6a8057014440983ef00560df431881a108e21dac216828f0092003402191f509de1a1c1dc85d5035a0f6408186db0682023c034805523fe16a4390818905f901a61b78152809301441f7802b06fa1a2431881a108e20a343b5842d061a0124364828f23ea13bc34383b90baa0fd409882e1035a08ac258834100d201841ec82250892318c32c82211162492c398817f091a337c67182bf03c208bc6734049837a0ed437e815702a647d427785a9036d00ae00d86a50c6201240de86ff07de111c028854b005607cc34481bc809301441f786310c0e01241f9802b07be029c16c43f38ed6111a024c76b00920fbc31886db0dca111c02886070c02160c2a6802b07e602b411582d885df0144177443580165342012c051004910ce1ba83c8884701443bc43f1896a493a004c30b00110f8e03285bc86e309a423e4197983e3094a6c8c22831f15f42c340b7809a1052047c05124c2416404782e50b4e006c28a842304c60f0c2278011001e0fbc36880cb087a10cc925876b089a063a047d0590036014428a87190e26142c33485a70e62498429e85e9017210d4374876b0db6023c0d084710baa10b405b81ad07e207941b883c10786065c4248340811f169c00d85150e261c64028850b0cd210d4227842307c6003c00883c3077e023c9258eb9091110d61cb834688670144219800b01de13c459b94b51e7d10ce15384eb1e7d10be26482a48853098c184441f8a7e19d20fcc05103f1105e028843487fb3ad424a8ff887cb06440c9892e83b7076c78790fd098644020edc1db1e1a131487f41db8982076a1dac7170e3e06f21c9c3e5104a31821c8c3b5072612b21c7c38f0722423a0efc3af125a077a1f9c5810a9611ea199c26f061105d6199817487bf151ca73414d829a069449a414d91b62ee20a5c14d02950f36620800b1c010b1e1638aaa877737dc0058c36854714c415143af96ce2dec21f8b90873f014422082a4802b1c7c38b801503790e5e04983ba8613024c184408186a20ebc3c8808081cb031c2ed89eb25e6120c07243878b32020c52d80f8870731140778c2486c3431c77784c321910d7e0f781f310790bcea3a85d4858b0e7c17942ad855a3e3a13ed1270f121a0c13e42c183c20b14540922705810b162ce801d160a0b148d180c0858b0b148e28ade858b05ec065839707910b0631080c103961c242ab8891229a48dc56f9405232a47145688aed0fde2a5a151c5db018e188c2c4813910ea0e0a150c2a30541025e9df8096854f0f7c1e6413780be0d4406089370016021c3454081870e04dc58680811735024e049805106be0d84211429d80960ff213fc27f277a249a0e1c6ff03860bda0fcc1ab0ee9070e00a872083571d7c20f4137870e19b404380c0812719e404940c99bd214c46f54093826e489c1ec8137244e024c0e184ef0192002c028835f0dd20e6c0778c3f151a03ac073413786be014406484ef038604dc0d581e5004a1ba425d41ab86be01441538093063607e40bb91cb242a06ac14e4137801604da153c0c90016024c028835f0fd6) (ReplayFast.packedGroup 6 0x430c17d867f003200c435882110c860cf41268269008500e6028801d21aa0064018804f05a63e8c01d90a70c8609a40318fd12a4e043405088070f7200e2031c05100af018403c403b80a200c41698fa3008a007486a80191d06094c03281cf281e218c2d684b509ae43dc8788619273622a441381511fa208540b5803a809f0074018840d25d1010e12a8aa6803b00c400e84290591007602880312186098c00e403980a200640188aab001600e200ec051026200642f1804f1e12010c00e9373156d013e028803102620c2433f801900ae429c321824d009e3f4202bc031008a14fca08404380a200c4098830905ba3e8c741803d0216429c7e8832311ee14f40ea8106807b014400c803105ba26040518fa28073033c01c938921e100660288031003208dc01e805d1f46010c7e8813100ae043c87a82370a7e081a02bc051046e006418480431fa200c41648057218500f60288019006200f403182c92185018e0288031003208dc0218fd100ba3c247d1810b00af0c44049884c807b08dc184401980a208dc01890d500ae0064784824b031243dc169845e803301440188057009643540218fd1046e07bc358803d039e0274853824121ee06d4270809721ea0064494403d8062015c9988051033208dc01880570096018c86a80430d623a0c861803d21ee09048538065141a124ca22403d80a2064c8028199046e00c402b804b00c6506c87d80431fa23a0c317840b033a05bc78d84dd1432205487884b50079015e028803100ae3c241b880510062010c7e890d51f46043402b8f0900d218bc87b88d9214e019403cc0d520c101a611b834280af01440218fd121aa3e8c08682a5060a08dc0188059049608fc01690f7214e18bc326832b1206080c0289005046e010c7e88fa3014200c40f786b1109a0a2414581bd00ae0e9c1b1405780a243ac25c90e103da04b43cc87c301ea071413f876123a1010e02882370062010c784808900ae435403482a480af014401880431e1202247d1823700ae01e478b90a706120b24861867f01460c2c14188191156026c4f090ea81370144427407980a2010c784803101123e8c016823721ee090c853832322ce2ec41cc822d218617dc87590e107f242e40f5867f014650ec1878acf050e27c480280790f762052044c051046e022402e90d48113014411b824b19da43da035cced0061017618482dc808700c411b8045016e509a01dc32d141900c6028908f008600c401d805d1e12018403583d50fd602cc18e853d020901ae02882371d061a8487b823d027501760288249048a08ec02e403b80a2010c01d83d500d601be9bf8f0880d7014403590a7007601bc028871480d7014401d8043107a00c429e806a80df014401d83d521aa00c48478a1d199e01ba01dc05120c2014401d8f09008600c404d809f0fd6015c04480a5214e016c1f58677108243ac1898219101a22ac22488b521ed0296028841d1d060ac202bc0510c8618fc02b408980a200c4044805100763c248478573100622a430d8043013e1fac059809b006214f429f8667020a130c778800d21e2493c87d409f80a2026c01d8f090062010c847809f00de0b343fd90c30702429c29e81f6813f14f406d409b80a20bd401d8f0900860c8c85393a300620c7440688ab218619fc19390eb116a022637590f68077014484780430f7a401401d83330062022425a84e121ee186c31f89b48113014405f403180a2010c84786b121ea00c47848061013e02943de826f01120ccc80290f70076186c31f923b100622a433384b5097e026c02390f0814b014402180311e120f54052810300a2010c0188f0921aa0f54056908f21ee010418080b7250212d41578278816f01442db40a580a20292056c05104ea02962db8680813f0144847809f21aa20f4123823921ee0984853409f80a208dc8478e830f7a022487b823d214e07c41918bb1276a442432b83ab074e0ec40d481990fd6027403582ed2a850226028806109c602243f580412a6a17b2044c06101660c743bb9441225a211404e405da1aa015e87b8f17214d00c6028908f00ba00c402890f521ee186c4e7403180a2017402b90d521ea010c8478f17214e08ec018809f218500c6028823b00620e0404487fb02f64e3c312908521f5027e028827121ea0b347d18119011b1d2c555405d80a2015c86a805d04e20c22044c30b2746202c3d9867f00b6023404485330e0d017635886ec80af1ac41a286f100a2010c1a2883d00ae429c1b5806a80af01441a283d5211e091487a811d0062136425a84c121e218b402692070939010e028908f1fa2010c02e90d5060a015c7848245014a43d42889059013e208c40f87ff114e17bc9c740a580a23f4402e90d500ae3c24088908f048a00c402c8043014a05ec0c78089214e1ebc3fe812f00dd02960288fd100ba435402b8f090222423c021883d015a030405280b707d2014480281470a521882097c05100ba43547e880571e12010c41e80b721e207ec87b864d04be108c3158749083d029602890d5048a08d4037c0510ae607f487b84d521e1015e028805d21aa010c847806f014a015c03290a704721c3c40387fd025e07f4878906109ae552430f90fb071e4012097c0510082105441e40a580de010c02e86b10dde09d4350406f8ace0176028804300ba)) (q (ReplayFast.packedGroup 6 0x59c0e5863103d100be60e8b87005e07145c38c1d1be24b940f9c36f1bd900be3ac948b005e366a0cdc185033507c66fb8c99160647d409284af1a3637f20c6c01b0205050e35b931a81770634005814319c607c48fa8cdf02f62aac19280bb19c20b1c0e48ce502060f3a0a1c18d001647d41658cdf155607c4a3d8ce119ca03960a180e483e306340058aab03e22d1c2d48ce123ea337c2f292270a7a312467182bb1a36264466c41f1831a002c67487590176059c08081cd030a0154672418d979606341908bd4831b2f2c2468bcf23ea2f3405d81cb02ce04041d083e10e120da45e9411180ce016426080a08083010402280f48183044406084c5031a01420f6c0f50712022a09dc1ed012604ec377801b03e104ee0f6808f0126006c338866902760a2c09641f18d921b0c09641ed811e2d5a02dc39503ba0dea019cefd21ca439c7cc90a321d2141c02d803283d7436c77a84c321ad07a63b2827c80a3014426841e780a20b920eec051085d074e02884a0839f01441c941c780a20d7a0dbc05105b50636028818c834301440d041b580a20db20d7c051054106a602882f283470144224419d80a20e6a0cdc05104f50666028829283270144285418f80a2113a0c4c051072105fe02883ec82f30144244416f80a20ba206fc05101bd0426028810882d701441d1415f80a20d6a0abc051040105460288d12828f014439f413f80a2074a09dc05108bd04c60288454825f014452e412d80a20e2a08ac051054904460288784821b0144767410380a21b42080c051069d03d602883d481b7014469740d780a252ca06ac05105d5034e028943c81a3014476f40cf80a24db2060c05126dd02fe0288f7e816f014447440b580a20df2058c0511c8502b60288f728153014472240a780a2391a052c0511f35028e0288f9c81430144867409f80a21dd204dc0511f49025e02887ea811b014476a408b80a220f2044c051200101f60288e7e80f30144759407180a2400a037c0511d0101ae02883fe80d30144869406780a24342032c0511f3d018e0288e9280c30144782405d80a23e2202cc0511de5015e0288f2e809f0144200404b80a20fe2021c051035a11441ff403d80a211fc08982a8807716a40cd4039843e06ba019c243006500de518800b132500c61d0815f0126252a00ec1c71dfe47d40b389370062002c160801d0db60f62018c0510d2e2a144838a87069e0e840d18620803b078449083a102cd00660288710800737cc57e8c931bd227445c4400180a2000c00090f9003a078477f86cd003100760288003001601f49b98a8c8033014400182c1020e182c7e8400380a2006400190d5000243e400e8f090222045c7e88fa30a3e00b602880a901b22d7c025833510790076028801d00820064001853f20b223e413482b6803b014400c800321aa000487c8fa3054a04343df8fd08033014400190d521ea046c7d181151fa20474037400380a2000487c801d1e121b8400190f6800f0144429400380a200b47e880610006429c3208007000243e4194803100323e8c8308841016243ac01c908f0fd600dc30d923b0f46200c454826f0cce12d40ee809c80730144164826521860c1c0bc400780a2000487c80191f46000c8538237000e423c37186e121ea481c08c92931e1241840ca8066805b014400c8fa3000200b487c403180a200647d1800121f20c2400e8f0904ca1fac2028fd1005b043c42a401d80a200647d1800121f2046442a401980a2000487c86e100a20064784801d211e04c400090f90daa430c00190a721ee416402882430ae61fec20d85f303d2216c7e8401d84c6017200cc13100823fa4a9a400780a2000487c823d0dc243da001c00300a2000437190f88007014400090f900e23c2432990f502260ce47e84001803a159c000830904c600c2000c051003a43d401880031f4600e4000811900ae3c22000c051007200c4741802d1e12011400090a70076094c0e7940f21aa2ec42d6832301a650da000c051006200b4784801900020994046400180a200b478480031f46006401890d506020d74411882110121ee43878001000e09a41bb80ce805b01440018fa3003a43d400c803100ea00b402190a7007a435426c84b5098245d4878403d80a200c4164803d2185010e028803900063e8c00e801900621ac401d90d50592093c78b83231762430c55393b50cae0c3c05a90eb02ee010c22d86b7156d010e028801d21ea43dc01883fb02fd00ee02880390006007400c80310d620d141528101065a00ec18190eb03b2418201dc21b154d00e602880031f46007487a801900621ac47e880a10a22043c11090a700723c2402c894921860b2486a83050df617c436f403983de011412980d08007014401882dd003a1ac40018f090de200c4136806a8007014401882dd21aa0b4c86182fb003a43d400c811d22ee0d7400180071046207c3d883810116429c262885d21ed007602880391e12007486a803b022e3e8c0888fd101520aac018403b80a200e4784801d21aa0064018803b04d609448538301143a106c40f80a6807700640464039806209a40288043214e00ec030801d21aa00e4861867f054a00c402286b90d4212d426b90f721e2186414e82268087014400e8039054a3a0c06b403b80a2007401c82a51d0604ec0288fd121aa) (ReplayFast.packedGroup 6 0x1bd2022c045031e2d5a037c54b00b711c45ab403b8a7a00ec0ca8384807714f490392d31fd500ce0c388f8801300ec5ab84230e3600240a991f51322034c04e8137006613ac03c8e871d6e3af40d88507081e307a019d1f501a6054c065800b01de00cc59b818318861544044403b96ae108c38d800902a61c6438480cb0276006c3388357030e016c0ee80f5025a194417783bf122a074c2c6815b22fe264400e924b03ae075409f803309d60ff433e81df081e490c6e34033801603bc2038c1a801300cc8fa800880672d5c1e184230e8e025c8fa8b5708461c6409d801b1fe200464c881990535002601783c30b5e05ec5ab84230e32032c09d80f7078201bc03a8359041a074c00887b71d722644005834b0176087c23081db03d600cc371803b06ce0d840428f151e263a5478680091dc501d65ab83c1078604ec04b8991043a2d5c1e080f70786032c09d80bb00de264410f8461058901be1e180bb019604ec0f0917f23ea489c0928991005e11943058107007202140ca8ea680bf079c05f4043806a1a3c0ba829a80770c241644037818213a4017402d982a002c6e2402b8b9e027a013c0370016009c0168eff0075009e015803700162fec021843100be01bc29f802f07762a2c251802728ee069c0b4807480df00dc005803a80bf00dc005803b00de017c358802b006e002c5fd804301e60eec98d888b0ff22a2c69887a500eb04cc8ca8c0a80df00dc00583bb0a622a2a02fc02b006e002c5fd804301e60eec90384f3079a175c8fa802f094614bc16b84830b22220c44288730aaa142415a84c6808700dc0058bc300de00ea01bcb03184a00dc0218c98806f00dc0f18b8f23ea30941dd80c7005635c401788bf01ca0f34903853d005a0156076856d05bd00de6129255079a00dc01685e7077600bc063853d099500de1dd8c2524aa0f342ec802b1ae219840178003028a0604702402b805600dc06a402b87060eec00e84ef005a13cc8fa802f012600ac09980370016176c0638e0503e2489c5c788c103e60f345ab83cb025e06cc19781c0805b30f40058dfc805700b402a8c25068a37dc2ed805f19321144436815d171e2c0c6fe80c723ea00bc0a2859901060f34691859d090215848e4875f132200ac04f405f80aa30940e28b0300870f646fb85db0a7a14fc6fe802f05460404700402d80be002c91981e100be002c6fb8093005a48cc70280c7008613dc6fe807f1932114419f828920b23e543c08f8a8087017c0058df7018e024c021802d2466381407180751932067c03f945b1bfa1e0429e90dc80eb038c02f800b1bee024c02192331c0a114443680ff171e37f403a84f31a22228c28b802f0f0214fc86c4075818e1f2443a80f923d24d947ed802f01c601d424085a50a7e3c8490a407f8b122f82021c05f001647d445f402d80be002c6fb802d2466010c64c86cf1bfa0aec0f04077a3ea00ba021c05f001637dc16080770a62010a03bc02d20b2017c0058df7019a024c7c786db0ebe027a021c6cf1bf900b602f800b1bee1b3c6fe86c901260a2435880371606031c2989463193206b4228804300fe1d9c0fa8115005a04d202fcc2500ab002c919803b81de3112001c05f1dfe0324037802f00060794094803b003a05cc0658055079a01dc1178abb1b4202140744055803a04044ae8054800703240378003025326ac02a8c9680073bfc0648003007728a402a8dfa800700bc25180c9003a05cc03789d100062aec2e68623020201d40ad813900760f4a001ceff23fe000a080c0c70b12120c43a9470819301bc064802e81d30ef405d40c9983e3bfc61084f30a5e128c5dc80cb184a2a04a15822f111630043fc9195280a303c6988bf080df471491380cb0791017e00d81008063021405d402f806224e4017800b00de30444bf805f0eb2347c5f981cd0336059a018c06f005e002c608802f003a017c77f850101d653943fa881d084e0714037875902ce00c40e686b10d9a0a0418b8d7480bf017c017800b186101be4c8805f005e002c6188c291dfe48cc280842117e624e421882811505017e077802f926e30740178ded1bd2031c02f84af0b261c34a989367083203a202fc06f1922017c9138b8680bf00bc6f68c1d011e05ec0a980c91b360efc02f809d02be03a64c88dc0819330740178ded144248dc3848514805f16742a380c91be201bc648802f183a28840748177079604bca3d81931bd2140439e92fb030244f41a283490ca22d5c37740e980de32449138a2102060f22064cc1d144203246f6805582ce05bc0c2805481932884080406f819237b4510806f020237c2064c1c5183a04946f485010292188a037c02f01d230740cf81c51d8e1fd48f783d9024a14b46f481430a0100be6b4813b1ad203240498df1005e489c0ae806f1b8211440d6899102f21d7c82c802100860a3c05c81a9147e45240d0402f983a03246f485db1be235a449c819f005e16a42f28afb024a14b4280856f057613cc2b881cd0ea211ca064cd691442032c0f494050396059c2578dc11b3618c4094883b127101be3a985df183a06945c3802f192237a40ae85db15f6140406484f324264bbc20784690fc6366c3c0884b08ae01ba0f9c7530bbe06942088c5320b21f8c058884a805f00bc6e0875f183a2e1c0e280210e12465c0f941e988a6))) (q (q (ReplayFast.packedGroup 6 0x39a00bd293031a005c1e492930c7645d42cf820503de00841eb8d268043001c0b54017a5260de4131801703de014c31d8205252645d41bc8021299600cc022802902ce045438b83bd247a012434794ef008d012602992930042532c019839d0ddd011e29d83b480534d2c0c5837904a2532c1ce803303de4fdc59e859f005202ac0578a3f05ee12a462d864f0ddd011692a92928067001c5ab402183224a4c409805306f245d400b8033078609441318057269a00841e18057077a001c3ac875f00d619cc19b83310b560f9400e4033a5260de440981ef002e001c0a5826300660b9c2114033800e016c059806a802f011c0da80170c6e156c0aa9206802f108c82a84d7240e1562003c017000e00cc211809f0eba1d7c48a81ec802f001c02280490d120a64007801700be47d404c405f800e011402486890532017c0ca85e880bf16942d488988093416401980b50c6a11b40034045800e017c0199059008a416401980b500f20a3c02480cf0342001c36d813b23ea0014013802f01720ee433183f7017605e412e888880931b9482c8033000e1034022c0650091001e0198007008a027c211875d0ebe0e241cf81ec808b001c0198115068e001c019811501ea071c04f84230eb606ac31c8193001e082c01fc66b072d001e01f86a50d52001c00e80330036106420991f5000a023c017905900f201bc43083b5240e1b94022822300d100fe0038413083247d4002808f007e01be017801d1842307c0cb82a718460a7c0e440698176009c1a980850811017e31a846c80670c24131809300ca017c1148033013d017e82c805e80cf5004005931080cb0194017801d0a6614d4002816d1be5019629691f280c31674041853109e6196c02c88850f9a21e4a47850d090e1ac41d6405d8b7600ba02cccc30fc24a240be40578956025403983c880a3128c1b9404f976a002c63a403d9b1a002c5ff4007a0b2001a012cbf7001635b2006c53f005d001e0128007012e01440498346800f001c02886e9001900962148050801b1b9c027400780a20034000830920b2001c03182c304c60232003d05900a20c240068007004a41640288309046e0034000834705ea0c6418d831f063a02b4052809b037e015a012d05900a20c2400e800d021600f4131819d004a0c74420840508ee01ba01ec00d20b201440038308801b014404986e90dce00f406e948127ba00342d289e504ae08c2028d059003a04fc0288115016607e2028c01d027e017402880b5084a068c0224051803a0164028807d022e02a2028c01d00c2016402e86e5039e14fc017917500a2130c08b80a280c3007431a813f0d1202cc1d281ab05320cc400281a9035a4afc107405980b2018c1aa828480a30164028806880bb0184032806702320172032c11d022e0192030c05900c2046c031403d807a013c0db9207252500f605d804f012600f490381b5001a003c0028104807b013c0c3801d0126481c82c9293007a01d406f819d0226043c0314075a7ba003c109403d807a017a037c01d018a04ac153406b96ae045202dc4030039014626180a0809f13a4028802e80772bf40418b88807332540058bbe806f47d40014035965e002c5c44033942a016a015cc3f001637fa002c005225a00ba002c4b506d600ac00280370116025c82c803280570dac29e9207000a00dc04b853d00564a9402684a705fd00c600e8031005d00aea34802f000a00dc0458093012e3bfc29e926100561794978809f004e15ec2d4875f0a4e14945a1905910821b840dc81db010202ec24c8663023e03c475d4005800a07bc01b853d0846073431c837e800b14f401b8005006a0a7421486f1080a045201ac53d006e17942bd802b0a4d001629e926123ea00d401c84f9003a00ec13682670556001201dc62f0cea1d54325852a807314f492f8526806b14f401c85e50b5217ac37086c70d8218bc01b852303de079407d81d105e200d4155811480730dac01c91f50c5e14f49308037022a099c33a802b26f500e629e803712161bca01bc53d006e1b6426f842b0a7a00dc36c85eb09be00e40ec92071dfe11944b38b570ebe17941d2857b0a4a174402780da807314f401b85e509c614f425280370db214f42f2857b0a4a17442e785790072016c03540398a7a00dc2f285790db215ec29285cf09f644b4017920729021b9c00e803902222d5c82c8147016d00e6a408b5702a241640d780b5031211ac0d88217076d00de77f853d0076464c01792072902014403a80370dba137c16785eb108200740ed85e524c20f642bd85a903a214942e7806b0932087c08f83af0096370c2088b56806f14f41ec80370a7a17ac01c803b03b2007497b8004806f14f401d9193240e520437a85e50af62d5c2258036807314f437a86c70d0600ec8c99207290200bc0ed80390bca49842bd85a900de035c0fa81bd089618d401b406f80ea14f401d9193005e481c77f8499043e047c1d7849b009628941b240398a7a1bd42f585e50af615fc01c806f265a149a037c54b0c1e17ec363852303a20a5c2ea404b8a6a039201cc53d0bca16a4930803b2326481ca40802f03b601d477f803900de10cc025407581264b6a027c04f00d60dd42334045916209dc05d403b808a00ec82c83e6808b2d5c02280750dba1b3c03cc0b50342016a03ac53d0666) (ReplayFast.packedGroup 6 0x1400380390052071401d884524aa0034010803d05ad004e03b800f800a001c01c8029003a00fc16b8083110a00f4010859d00b1001e002801d01de004c01380070066012402a807702ce01043ad875d057a00d4015801505ae2214445803d0aaa1fe401691e324aa16741e583b50176003c33581870006539429486ef0322042407386150dae0a4200ac013004e01dc00e80ef0066059c01a8535000a00ac15e80550e1201243ad810d01c603ac07680e7004a489c8e58031005e019c0b18023008600b400180ba802703bc002801d019600ac0098031002a03ac91380e6802b005c06580ef006a001401582bd05ae005401ec883226e00f44e34017819603bc0098031006a0074002802b0a62003409d88450782041c1d484f508ce3f52009c07701de032c15e8013002b040c0164013803a03bc0658911006900469198014801f005c019804b01a2024c3858047001e004c2ce801100a5012e07a808b009a441201fc0290a6200e2000c001086d00ee000885880730004610403780023002016c001188500a60008c1e804b00045fe40218002308a00fc001165500660008c26801700045f8400980022ee2001c71f007e0082000c03b0016000401680090b3a001c00d804b006601542f283cb025e00841cb81090cd6193405d941b026200a400c40018006176c004859d000a01dc019804f0092179400a8751003a14b40d2840f018e158c00087e30fce007c05380b1109617d427f803902820b8a00fc0090b3a01dc99380d9003e015a001c0090036040c2ce8007000a17a401b8033009e012402a801d03c60f2c0978417002a070c0638003081e118c2d58093072e029408491050675000e001800b004a0a8c63440578012167499c814f07e214a2029d343264e025a004c0090077103c02040098036000c005803b00aa002403b8033009e058400a8417034a18e402b801d0126012c06392c91add00ee05e805300b600eca9880268083013c00a403b803a002c001813b1ad6001401d84eb02a60104298800d00e1016e001800b023e04ec6b74053800a007402d922700a5016e1e2800d0b22013c02a8a4f0029014e005895301fa37ea025c00b012600b2022d1950029010e04385990cc63ba409340418006002c5b38d6f009635aa01ec70900a900ee09d802580060092016cd6b0006307a014c6e5034601048824015808600540148103004d00a601b802901de00ec0219207001a166400e808302f60dbc002802d008a14c460780030bb6031c02e8d23090214a409c80530f921f5c3f181210122483c071813d0079014e021803b003a481c00680830b32011460785db000a00b40638d23090214a409c8003006e00a4688948f0d66018404185991a46121429884f32492016c435887110e6127c003850d02b20be2021c045003a00dc014803b00be03bc607804b00ed00ee01d8037005100ee01d800d078a010a01dc043000a00b42518045244e014c01e877b003a00ec2d5838c80a7010c077800500a60114016806300be15049138c0f0bb6007401d814d05a9018e0218c0f0006017400a801d0546320c0f180c280bf305c0058dc680bb2fbc0058d6280b714cc1c34057800e05fa004c007001101560198422809f001c4c84047896a125a022cdc30016304a021cb7b00162ca201dc941190500e65c5800b166100d66fc800b187100c62488b90805f368c0058c0c8053372c0058c1a802b28440058976800700ec0188029008e001401c800b145237cc01a83d105ea11940708003000e47d40e68b57005e1d742118165020e00549568dfb09063f4a01dc0350052011c002802b0ea600c401c85e1001637cc17a80e1171606ec1b78dfa806b00a40038005132200b2018c00523ea00a4913801d0016140c0178b8b1be6031c0258dfb0b92189c031843508322642014c035017600a48fa801d01da031c1a68030806b001c01a800305ea26448fa8b57039a061c0ab81b9021a108c0e3875b052e07fc33581c30e42189ca1a86ef06de045430a8042806f001c0b740358052000c00e80ed018e0efc05d834d23ea00c600e8531006200bc091924105ad00a600e80030016011c6fc8029000e26448fa8045244e370c017888b00760f6c299820914aa009c1df80ba8053002c0238df902e2067c49d80768007002c01b80350b52468c17a80030a1e00740838055009e039c0b8802900a614fc530802e80ab0bd4001850f020e119c00e800b00aa110c3d287f523de015c6fc86b700a623ba02bc0ed0a620b7c0068fd480ab000c00e819f01da002c6ce8da30bb613cc35b805300f63aaa014c2f508ce03b4027817100523462001c07700aa000c002802a800712d4005800280ab0074005877b000a37cc29a80c7006a12d417a805503c623845af92551bf601b495d4055801600146f980c71b3e1114395805305ea182c01c819f29a605a4477945b0fe60c0491a40358016011c002803500aa37fc6cf8df300a61cac22291f5005e166402b8dfb240e14b400e80c70a062f1c3eb87dd11e21f3c3c18295090d015e00580051be6012c00e4055808e002c02a8d9d1bf21cac22280530d6e1e0c47a91ef0089015601a8077003a031c02a4035808e00140058b71172200d45c5805314c201da029c7510093001c0e64047801600da022d1f500ba0072014c4450886)) (q (ReplayFast.packedGroup 2 0xc0028007007200744e8800f0012038c22e4003800e001400e8013000204ec03b80070026038c0028039003a03ac0049227003e000400c801b005200fc01387250066012402a810d0eb61c248e5803702c6008c0108003008602ea009c077000e004c00f800d0012006400280390052007468d8040801b) (q (ReplayFast.packedGroup 1 0x222c00f87f9001a00241178d31008a00da008c0030196009c2cb80070052001401c801d0022501401b87270026007c913800901d605a421c80508027) (ReplayFast.packedGroup 0 0x770006032c0138005000e00e4014801d0022000400582d7001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32342 : (runProg 6 (evenMask 217) (s32342,get4 s32342 0) p32342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7258,(R u1 Z3 1)⟩,⟨Z922,Z4478,Z922,Z922⟩,⟨Z1517,(R (R Z5128 u78 78) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2511 113),(R Z5776 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z158,Z3680,Z7429,Z158⟩,⟨Z1064,(R (R (R Z4758 u72 72) u78 78) u96 96),Z1064,Z1064⟩,⟨Z1731,Z5257,Z1731,Z1731⟩,⟨(R u49 Z2700 49),Z6569,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3934 u96 96),Z7803,(R Z347 u72 72)⟩,⟨Z1155,(R (R Z4862 u72 72) u96 96),Z1155,Z1155⟩,⟨Z1950,(R Z5421 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4156 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1313 26),Z5006,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2232 107),Z5566,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3220 64),Z6966,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7309 u16 16),(R u65 Z29 65)⟩,⟨Z968,(R Z4554 u96 96),Z968,Z968⟩,⟨Z1572,(R (R Z5150 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R Z5836 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,Z7507,(R u1 Z195 1)⟩,⟨Z1097,(R Z4781 u72 72),Z1097,Z1097⟩,⟨Z1784,Z5282,Z1784,Z1784⟩,⟨(R Z2757 u56 56),(R Z6732 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4010 u72 72) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R Z4902 u72 72),Z1179,Z1179⟩,⟨Z2035,Z5455,Z2035,Z2035⟩,⟨(R Z2996 u90 90),Z6872,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z625 45),Z4194,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1384 u28 28),(R Z5035 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2271 107),(R Z5666 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3325,Z7004,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7334 u16 16),(R u65 Z62 65)⟩,⟨Z996,Z4620,Z996,Z996⟩,⟨Z1588,(R Z5180 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2579 49),Z6054,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3800,Z7600,Z256⟩,⟨Z1113,(R Z4804 u72 72),Z1113,Z1113⟩,⟨Z1850,Z5318,Z1850,Z1850⟩,⟨(R u120 Z2816 120),(R Z6764 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4047 u72 72),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5480,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3052,Z6909,Z3052,Z3052⟩⟩,⟨⟨Z696,Z4243,Z696,Z696⟩,⟨(R u92 Z1449 92),(R Z5067 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2309 45),(R Z5708 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3382,(R Z7059 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z7366 u16 16),(R u65 Z115 65)⟩,⟨Z1025,(R Z4736 u72 72),Z1025,Z1025⟩,⟨(R Z1620 u96 96),Z5219,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2644,(R Z6242 u16 16),Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3860,Z7701,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1135,(R Z4840 u72 72),Z1135,Z1135⟩,⟨Z1882,(R (R Z5374 u96 96) u102 102),Z1882,Z1882⟩,⟨(R u120 Z2873 120),Z6797,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4096,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u120 Z1234 120),Z4963,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2203 u110 110),Z5531,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3143 109),(R Z6930 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4337 u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1490,(R Z5093 u78 78),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5737,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3439,(R Z7177 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R Z7293 u16 16),(R u1 Z11 1)⟩,⟨(R Z931 u90 90),Z4486,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1521,(R Z5132 u78 78),Z1521,Z1521⟩,⟨(R u113 Z2515 113),(R Z5793 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z162,Z3686,Z7453,Z162⟩,⟨Z1070,(R (R Z4762 u72 72) u78 78),Z1070,Z1070⟩,⟨Z1749,Z5261,Z1749,Z1749⟩,⟨(R u113 Z2714 113),(R Z6715 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z3979 u72 72) u78 78),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1160,(R Z4870 u72 72),Z1160,Z1160⟩,⟨Z1964,Z5425,Z1964,Z1964⟩,⟨Z2946,Z6852,Z2946,Z2946⟩⟩,⟨⟨Z592,(R Z4164 u78 78),Z592,Z592⟩,⟨(R u26 Z1317 26),(R (R Z5013 u96 96) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2239 107),Z5576,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6973,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R Z7314 u16 16),(R u65 Z34 65)⟩,⟨Z980,(R Z4562 u96 96),Z980,Z980⟩,⟨Z1576,(R (R Z5157 u78 78) u102 102),Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z5861,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7541,(R u65 Z221 65)⟩,⟨Z1101,(R Z4788 u72 72),Z1101,Z1101⟩,⟨(R u107 Z1818 107),(R Z5289 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6742,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4020 u72 72) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1184,(R Z4910 u78 78),Z1184,Z1184⟩,⟨(R Z2046 u111 111),Z5461,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3015 43),Z6886,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4213 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1390 92),Z5044,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5674,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3337,Z7012,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3599,(R Z7339 u16 16),(R u65 Z66 65)⟩,⟨Z1005,(R Z4640 u102 102),Z1005,Z1005⟩,⟨Z1592,(R Z5198 u96 96),Z1592,Z1592⟩,⟨(R u113 Z2603 113),Z6069,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3814,Z7607,Z263⟩,⟨Z1122,(R Z4810 u72 72),Z1122,Z1122⟩,⟨Z1859,Z5324,Z1859,Z1859⟩,⟨(R u120 Z2820 120),(R Z6771 u16 16),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u26 Z478 26),Z4056,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1204,(R Z4944 u102 102),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5487 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u92 Z3093 92),Z6914,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z747 u16 16),Z4254,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R Z5074 u78 78),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u109 Z2322 109),(R Z5714 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,Z7104,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,Z7402,(R u65 Z125 65)⟩,⟨(R u92 Z1029 92),(R Z4742 u72 72),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1627,(R Z5225 u96 96),Z1627,Z1627⟩,⟨(R u120 Z2659 120),Z6314,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z308,Z3864,Z7708,Z308⟩,⟨Z1142,(R Z4846 u72 72),Z1142,Z1142⟩,⟨Z1886,(R Z5381 u96 96),Z1886,Z1886⟩,⟨(R u120 Z2882 120),Z6803,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4122 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1258 26),Z4973,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2212 43),(R Z5542 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3151 109),Z6938,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1497,(R Z5099 u78 78),Z1497,Z1497⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R Z5753 u96 96) u102 102),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3455,(R Z7182 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7298 u16 16),(R u65 Z21 65)⟩,⟨Z936,(R Z4514 u96 96),Z936,Z936⟩,⟨Z1527,(R Z5139 u78 78),Z1527,Z1527⟩,⟨(R u113 Z2521 113),Z5804,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,Z3707,Z7458,Z167⟩,⟨Z1083,(R Z4770 u72 72),Z1083,Z1083⟩,⟨Z1771,(R Z5268 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2725 113),Z6720,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z359,(R Z3990 u72 72),Z359,Z359⟩,⟨Z1164,(R (R Z4877 u72 72) u102 102),Z1164,Z1164⟩,⟨Z2006,(R Z5444 u96 96),Z2006,Z2006⟩,⟨(R Z2967 u62 62),Z6858,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4168 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u26 Z1327 26),(R Z5020 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2244 43),(R Z5655 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3271 64),Z6977,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z7320 u16 16),(R u1 Z38 1)⟩,⟨Z985,(R Z4578 u96 96),Z985,Z985⟩,⟨Z1580,(R Z5164 u78 78),Z1580,Z1580⟩,⟨(R u113 Z2553 113),Z5983,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,Z7571,(R u65 Z231 65)⟩,⟨Z1105,(R Z4792 u72 72),Z1105,Z1105⟩,⟨(R u107 Z1830 107),Z5297,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2787,Z6752,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),(R Z4027 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1188,(R Z4914 u78 78),Z1188,Z1188⟩,⟨Z2053,(R Z5466 u96 96),Z2053,Z2053⟩,⟨(R u107 Z3033 107),Z6895,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4220,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1394 92),(R Z5058 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2297 45),(R Z5681 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7024,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7346 u16 16),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),Z4650,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1612,Z5208,Z1612,Z1612⟩,⟨(R u113 Z2613 113),Z6118,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3820,Z7654,Z269⟩,⟨Z1126,(R (R Z4816 u72 72) u96 96),Z1126,Z1126⟩,⟨Z1870,Z5334,Z1870,Z1870⟩,⟨Z2828,Z6780,Z2828,Z2828⟩⟩,⟨⟨(R Z507 u78 78),Z4076,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1212,Z4952,Z1212,Z1212⟩,⟨Z2175,Z5496,Z2175,Z2175⟩,⟨Z3105,(R Z6920 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z752,Z4322,Z752,Z752⟩,⟨Z1466,(R Z5081 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z5722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3397,Z7141,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,Z7414,(R u65 Z130 65)⟩,⟨(R u92 Z1033 92),(R Z4748 u72 72),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5234,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),Z6414,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z318,Z3880,Z7778,Z318⟩,⟨Z1146,(R (R Z4851 u72 72) u102 102),Z1146,Z1146⟩,⟨Z1890,Z5389,Z1890,Z1890⟩,⟨(R u120 Z2889 120),Z6812,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4132 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1280,(R Z4992 u96 96),Z1280,Z1280⟩,⟨(R u43 Z2218 43),(R Z5548 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z6943,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4379,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1506,(R (R Z5105 u78 78) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2491 49),(R Z5760 u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7191,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7303 u16 16),(R u65 Z25 65)⟩,⟨Z959,(R Z4524 u102 102),Z959,Z959⟩,⟨(R u26 Z1536 26),(R Z5145 u78 78),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2525 49),(R Z5820 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3713,Z7475,(R Z189 u72 72)⟩,⟨Z1093,(R Z4775 u72 72),Z1093,Z1093⟩,⟨(R Z1779 u102 102),(R Z5274 u96 96),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2744,Z6725,Z2744,Z2744⟩⟩,⟨⟨Z366,(R Z4004 u72 72),Z366,Z366⟩,⟨Z1175,(R Z4886 u72 72),Z1175,Z1175⟩,⟨Z2021,Z5448,Z2021,Z2021⟩,⟨(R u126 Z2983 126),Z6864,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4186 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1371,Z5026,Z1371,Z1371⟩,⟨(R u43 Z2251 43),Z5662,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3319,Z6984,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7327 u16 16),(R u1 Z42 1)⟩,⟨Z990,(R Z4592 u102 102),Z990,Z990⟩,⟨Z1584,(R (R Z5171 u78 78) u102 102),Z1584,Z1584⟩,⟨(R u113 Z2557 113),(R Z6037 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7584,(R u65 Z239 65)⟩,⟨Z1109,(R Z4799 u72 72),Z1109,Z1109⟩,⟨Z1841,Z5313,Z1841,Z1841⟩,⟨(R Z2809 u56 56),Z6758,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(R Z4039 u72 72),Z459,Z459⟩,⟨Z1193,Z4922,Z1193,Z1193⟩,⟨(R u112 Z2080 112),(R Z5473 u102 102),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3042 107),Z6904,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z692 u16 16),Z4228,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1404,(R (R Z5063 u78 78) u96 96),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z5690,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,Z7044,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z7351 u16 16),(R u1 Z89 1)⟩,⟨Z1021,Z4672,Z1021,Z1021⟩,⟨Z1616,Z5213,Z1616,Z1616⟩,⟨Z2626,Z6197,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3842,Z7661,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1131,(R Z4823 u72 72),Z1131,Z1131⟩,⟨Z1877,(R Z5363 u96 96),Z1877,Z1877⟩,⟨(R u120 Z2867 120),Z6787,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4083 u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1222,Z4957,Z1222,Z1222⟩,⟨Z2179,(R Z5522 u96 96),Z2179,Z2179⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6926 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z758,(R Z4329 u96 96),Z758,Z758⟩,⟨Z1477,(R Z5088 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2336 45),(R Z5729 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3433,(R Z7173 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z147,Z3674,Z7419,Z147⟩,⟨Z1042,(R (R Z4753 u72 72) u78 78),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5250 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z3886,Z7791,Z340⟩,⟨Z1150,(R Z4858 u72 72),Z1150,Z1150⟩,⟨(R u109 Z1931 109),Z5400,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2893,Z6823,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),(R Z4148 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1302 u90 90),Z4999,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2226 107),Z5558,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6962,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u26 Z894 26),Z4398,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,(R Z5109 u78 78),Z1513,Z1513⟩,⟨(R u113 Z2507 113),(R (R Z5767 u96 96) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,Z7230,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7259,(R u1 Z4 1)⟩,⟨Z925,Z4480,Z925,Z925⟩,⟨Z1518,(R Z5129 u78 78),Z1518,Z1518⟩,⟨(R u113 Z2512 113),(R Z5778 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z3682,Z7430,Z159⟩,⟨Z1065,(R (R Z4759 u72 72) u78 78),Z1065,Z1065⟩,⟨Z1742,(R Z5258 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3962,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1157,(R (R Z4865 u72 72) u96 96),Z1157,Z1157⟩,⟨Z1955,Z5422,Z1955,Z1955⟩,⟨(R u113 Z2934 113),Z6849,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4158 u78 78) u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u26 Z1314 26),Z5009,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2233 107),Z5569,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3237,Z6967,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7311 u16 16),(R u65 Z30 65)⟩,⟨Z969,(R Z4556 u96 96),Z969,Z969⟩,⟨Z1573,(R (R Z5151 u78 78) u96 96),Z1573,Z1573⟩,⟨(R u49 Z2530 49),Z5840,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3724,Z7514,(R u1 Z200 1)⟩,⟨Z1098,(R Z4783 u72 72),Z1098,Z1098⟩,⟨(R u43 Z1789 43),Z5284,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2759 u62 62),Z6736,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z376,(R (R Z4011 u72 72) u96 96),Z376,Z376⟩,⟨Z1180,(R Z4905 u78 78),Z1180,Z1180⟩,⟨Z2038,(R Z5456 u102 102),Z2038,Z2038⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z627 45),Z4196,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1385 u28 28),Z5036,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5671 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3326,Z7005,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7335 u16 16),(R u65 Z63 65)⟩,⟨Z999,(R Z4624 u102 102),Z999,Z999⟩,⟨Z1589,(R Z5182 u78 78),Z1589,Z1589⟩,⟨(R u49 Z2588 49),Z6065,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z258,Z3810,Z7601,Z258⟩,⟨Z1114,(R (R Z4805 u72 72) u102 102),Z1114,Z1114⟩,⟨Z1853,(R Z5319 u102 102),Z1853,Z1853⟩,⟨(R u120 Z2817 120),(R Z6766 u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z472,(R Z4048 u72 72),Z472,Z472⟩,⟨Z1200,Z4931,Z1200,Z1200⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5481 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z3063 64),Z6910,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4244,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1459 92),(R Z5070 u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2310 45),(R (R Z5709 u96 96) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z7367 u16 16),(R u65 Z116 65)⟩,⟨(R u92 Z1026 92),(R Z4739 u72 72),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1621 u96 96),Z5221,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2648,(R Z6250 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z300,Z3861,Z7703,Z300⟩,⟨Z1138,(R (R Z4841 u72 72) u102 102),Z1138,Z1138⟩,⟨Z1883,(R Z5375 u96 96),Z1883,Z1883⟩,⟨(R u120 Z2876 120),Z6798,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4100,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u120 Z1240 120),Z4965,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2204 u110 110),(R Z5532 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3145 109),Z6933,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u112 Z810 112),(R Z4338 u102 102),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1492,(R (R Z5094 u78 78) u102 102),Z1492,Z1492⟩,⟨(R u112 Z2479 112),Z5740,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,(R Z7179 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7294 u16 16),(R u1 Z18 1)⟩,⟨Z932,Z4488,Z932,Z932⟩,⟨Z1522,(R Z5135 u78 78),Z1522,Z1522⟩,⟨(R u113 Z2517 113),(R Z5795 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z164,Z3688,Z7455,Z164⟩,⟨Z1072,(R (R Z4765 u72 72) u78 78),Z1072,Z1072⟩,⟨Z1754,Z5262,Z1754,Z1754⟩,⟨(R u113 Z2718 113),Z6716,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,(R (R Z3980 u72 72) u78 78),Z354,Z354⟩,⟨Z1161,(R Z4873 u72 72),Z1161,Z1161⟩,⟨Z1965,Z5428,Z1965,Z1965⟩,⟨(R u26 Z2956 26),Z6853,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4165 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u26 Z1324 26),(R Z5014 u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2240 107),Z5585,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6974,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3563,(R Z7316 u16 16),Z35⟩,⟨Z981,(R Z4564 u96 96),Z981,Z981⟩,⟨Z1577,(R Z5158 u78 78),Z1577,Z1577⟩,⟨(R u113 Z2550 113),Z5953,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,Z7567,(R u65 Z225 65)⟩,⟨Z1102,(R (R Z4789 u72 72) u96 96),Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R Z5291 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2773 120),(R Z6748 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4024 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1185,(R (R Z4911 u78 78) u96 96),Z1185,Z1185⟩,⟨(R Z2047 u111 111),Z5463,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3018 43),Z6888,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4214 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1391 92),Z5046,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2276 107),Z5677,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3339,Z7013,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7341 u16 16),(R u65 Z67 65)⟩,⟨Z1008,(R Z4645 u102 102),Z1008,Z1008⟩,⟨Z1609,Z5202,Z1609,Z1609⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3816,Z7608,Z265⟩,⟨Z1123,(R Z4812 u72 72),Z1123,Z1123⟩,⟨Z1862,Z5326,Z1862,Z1862⟩,⟨(R u120 Z2821 120),(R Z6772 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,⟨Z1206,Z4946,Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5488,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u92 Z3094 92),(R Z6917 u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z748 u16 16),Z4256,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R Z5078 u78 78) u96 96),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u109 Z2323 109),(R Z5716 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,Z7109,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,Z7403,(R u65 Z126 65)⟩,⟨(R u92 Z1030 92),(R (R Z4743 u72 72) u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u64 Z1629 64),(R Z5227 u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2661 120),Z6350,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z309,Z3866,Z7772,Z309⟩,⟨Z1143,(R Z4848 u72 72),Z1143,Z1143⟩,⟨Z1887,(R Z5382 u102 102),Z1887,Z1887⟩,⟨(R u120 Z2885 120),Z6806,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4124 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1260 26),Z4976,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u43 Z2213 43),(R (R Z5543 u96 96) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3189 126),Z6940,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4366,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R Z5101 u78 78),Z1500,Z1500⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z5754 u96 96),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3456,(R Z7184 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7300 u16 16),(R u65 Z22 65)⟩,⟨Z941,(R Z4516 u96 96),Z941,Z941⟩,⟨(R u26 Z1530 26),(R (R Z5140 u78 78) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2522,Z5806,Z2522,Z2522⟩⟩,⟨⟨Z176,Z3708,Z7459,Z176⟩,⟨Z1089,(R Z4772 u72 72),Z1089,Z1089⟩,⟨Z1772,(R (R Z5269 u96 96) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2726 113),Z6722,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,(R Z3992 u72 72),Z360,Z360⟩,⟨Z1166,(R (R Z4880 u72 72) u102 102),Z1166,Z1166⟩,⟨Z2017,Z5445,Z2017,Z2017⟩,⟨(R u126 Z2973 126),Z6859,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4178 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5021 u102 102),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2245 43),Z5656,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),Z6978,(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R Z7321 u16 16),(R u1 Z39 1)⟩,⟨Z986,(R Z4580 u96 96),Z986,Z986⟩,⟨Z1581,(R (R Z5165 u78 78) u102 102),Z1581,Z1581⟩,⟨(R u113 Z2554 113),Z5998,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7572,(R u65 Z232 65)⟩,⟨Z1106,(R Z4793 u72 72),Z1106,Z1106⟩,⟨Z1833,Z5300,Z1833,Z1833⟩,⟨Z2801,Z6755,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1189,(R Z4915 u78 78),Z1189,Z1189⟩,⟨Z2056,(R Z5467 u96 96),Z2056,Z2056⟩,⟨(R u107 Z3035 107),Z6897,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4222 u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),(R Z5059 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2298 45),(R Z5684 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7027,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7347 u16 16),(R u65 Z71 65)⟩,⟨Z1018,Z4652,Z1018,Z1018⟩,⟨Z1613,Z5210,Z1613,Z1613⟩,⟨(R u113 Z2614 113),Z6121,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z272,Z3823,Z7655,Z272⟩,⟨Z1127,(R (R Z4818 u72 72) u102 102),Z1127,Z1127⟩,⟨Z1873,Z5337,Z1873,Z1873⟩,⟨Z2831,Z6781,Z2831,Z2831⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4080,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1213,Z4954,Z1213,Z1213⟩,⟨Z2176,Z5498,Z2176,Z2176⟩,⟨(R u45 Z3121 45),(R Z6923 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z753,Z4324,Z753,Z753⟩,⟨Z1467,(R Z5082 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z5724,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,Z7145,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z7415,Z139⟩,⟨Z1034,(R Z4750 u72 72),Z1034,Z1034⟩,⟨Z1678,Z5247,Z1678,Z1678⟩,⟨Z2674,Z6418,Z2674,Z2674⟩⟩,⟨⟨Z320,Z3881,Z7782,Z320⟩,⟨Z1147,(R Z4852 u72 72),Z1147,Z1147⟩,⟨(R u45 Z1892 45),(R Z5391 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6820,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4142 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1292,Z4993,Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R Z5550 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z6950,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4380,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1507,(R Z5106 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2495 49),(R (R Z5761 u96 96) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,Z7193,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7305 u16 16),(R u65 Z26 65)⟩,⟨Z960,Z4532,Z960,Z960⟩,⟨(R Z1543 u62 62),(R Z5147 u78 78),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u49 Z2526 49),(R Z5822 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3715,Z7479,(R Z190 u72 72)⟩,⟨Z1094,(R (R Z4776 u72 72) u102 102),Z1094,Z1094⟩,⟨(R Z1780 u102 102),(R Z5276 u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2753,Z6726,Z2753,Z2753⟩⟩,⟨⟨Z369,(R Z4006 u72 72),Z369,Z369⟩,⟨Z1176,(R Z4888 u72 72),Z1176,Z1176⟩,⟨Z2022,Z5451,Z2022,Z2022⟩,⟨(R u126 Z2984 126),Z6869,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z613,(R Z4187 u78 78),Z613,Z613⟩,⟨(R Z1381 u28 28),Z5028,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2252 43),(R Z5663 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3320,Z7001,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7328 u16 16),(R u1 Z43 1)⟩,⟨Z992,Z4596,Z992,Z992⟩,⟨Z1585,(R Z5172 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2558 113),Z6041,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3793,Z7597,Z244⟩,⟨Z1110,(R Z4801 u72 72),Z1110,Z1110⟩,⟨Z1847,Z5315,Z1847,Z1847⟩,⟨(R Z2810 u56 56),Z6759,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4040 u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1196,(R Z4927 u96 96),Z1196,Z1196⟩,⟨(R u120 Z2081 120),Z5474,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3044 107),Z6905,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4232,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1412,(R Z5064 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z5692,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3375,(R Z7053 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7362 u16 16),(R u1 Z91 1)⟩,⟨Z1022,Z4692,Z1022,Z1022⟩,⟨Z1617,(R Z5214 u102 102),Z1617,Z1617⟩,⟨Z2628,Z6198,Z2628,Z2628⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3854,Z7662,(R (R Z296 u72 72) u102 102)⟩,⟨Z1132,(R Z4825 u72 72),Z1132,Z1132⟩,⟨Z1878,(R Z5365 u102 102),Z1878,Z1878⟩,⟨(R u120 Z2869 120),Z6788,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z512,(R Z4084 u96 96),Z512,Z512⟩,⟨(R Z1223 u56 56),(R Z4958 u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2195,Z5525,Z2195,Z2195⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6927 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4330 u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1487,(R Z5090 u78 78),Z1487,Z1487⟩,⟨(R u45 Z2338 45),(R Z5731 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R Z7174 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3675,Z7420,Z150⟩,⟨Z1044,(R (R Z4754 u72 72) u78 78),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5251,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),Z6438,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z3887,Z7792,Z341⟩,⟨Z1152,(R (R Z4859 u72 72) u96 96),Z1152,Z1152⟩,⟨(R u109 Z1936 109),Z5402,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2902 49),Z6824,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,(R (R Z4150 u78 78) u96 96),Z565,Z565⟩,⟨(R Z1304 u90 90),(R Z5002 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2228 107),(R Z5560 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z6963,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z900 26),Z4472,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1514,(R Z5112 u78 78),Z1514,Z1514⟩,⟨(R u113 Z2508 113),(R Z5768 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7239,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7261,(R u1 Z5 1)⟩,⟨Z928,(R Z4482 u102 102),Z928,Z928⟩,⟨Z1519,(R (R Z5130 u78 78) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2513 113),(R Z5787 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z160,Z3683,Z7435,Z160⟩,⟨Z1067,(R (R (R Z4760 u72 72) u78 78) u102 102),Z1067,Z1067⟩,⟨Z1743,Z5259,Z1743,Z1743⟩,⟨(R u113 Z2712 113),Z6713,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z3976 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1158,(R (R Z4867 u72 72) u96 96),Z1158,Z1158⟩,⟨Z1956,(R Z5423 u102 102),Z1956,Z1956⟩,⟨(R u113 Z2937 113),Z6850,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4160 u78 78) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1315 26),Z5011,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z5571,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3255,Z6968,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7312 u16 16),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4558 u96 96) u102 102),Z970,Z970⟩,⟨Z1574,(R (R Z5154 u78 78) u96 96),Z1574,Z1574⟩,⟨(R u49 Z2531 49),Z5842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,Z7534,(R u1 Z206 1)⟩,⟨Z1099,(R Z4784 u72 72),Z1099,Z1099⟩,⟨Z1807,(R Z5285 u102 102),Z1807,Z1807⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6739,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4012 u72 72) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1181,(R Z4906 u78 78),Z1181,Z1181⟩,⟨(R Z2043 u111 111),Z5457,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u43 Z3005 43),Z6884,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z628 45),Z4198,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1387 92),Z5039,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5672 u102 102),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3327,Z7006,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R Z7336 u16 16),(R u65 Z64 65)⟩,⟨Z1001,(R Z4626 u102 102),Z1001,Z1001⟩,⟨Z1590,(R Z5191 u78 78),Z1590,Z1590⟩,⟨(R u49 Z2591 49),Z6066,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3811,Z7602,Z261⟩,⟨Z1115,(R Z4806 u72 72),Z1115,Z1115⟩,⟨Z1856,Z5320,Z1856,Z1856⟩,⟨(R u120 Z2818 120),(R Z6767 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4050 u78 78),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1201,Z4937,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5482 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3076 u28 28),Z6911,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z5072 u78 78),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u45 Z2311 45),(R Z5710 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3385,Z7078,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7377 u16 16),(R u65 Z117 65)⟩,⟨Z1027,(R Z4740 u72 72),Z1027,Z1027⟩,⟨(R Z1622 u96 96),Z5223,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2650 u56 56),Z6298,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z304,Z3862,Z7705,Z304⟩,⟨Z1139,(R Z4842 u72 72),Z1139,Z1139⟩,⟨Z1884,(R Z5376 u96 96),Z1884,Z1884⟩,⟨(R u120 Z2878 120),Z6800,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4112,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1248 u72 72) u96 96),Z4967,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2206 u110 110),Z5539,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3147 109),Z6934,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z4339 u102 102),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1493,(R Z5095 u78 78),Z1493,Z1493⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z5742,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3452,(R Z7180 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨(R Z933 u90 90),Z4492,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),(R Z5137 u78 78),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2518 113),Z5799,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z165,Z3690,Z7456,Z165⟩,⟨Z1076,(R (R Z4767 u72 72) u78 78),Z1076,Z1076⟩,⟨Z1755,Z5265,Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z6718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,(R Z3982 u72 72),Z356,Z356⟩,⟨Z1162,(R Z4875 u72 72),Z1162,Z1162⟩,⟨Z1967,Z5430,Z1967,Z1967⟩,⟨(R u26 Z2962 26),Z6856,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4166 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u26 Z1325 26),(R Z5015 u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5653 u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R Z3262 u111 111) u128 128),Z6975,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7317 u16 16),(R u1 Z36 1)⟩,⟨Z983,(R Z4566 u96 96),Z983,Z983⟩,⟨Z1578,(R Z5159 u78 78),Z1578,Z1578⟩,⟨(R u113 Z2551 113),Z5978,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,Z7569,(R u65 Z226 65)⟩,⟨Z1103,(R Z4790 u72 72),Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z5292,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6749,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4025 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1186,(R Z4912 u78 78),Z1186,Z1186⟩,⟨Z2049,(R Z5464 u96 96),Z2049,Z2049⟩,⟨(R u107 Z3028 107),Z6889,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4215 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1392 92),Z5055,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2277 107),Z5679,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7344 u16 16),(R u65 Z68 65)⟩,⟨(R Z1014 u28 28),(R Z4647 u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1610,Z5205,Z1610,Z1610⟩,⟨(R u113 Z2605 113),Z6073,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3817,Z7652,Z267⟩,⟨Z1124,(R Z4814 u72 72),Z1124,Z1124⟩,⟨Z1864,(R Z5330 u96 96),Z1864,Z1864⟩,⟨(R u120 Z2822 120),(R Z6773 u16 16),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,⟨Z1207,Z4949,Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5491,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u92 Z3098 92),(R Z6918 u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4274 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5079 u78 78),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u109 Z2324 109),(R Z5717 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3394,Z7110,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7406,(R u65 Z127 65)⟩,⟨Z1031,(R Z4744 u72 72),Z1031,Z1031⟩,⟨(R u64 Z1634 64),Z5229,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2665 120),Z6402,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z310,Z3868,Z7776,Z310⟩,⟨Z1144,(R (R Z4849 u72 72) u96 96),Z1144,Z1144⟩,⟨Z1888,Z5384,Z1888,Z1888⟩,⟨(R (R u120 Z2887 120) u128 128),Z6809,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4126 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1261 26),Z4978,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2214 43),(R Z5544 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3191 126),Z6941,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1501,(R Z5103 u78 78),Z1501,Z1501⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z5755 u96 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3458,(R Z7185 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7301 u16 16),(R u65 Z23 65)⟩,⟨Z957,Z4520,Z957,Z957⟩,⟨(R u26 Z1531 26),(R Z5141 u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2523 49),Z5815,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z177,Z3710,Z7463,Z177⟩,⟨Z1090,(R Z4773 u72 72),Z1090,Z1090⟩,⟨Z1777,(R Z5270 u96 96),Z1777,Z1777⟩,⟨Z2731,Z6723,Z2731,Z2731⟩⟩,⟨⟨Z363,(R Z3996 u72 72),Z363,Z363⟩,⟨Z1167,(R (R Z4882 u72 72) u102 102),Z1167,Z1167⟩,⟨Z2018,(R Z5446 u102 102),Z2018,Z2018⟩,⟨Z2975,Z6860,Z2975,Z2975⟩⟩,⟨⟨(R u92 Z608 92),(R Z4180 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5022,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2246 43),Z5657,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,Z6979,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7323 u16 16),(R u1 Z40 1)⟩,⟨Z988,(R Z4586 u96 96),Z988,Z988⟩,⟨Z1582,(R (R Z5166 u78 78) u102 102),Z1582,Z1582⟩,⟨(R u113 Z2555 113),Z6002,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7573,(R u65 Z233 65)⟩,⟨Z1107,(R Z4796 u72 72),Z1107,Z1107⟩,⟨Z1837,Z5302,Z1837,Z1837⟩,⟨Z2804,Z6756,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z446 65),(R Z4037 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,(R Z4918 u78 78),Z1190,Z1190⟩,⟨Z2062,(R Z5470 u96 96),Z2062,Z2062⟩,⟨(R u107 Z3037 107),(R Z6901 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z677,(R Z4224 u102 102),Z677,Z677⟩,⟨Z1397,(R Z5061 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z5686 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z7031,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3618,(R Z7349 u16 16),Z87⟩,⟨Z1019,Z4664,Z1019,Z1019⟩,⟨Z1614,Z5211,Z1614,Z1614⟩,⟨(R u113 Z2616 113),(R Z6170 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z273,Z3825,Z7656,Z273⟩,⟨Z1128,(R Z4819 u72 72),Z1128,Z1128⟩,⟨Z1875,(R Z5353 u96 96),Z1875,Z1875⟩,⟨Z2833,Z6784,Z2833,Z2833⟩⟩,⟨⟨(R Z509 u90 90),(R Z4081 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1215,Z4955,Z1215,Z1215⟩,⟨Z2177,Z5507,Z2177,Z2177⟩,⟨(R u45 Z3124 45),(R Z6924 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z755,Z4326,Z755,Z755⟩,⟨Z1468,(R Z5085 u78 78),Z1468,Z1468⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z5725 u102 102),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3401,Z7146,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z7417,Z141⟩,⟨(R u92 Z1035 92),(R (R Z4751 u72 72) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5248 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2678,Z6422,Z2678,Z2678⟩⟩,⟨⟨Z321,Z3884,Z7783,Z321⟩,⟨Z1148,(R Z4853 u72 72),Z1148,Z1148⟩,⟨Z1913,(R Z5394 u102 102),Z1913,Z1913⟩,⟨(R (R u120 Z2891 120) u128 128),Z6821,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4144 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1293,(R Z4994 u102 102),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R Z5551 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z6959,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4382 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1509,(R (R Z5107 u78 78) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2505 49),(R (R Z5762 u96 96) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7200,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7307 u16 16),(R u65 Z27 65)⟩,⟨Z962,Z4544,Z962,Z962⟩,⟨(R u126 Z1554 126),(R (R Z5148 u78 78) u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2527 49),(R Z5825 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3716,Z7483,(R Z192 u72 72)⟩,⟨Z1095,(R Z4777 u72 72),Z1095,Z1095⟩,⟨Z1781,Z5278,Z1781,Z1781⟩,⟨(R (R Z2755 u56 56) u62 62),Z6727,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z372,(R Z4008 u72 72),Z372,Z372⟩,⟨Z1177,(R Z4891 u72 72),Z1177,Z1177⟩,⟨Z2028,Z5453,Z2028,Z2028⟩,⟨Z2986,Z6870,Z2986,Z2986⟩⟩,⟨⟨Z618,(R Z4188 u78 78),Z618,Z618⟩,⟨(R Z1382 u28 28),(R Z5030 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z5664 u96 96) u102 102),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3321,Z7002,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z7330 u16 16),(R u1 Z44 1)⟩,⟨Z993,Z4600,Z993,Z993⟩,⟨Z1586,(R Z5175 u78 78),Z1586,Z1586⟩,⟨Z2575,Z6042,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3794,Z7598,Z247⟩,⟨Z1111,(R Z4802 u72 72),Z1111,Z1111⟩,⟨Z1848,Z5316,Z1848,Z1848⟩,⟨(R Z2811 u56 56),Z6760,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z463,(R Z4045 u72 72),Z463,Z463⟩,⟨Z1197,Z4928,Z1197,Z1197⟩,⟨(R u120 (R u112 Z2083 112) 120),Z5475,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨(R u107 Z3045 107),Z6906,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4241,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1447 92),(R (R Z5065 u78 78) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2306 45),Z5695,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R Z7056 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7363 u16 16),(R u1 Z100 1)⟩,⟨(R u92 Z1023 92),Z4728,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1618,Z5215,Z1618,Z1618⟩,⟨Z2636,(R Z6234 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3858,Z7675,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1133,(R Z4838 u72 72),Z1133,Z1133⟩,⟨Z1879,Z5367,Z1879,Z1879⟩,⟨(R u120 Z2870 120),Z6790,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4088,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1224 u56 56),Z4959,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2201,Z5526,Z2201,Z2201⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6928 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4331 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1488,(R Z5091 u78 78),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5732,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3436,(R Z7175 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,Z3677,Z7425,Z152⟩,⟨Z1045,(R (R Z4756 u72 72) u78 78),Z1045,Z1045⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5252,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2692 49),Z6442,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z343,Z3888,Z7797,Z343⟩,⟨Z1153,(R (R (R Z4860 u72 72) u96 96) u102 102),Z1153,Z1153⟩,⟨(R Z1939 u102 102),Z5407,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2921 113),Z6831,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4152 u78 78) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1305 u90 90),Z5003,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2229 107),(R Z5563 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3213 64),Z6964,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z906,(R Z4474 u96 96),Z906,Z906⟩,⟨Z1515,(R Z5114 u78 78),Z1515,Z1515⟩,⟨(R u113 Z2509 113),(R Z5771 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7246,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7263,(R u1 Z8 1)⟩,⟨(R Z930 u90 90),(R Z4484 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1520 26),(R Z5131 u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2514 113),(R Z5790 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z161,Z3684,Z7442,Z161⟩,⟨Z1068,(R (R Z4761 u72 72) u78 78),Z1068,Z1068⟩,⟨Z1744,(R Z5260 u102 102),Z1744,Z1744⟩,⟨(R u113 Z2713 113),Z6714,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3978 u72 72) u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1159,(R (R Z4868 u72 72) u102 102),Z1159,Z1159⟩,⟨Z1962,Z5424,Z1962,Z1962⟩,⟨Z2942,Z6851,Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4162 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u26 Z1316 26),(R Z5012 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2238 107),Z5574,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6971,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R Z7313 u16 16),(R u65 Z32 65)⟩,⟨Z971,(R (R Z4560 u96 96) u102 102),Z971,Z971⟩,⟨Z1575,(R (R Z5156 u78 78) u96 96),Z1575,Z1575⟩,⟨(R u49 Z2532 49),Z5851,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7535,(R u1 Z213 1)⟩,⟨Z1100,(R Z4785 u72 72),Z1100,Z1100⟩,⟨(R u107 Z1815 107),(R Z5286 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2769 126),Z6740,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4016 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1182,(R Z4909 u78 78),Z1182,Z1182⟩,⟨(R Z2044 u111 111),Z5458,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3009 43),(R Z6885 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4212,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1388 92),Z5041,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5673,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R Z7338 u16 16),(R u65 Z65 65)⟩,⟨Z1002,(R Z4628 u102 102),Z1002,Z1002⟩,⟨Z1591,Z5193,Z1591,Z1591⟩,⟨(R u113 Z2602 113),Z6067,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3813,Z7605,Z262⟩,⟨Z1121,(R Z4807 u72 72),Z1121,Z1121⟩,⟨Z1858,Z5321,Z1858,Z1858⟩,⟨(R u120 Z2819 120),(R Z6770 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4052 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1203,(R Z4942 u96 96),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5485 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u92 Z3087 92),Z6913,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R Z5073 u78 78),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u45 Z2312 45),(R Z5711 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3388,Z7098,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7399,(R u65 Z118 65)⟩,⟨Z1028,(R (R Z4741 u72 72) u96 96),Z1028,Z1028⟩,⟨(R Z1623 u96 96),Z5224,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2651 u56 56),Z6302,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z307,Z3863,Z7707,Z307⟩,⟨Z1140,(R Z4843 u72 72),Z1140,Z1140⟩,⟨Z1885,(R Z5379 u96 96),Z1885,Z1885⟩,⟨(R u120 Z2879 120),Z6801,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4120,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1255 26),(R Z4969 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2211 43),Z5541,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3150 109),Z6937,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1494,(R Z5096 u78 78),Z1494,Z1494⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z5751,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3454,(R Z7181 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7296 u16 16),(R u65 Z20 65)⟩,⟨(R Z934 u90 90),Z4512,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1525 26),(R (R Z5138 u78 78) u96 96),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2519 113),Z5801,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z166,Z3691,Z7457,Z166⟩,⟨Z1082,(R Z4769 u72 72),Z1082,Z1082⟩,⟨Z1756,Z5267,Z1756,Z1756⟩,⟨(R u113 Z2720 113),Z6719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,(R Z3984 u72 72),Z357,Z357⟩,⟨Z1163,(R (R Z4876 u72 72) u102 102),Z1163,Z1163⟩,⟨Z1996,Z5443,Z1996,Z1996⟩,⟨(R u26 Z2966 26),Z6857,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z602,(R Z4167 u78 78),Z602,Z602⟩,⟨(R u26 Z1326 26),(R Z5018 u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨(R Z3263 u111 111),Z6976,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7318 u16 16),(R u1 Z37 1)⟩,⟨Z984,(R Z4568 u96 96),Z984,Z984⟩,⟨Z1579,(R Z5162 u78 78),Z1579,Z1579⟩,⟨(R u113 Z2552 113),Z5982,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7570,(R u65 Z227 65)⟩,⟨Z1104,(R (R Z4791 u72 72) u102 102),Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z5295,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 Z2778 126),Z6751,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z429,(R Z4026 u72 72),Z429,Z429⟩,⟨Z1187,(R (R Z4913 u78 78) u102 102),Z1187,Z1187⟩,⟨Z2050,(R (R Z5465 u96 96) u102 102),Z2050,Z2050⟩,⟨(R u107 Z3031 107),Z6892,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4216 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1393 92),(R Z5057 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2278 107),(R Z5680 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3352,Z7023,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7345 u16 16),(R u65 Z69 65)⟩,⟨Z1016,(R Z4648 u102 102),Z1016,Z1016⟩,⟨Z1611,Z5207,Z1611,Z1611⟩,⟨(R u113 Z2612 113),Z6085,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3818,Z7653,Z268⟩,⟨Z1125,(R Z4815 u72 72),Z1125,Z1125⟩,⟨Z1866,(R Z5332 u102 102),Z1866,Z1866⟩,⟨(R u120 Z2823 120),Z6779,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4068,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1209,Z4951,Z1209,Z1209⟩,⟨Z2155,Z5493,Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R Z6919 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,(R Z4276 u96 96),Z750,Z750⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R Z5080 u78 78) u102 102),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,Z7112,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7411,(R u65 Z128 65)⟩,⟨(R u92 Z1032 92),(R Z4745 u72 72),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u64 Z1640 64),Z5232,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),Z6406,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z315,Z3875,Z7777,Z315⟩,⟨Z1145,(R Z4850 u72 72),Z1145,Z1145⟩,⟨Z1889,Z5387,Z1889,Z1889⟩,⟨(R (R u120 Z2888 120) u128 128),Z6810,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4130 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1270,Z4991,Z1270,Z1270⟩,⟨(R u43 Z2216 43),(R Z5545 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3202 126),Z6942,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4376,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,(R Z5104 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2490 49),(R Z5758 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7186 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7302 u16 16),(R u65 Z24 65)⟩,⟨Z958,(R Z4522 u102 102),Z958,Z958⟩,⟨Z1533,(R Z5142 u78 78),Z1533,Z1533⟩,⟨(R u49 Z2524 49),(R Z5817 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3712,Z7464,(R Z188 u72 72)⟩,⟨Z1091,(R (R Z4774 u72 72) u96 96),Z1091,Z1091⟩,⟨(R Z1778 u102 102),(R Z5271 u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2734,Z6724,Z2734,Z2734⟩⟩,⟨⟨Z365,(R Z4002 u72 72),Z365,Z365⟩,⟨Z1172,(R Z4883 u72 72),Z1172,Z1172⟩,⟨Z2020,Z5447,Z2020,Z2020⟩,⟨(R u126 Z2978 126),Z6863,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4185 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z5660,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7325 u16 16),(R u1 Z41 1)⟩,⟨Z989,(R Z4588 u96 96),Z989,Z989⟩,⟨Z1583,(R (R Z5169 u78 78) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2556 113),Z6034,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7574,(R u65 Z237 65)⟩,⟨Z1108,(R Z4798 u72 72),Z1108,Z1108⟩,⟨Z1840,Z5311,Z1840,Z1840⟩,⟨Z2807,Z6757,Z2807,Z2807⟩⟩,⟨⟨Z455,(R Z4038 u72 72),Z455,Z455⟩,⟨Z1191,(R Z4920 u78 78),Z1191,Z1191⟩,⟨(R Z2072 u56 56),(R Z5472 u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u107 Z3041 107),Z6902,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z688,Z4226,Z688,Z688⟩,⟨Z1403,(R Z5062 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z5687,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,(R Z7037 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7350 u16 16),Z88⟩,⟨(R u92 Z1020 92),Z4670,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1615,(R Z5212 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3830,Z7660,(R (R Z294 u72 72) u78 78)⟩,⟨Z1129,(R Z4820 u72 72),Z1129,Z1129⟩,⟨Z1876,Z5362,Z1876,Z1876⟩,⟨Z2839,Z6785,Z2839,Z2839⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4082 u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1218,(R Z4956 u96 96),Z1218,Z1218⟩,⟨Z2178,Z5521,Z2178,Z2178⟩,⟨(R u45 Z3125 45),(R Z6925 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z756,Z4328,Z756,Z756⟩,⟨Z1471,(R Z5087 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2334 45),(R Z5726 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z7149,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3672,Z7418,Z146⟩,⟨Z1038,(R (R Z4752 u72 72) u78 78),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5249,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨Z323,Z3885,Z7787,Z323⟩,⟨Z1149,(R Z4856 u72 72),Z1149,Z1149⟩,⟨(R u109 Z1930 109),(R Z5396 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6822,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4146 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1301 u90 90),Z4996,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2225 43),Z5556,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z6960,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z883,(R Z4384 u96 96),Z883,Z883⟩,⟨Z1510,(R Z5108 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2506 113),(R (R Z5765 u96 96) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7229,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7308 u16 16),(R u65 Z28 65)⟩,⟨Z967,Z4552,Z967,Z967⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z5149 u78 78) u96 96) u102 102),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2528 49),(R Z5827 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3719,Z7503,(R Z193 u72 72)⟩,⟨Z1096,(R Z4778 u72 72),Z1096,Z1096⟩,⟨(R Z1782 u102 102),Z5279,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6728,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4009 u72 72) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1178,(R Z4893 u72 72),Z1178,Z1178⟩,⟨Z2032,(R Z5454 u96 96),Z2032,Z2032⟩,⟨(R u126 Z2989 126),Z6871,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4192,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1383 u28 28),(R Z5033 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2270 107),(R Z5665 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z7003,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7332 u16 16),(R u1 Z45 1)⟩,⟨Z995,Z4612,Z995,Z995⟩,⟨Z1587,(R Z5177 u78 78),Z1587,Z1587⟩,⟨(R u49 Z2576 49),Z6050,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z3799,Z7599,Z251⟩,⟨Z1112,(R (R Z4803 u72 72) u96 96),Z1112,Z1112⟩,⟨Z1849,(R Z5317 u96 96),Z1849,Z1849⟩,⟨(R u120 Z2815 120),Z6761,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z466,(R Z4046 u72 72),Z466,Z466⟩,⟨Z1198,(R Z4929 u102 102),Z1198,Z1198⟩,⟨(R u120 (R u112 Z2092 112) 120),Z5478,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z3047,Z6908,Z3047,Z3047⟩⟩,⟨⟨(R Z695 u16 16),Z4242,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1448 92),(R Z5066 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2308 45),Z5697,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3380,(R Z7057 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z7364 u16 16),(R u1 Z104 1)⟩,⟨(R u92 Z1024 92),(R (R Z4733 u72 72) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1619 u96 96),Z5216,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2642,(R Z6238 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3859,Z7697,(R (R Z298 u78 78) u102 102)⟩,⟨Z1134,(R (R Z4839 u72 72) u96 96),Z1134,Z1134⟩,⟨Z1881,(R Z5373 u96 96),Z1881,Z1881⟩,⟨(R u120 Z2872 120),Z6794,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4092 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u120 Z1231 120),Z4960,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2202 u110 110),Z5529,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6929 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4332 u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1489,(R (R Z5092 u78 78) u96 96),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5735,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3437,(R Z7176 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z156,Z3679,Z7428,Z156⟩,⟨Z1063,(R (R Z4757 u72 72) u78 78),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5255,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2694 49),Z6458,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z346,Z3890,Z7798,Z346⟩,⟨Z1154,(R (R Z4861 u72 72) u96 96),Z1154,Z1154⟩,⟨Z1949,Z5419,Z1949,Z1949⟩,⟨(R u113 Z2924 113),Z6833,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4154 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1312 26),(R Z5004 u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2230 107),(R Z5565 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3216 64),Z6965,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z921,(R Z4476 u96 96),Z921,Z921⟩,⟨Z1516,(R Z5127 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2510 113),(R Z5773 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,Z7257,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32342 ok32342)
