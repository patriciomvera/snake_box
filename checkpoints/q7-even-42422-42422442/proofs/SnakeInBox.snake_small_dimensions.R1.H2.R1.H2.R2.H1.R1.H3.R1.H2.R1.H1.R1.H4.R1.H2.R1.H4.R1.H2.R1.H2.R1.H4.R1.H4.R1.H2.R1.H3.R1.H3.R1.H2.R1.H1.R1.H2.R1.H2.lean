import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s11946 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737953542169) (lf 3252619) (lf 12885540928)) (node (lf 1220629) (lf 140200551833775) (lf 286736) (lf 8707628904894762926116)) (node (lf 1026919682362613922) (lf 137453047988378) (lf 16643981328) (lf 1026919682362613922)) (node (lf 97318524477583) (lf 68727597867061) (lf 98967321215016) (lf 97318524477583))) (node (node (lf 11074084997) (lf 9224227823600260169882) (lf 3391803) (lf 9372081032898448162936)) (node (lf 954862087250813060) (lf 5302198343) (lf 878307492936286266) (lf 792724797640802342)) (node (lf 57728185999399) (lf 1990891) (lf 95667712540696) (lf 57728185999399)) (node (lf 32439284441139) (lf 8523800631) (lf 16912449580) (lf 32439284441139))) (node (node (lf 1122313) (lf 106115557187765) (lf 3359063) (lf 6936741460621285212172)) (node (lf 1269787) (lf 942163) (lf 1116976278524854288) (lf 1098976173398360114)) (node (lf 1044931881915941000) (lf 15638257863) (lf 138548666662936) (lf 1044931881915941000)) (node (lf 64325524332597) (lf 136905708437736) (lf 9372080992216517935150) (lf 64325524332597))) (node (node (lf 11476885643) (lf 69823216705583) (lf 3187075) (lf 6936741465019331723284)) (node (lf 253969) (lf 729111) (lf 1144009971319816208) (lf 253969)) (node (lf 33538124898317) (lf 15906726091) (lf 9371756724247253647390) (lf 33538124898317)) (node (lf 93696104703966975552176150) (lf 16980549821) (lf 9150449851752004452406) (lf 93696104703966975552176150)))) (node (node (node (lf 1597573) (lf 66524279021593) (lf 3391773) (lf 138551351017536)) (node (lf 5704687637) (lf 1581121) (lf 878307490654584856) (lf 8707655926492527198244)) (node (lf 100617059377319) (lf 778319) (lf 1144050653250650128) (lf 100617059377319)) (node (lf 131404458745999) (lf 134706483601589) (lf 837768490630152236) (lf 131404458745999))) (node (node (lf 13221601413) (lf 4094124085) (lf 3350935) (lf 6936723444023752441864)) (node (lf 10268893319) (lf 12101460469257547055112) (lf 13087801408) (lf 792726996664057898)) (node (lf 31338833158153) (lf 1990819) (lf 100065759117336) (lf 31338833158153)) (node (lf 102816485367955) (lf 17114783987) (lf 98967723868206) (lf 102816485367955))) (node (node (lf 83572078723204) (lf 1135012671898730676) (lf 3514795) (lf 6936768482219049484300)) (node (lf 12550660251) (lf 1744981) (lf 1116979577059786768) (lf 1062952873400696888)) (node (lf 129205167022219) (lf 15503777959) (lf 92369580261406) (lf 129205167022219)) (node (lf 93091568025198314593337364) (lf 16980598971) (lf 102266661453876) (lf 93091568025198314593337364))) (node (node (lf 1171471) (lf 69823216607263) (lf 3441021) (lf 1098959680723943444)) (node (lf 532497) (lf 2023575) (lf 12214255632) (lf 532497)) (node (lf 26941055082509) (lf 1639370194860933164) (lf 9371783745845017919518) (lf 26941055082509)) (node (lf 1107986125593821334) (lf 14093884496544902398014) (lf 138550679928886) (lf 1107986125593821334)))) (node (node (node (lf 1597575) (lf 94905178115550791936065562) (lf 3162411) (lf 14227767374)) (node (lf 99516071190661) (lf 12953559217) (lf 1144001175226703902) (lf 846766893926121508)) (node (lf 8486322024707295297670) (lf 1892581) (lf 92369177608216) (lf 8486322024707295297670)) (node (lf 26941055115281) (lf 134705544077493) (lf 1144014369366392876) (lf 26941055115281))) (node (node (lf 2617319431) (lf 8389107771) (lf 3424585) (lf 6272631652368769122316)) (node (lf 12282224791) (lf 1663115) (lf 16644595832) (lf 7010609518202224869418)) (node (lf 97318121824421) (lf 16443580645) (lf 9371783742546483036184) (lf 97318121824421)) (node (lf 1482805) (lf 16577781943) (lf 105564793733166) (lf 1482805))) (node (node (lf 5033517067) (lf 35738356244535) (lf 3178861) (lf 1062926485121597452)) (node (lf 10478164998019837231116) (lf 134704470204565) (lf 11274616848) (lf 10478164998019837231116)) (node (lf 1053944578863022218) (lf 13282128667113555558440) (lf 10603560990) (lf 1053944578863022218)) (node (lf 99517816152213) (lf 2072701) (lf 12080185396) (lf 99517816152213))) (node (node (lf 96217938911367) (lf 106115691307167) (lf 3383707) (lf 9002857866071852417044)) (node (lf 1368227) (lf 5973385241) (lf 12885426192) (lf 1368227)) (node (lf 59926672416781) (lf 139654017663150) (lf 10603839518) (lf 59926672416781)) (node (lf 31339772813337) (lf 1148555360443678910) (lf 9372080996614564446262) (lf 31339772813337)))) (node (node (node (lf 1597587) (lf 7010609527555859234970) (lf 3506485) (lf 9372081013107238862932)) (node (lf 810731505810817156) (lf 1663171) (lf 102265520603180) (lf 8560136017098110894116)) (node (lf 57727112241189) (lf 1876131) (lf 83568118562840) (lf 57727112241189)) (node (lf 11879694504) (lf 9298276040562678857908) (lf 12885426220) (lf 11879694504))) (node (node (lf 13355786375) (lf 8389140541) (lf 3391829) (lf 8560027917512914272268)) (node (lf 10268885140) (lf 129755929673868) (lf 711652306021711888) (lf 1044931877552980016)) (node (lf 128104984289445) (lf 16443547813) (lf 10201137176) (lf 128104984289445)) (node (lf 33538661834789) (lf 13872496543863466164280) (lf 136351119769646) (lf 33538661834789))) (node (node (lf 13624254603) (lf 69823350956087) (lf 3408249) (lf 8707908114877520871436)) (node (lf 104464276209806) (lf 1098995421161226388) (lf 360464) (lf 104464276209806)) (node (lf 59926672416811) (lf 7315742763) (lf 6715425577628246376478) (lf 59926672416811)) (node (lf 134702322458773) (lf 16980599029) (lf 139650057355316) (lf 134702322458773))) (node (node (lf 10134659219) (lf 105015911243935) (lf 3539327) (lf 8560036937906308562980)) (node (lf 29140078370853) (lf 1007643) (lf 589840) (lf 29140078370853)) (node (lf 59927477723149) (lf 16443662515) (lf 139648580960286) (lf 59927477723149)) (node (lf 66524816023607) (lf 2072825) (lf 138550948364346) (lf 66524816023607))))) (node (node (node (node (lf 1106053) (lf 66524816023605) (lf 3350935) (lf 116561118134336)) (node (lf 3556974613) (lf 140200551833759) (lf 1335312) (lf 792723698129174564)) (node (lf 1026913085091496068) (lf 8389369941) (lf 16912449552) (lf 1026913085091496068)) (node (lf 96218744414351) (lf 66528306045013) (lf 105564391079976) (lf 96218744414351))) (node (node (lf 13221568645) (lf 1548349) (lf 3440955) (lf 950362884863918092)) (node (lf 1237015) (lf 126457193447558) (lf 12483584058) (lf 8560081975002093977638)) (node (lf 57727112241161) (lf 1925315) (lf 9371729699350954491928) (lf 57727112241161)) (node (lf 63225610018867) (lf 16712130803) (lf 17046683692) (lf 63225610018867))) (node (node (lf 40134926016521) (lf 139100906021045) (lf 3490135) (lf 8707628891700623392780)) (node (lf 483355) (lf 1745107) (lf 1143997876691730448) (lf 8560136024794692288562)) (node (lf 32438747504683) (lf 15638257831) (lf 139648178307096) (lf 32438747504683)) (node (lf 64325255864357) (lf 8523849851) (lf 6863008549512073887796) (lf 64325255864357))) (node (node (lf 13624500363) (lf 69823216705567) (lf 3375485) (lf 792714902036152340)) (node (lf 532511) (lf 974871) (lf 12080021520) (lf 532511)) (node (lf 59927477723179) (lf 16846250155) (lf 100066161770526) (lf 59927477723179)) (node (lf 855784546461073558) (lf 16980484285) (lf 9371810780636921724982) (lf 855784546461073558)))) (node (node (node (lf 1138823) (lf 1531963) (lf 3490077) (lf 139650862661696)) (node (lf 99516071190675) (lf 4362592313) (lf 10939990040) (lf 801730897383931940)) (node (lf 100616656707719) (lf 1040479) (lf 711652306961285144) (lf 100616656707719)) (node (lf 8781505959783715651750) (lf 136905641205973) (lf 12080021548) (lf 8781505959783715651750))) (node (node (lf 11074183301) (lf 68723570860085) (lf 3440961) (lf 846751500763332616)) (node (lf 12282175639) (lf 12101532535098123534344) (lf 14228414548) (lf 6936768498711723900970)) (node (lf 57728185999397) (lf 8929278100447367282850) (lf 9150404799263056248856) (lf 57728185999397)) (node (lf 6863008549520194945170) (lf 16577880247) (lf 9371756733043346669614) (lf 6863008549520194945170))) (node (node (lf 92369178402950) (lf 138551150198964) (lf 3228003) (lf 8707655913298387664908)) (node (lf 12550627475) (lf 102762974726248130400632900) (lf 1134993975837704208) (lf 1098981670956531768)) (node (lf 837765199679471754) (lf 1908841) (lf 810734797835304990) (lf 837765199679471754)) (node (lf 103915996995749) (lf 17114816699) (lf 105565196386356) (lf 103915996995749))) (node (node (lf 43433863553039) (lf 106115691405495) (lf 3506557) (lf 7231970434992514236436)) (node (lf 319523) (lf 135254024700054) (lf 1144014369366392848) (lf 319523)) (node (lf 59926672416805) (lf 138554371817700) (lf 105563719991326) (lf 59926672416805)) (node (lf 1107989974220062870) (lf 14093884496544365527102) (lf 139650191573046) (lf 1107989974220062870)))) (node (node (node (lf 1204363) (lf 105016045559979) (lf 3244331) (lf 136353669906516)) (node (lf 117108257235077) (lf 106115624304816) (lf 1144001175226966046) (lf 1044925280483213348)) (node (lf 26940786663461) (lf 1925349) (lf 810731499300421656) (lf 26940786663461)) (node (lf 35737416605713) (lf 9298276040563618513108) (lf 12482723884) (lf 35737416605713))) (node (node (lf 9597689991) (lf 4362575925) (lf 3457353) (lf 6493992581253686394892)) (node (lf 6715326495144419672198) (lf 1663173) (lf 16912769148) (lf 8707709972986590625834)) (node (lf 97318121824393) (lf 15638241445) (lf 105563317338136) (lf 97318121824393)) (node (lf 33538930286643) (lf 9372063017957968363702) (lf 11677532206) (lf 33538930286643))) (node (node (lf 9597722763) (lf 35738356244527) (lf 3482023) (lf 8560136003903971360780)) (node (lf 1302559) (lf 134154714497220) (lf 1116985074618007568) (lf 1302559)) (node (lf 26941055131685) (lf 136355080093924) (lf 1116979577059901470) (lf 26941055131685)) (node (lf 103915996881045) (lf 14020088513050675216444) (lf 116560312827956) (lf 103915996881045))) (node (node (lf 95667109314694) (lf 140200686117023) (lf 3408255) (lf 6494001601647080685604)) (node (lf 1400995) (lf 8120901705) (lf 1116998268757737488) (lf 1400995)) (node (lf 33538124849165) (lf 139654017630382) (lf 116558836432926) (lf 33538124849165)) (node (lf 66524279136309) (lf 2089213) (lf 105565599039546) (lf 66524279136309)))) (node (node (node (lf 7158066364012550996100) (lf 9224227824150620029098) (lf 3359031) (lf 138555109113976)) (node (lf 954846693886673028) (lf 1613893) (lf 12080930868) (lf 8707709969688055742500)) (node (lf 31339370061863) (lf 1925351) (lf 10200907800) (lf 31339370061863)) (node (lf 12886352046) (lf 2023543) (lf 589868) (lf 12886352046))) (node (node (lf 11208351879) (lf 4094074925) (lf 3424597) (lf 8707601870102859120652)) (node (lf 84122707067016) (lf 12322920488879339913230) (lf 783709901133381648) (lf 1062946276330897456)) (node (lf 792726454291169416) (lf 15369543845) (lf 10201186328) (lf 792726454291169416)) (node (lf 64325524299827) (lf 13872496543863466033208) (lf 138550143057966) (lf 64325524299827))) (node (node (lf 10403045515) (lf 34638576148527) (lf 3424633) (lf 8781713105571002810380)) (node (lf 104464276177038) (lf 729171) (lf 136347495268368) (lf 104464276177038)) (node (lf 33538124898341) (lf 8255266859) (lf 6862999530218191224862) (lf 33538124898341)) (node (lf 846776247694688404) (lf 16980599021) (lf 102266795671606) (lf 846776247694688404))) (node (node (lf 10403094675) (lf 140200551866543) (lf 107212584452112) (lf 6494019616045590200356)) (node (lf 99517145063557) (lf 104576584825608356753915930) (lf 638992) (lf 99517145063557)) (node (lf 1433647) (lf 2007157) (lf 9372062969021915398174) (lf 1433647)) (node (lf 31339772715033) (lf 2072769) (lf 139650460008506) (lf 31339772715033))))) (node (node (node (node (lf 1138821) (lf 66524279119913) (lf 3490065) (lf 9371900858127027437632)) (node (lf 5704458261) (lf 140200551768223) (lf 548880) (lf 6936768495413189017636)) (node (lf 1026919682161262724) (lf 761941) (lf 17046683664) (lf 1026919682161262724)) (node (lf 105015105904783) (lf 66528305913909) (lf 138549740404776) (lf 105015105904783))) (node (node (lf 10000375941) (lf 4362575931) (lf 3506491) (lf 6936642379230459625480)) (node (lf 10268893331) (lf 57729259987013) (lf 13087752250) (lf 846767993437749286)) (node (lf 31339370061861) (lf 1925283) (lf 98966247473176) (lf 31339370061861)) (node (lf 63225878470707) (lf 16712130791) (lf 6715425586424339398702) (lf 63225878470707))) (node (node (lf 92919001325703) (lf 139101174472885) (lf 3391835) (lf 8781415867995595816972)) (node (lf 10671579283) (lf 1728707) (lf 864777994168942608) (lf 9002857882564526833714)) (node (lf 90068884478223274941366282) (lf 16040911015) (lf 9372062965723380514840) (lf 90068884478223274941366282)) (node (lf 64325524299813) (lf 8389615675) (lf 100067638165556) (lf 64325524299813))) (node (node (lf 3020038157) (lf 69823216672815) (lf 3391869) (lf 6936768486617095995412)) (node (lf 204817) (lf 103367511432038938879508502) (lf 1116991671687872528) (lf 204817)) (node (lf 59926403964941) (lf 15772246187) (lf 9371765731446508404766) (lf 59926403964941)) (node (lf 1107989974220161190) (lf 2089087) (lf 116560447045686) (lf 1107989974220161190)))) (node (node (node (lf 1204359) (lf 94905178124558541550665754) (lf 3522845) (lf 14227767368)) (node (lf 117108257235091) (lf 11806208975238779568176) (lf 13087473688) (lf 6936777502612443775012)) (node (lf 127005875314855) (lf 778271) (lf 86871619387416) (lf 127005875314855)) (node (lf 35737416622125) (lf 136905641074869) (lf 837769590141796396) (lf 35737416622125))) (node (node (lf 13221666949) (lf 4094124077) (lf 3522881) (lf 855758700152291336)) (node (lf 10671546515) (lf 1663051) (lf 14228676692) (lf 8707655929791062081578)) (node (lf 57728186064937) (lf 7047258149) (lf 9371765728147973521432) (lf 57728186064937)) (node (lf 8929043885775664726162) (lf 17114783975) (lf 9371765740242601426990) (lf 8929043885775664726162))) (node (node (lf 92369178402948) (lf 138551351550132) (lf 3342691) (lf 8781442889593360089100)) (node (lf 12550627467) (lf 102762089264516544363790356) (lf 1144001175226662928) (lf 8707908141265799938108)) (node (lf 1053944579064422562) (lf 66527500755017) (lf 819741997224263710) (lf 1053944579064422562)) (node (lf 103915996995733) (lf 16846315707) (lf 9150449850652492824628) (lf 103915996995733))) (node (node (lf 43433863667727) (lf 106115691405471) (lf 3539325) (lf 8560136008302017871892)) (node (lf 352291) (lf 5973385289) (lf 12482723856) (lf 352291)) (node (lf 33538393350157) (lf 69826438094895) (lf 10603790366) (lf 33538393350157)) (node (lf 9076653868811560468630) (lf 14093884494345342271550) (lf 9298276005921082507318) (lf 9076653868811560468630)))) (node (node (node (lf 1335435) (lf 103916399583387) (lf 3326251) (lf 138552693194836)) (node (lf 117110136316053) (lf 1614019) (lf 98966985670700) (lf 1062939679261130788)) (node (lf 31338833174565) (lf 1990885) (lf 819738698689380376) (lf 31338833174565)) (node (lf 35737416572945) (lf 9298276040563618513076) (lf 1116994970222805036) (lf 35737416572945))) (node (node (lf 10134560903) (lf 68723839311925) (lf 3359055) (lf 738667308461096972)) (node (lf 1253401) (lf 15906463941) (lf 16913031292) (lf 846773490995888176)) (node (lf 128104447402121) (lf 16443613413) (lf 9150449835259330035736) (lf 128104447402121)) (node (lf 31339638579237) (lf 2039929) (lf 1144009971320029230) (lf 31339638579237))) (node (node (lf 10403029131) (lf 69823350956091) (lf 3359091) (lf 8707709956493916209164)) (node (lf 87421510402190) (lf 117112082825364) (lf 1134999473395925008) (lf 87421510402190)) (node (lf 33538393350187) (lf 136355080093864) (lf 1144001175226777630) (lf 33538393350187)) (node (lf 134702859460773) (lf 14020088513050138345532) (lf 136351522422836) (lf 134702859460773))) (node (node (lf 3288473609) (lf 105015911309471) (lf 3441023) (lf 747687701855387684)) (node (lf 1466531) (lf 8120901657) (lf 1135012667535654928) (lf 1466531)) (node (lf 59927477723173) (lf 111830139851395719213236274) (lf 136350046027806) (lf 59927477723173)) (node (lf 35737953558569) (lf 2089209) (lf 116560715481146) (lf 35737953558569)))) (node (node (node (lf 9463472261) (lf 9224227824150620029082) (lf 3408183) (lf 139654620758136)) (node (lf 954862087250813074) (lf 15369674949) (lf 12215148598) (lf 9002857874867945439268)) (node (lf 57727649128487) (lf 1990887) (lf 1116976278525018136) (lf 57727649128487)) (node (lf 12886352040) (lf 8523817079) (lf 14227767340) (lf 12886352040))) (node (node (lf 13355835527) (lf 8389107765) (lf 3490133) (lf 6494019602851450667020)) (node (lf 10268885128) (lf 100949364644899552838074382) (lf 837753097467133968) (lf 8707709976285125509168)) (node (lf 1044931881915957412) (lf 7047274535) (lf 116558433779736) (lf 1044931881915957412)) (node (lf 64324987412517) (lf 13872496543862660726840) (lf 139649654702126) (lf 64324987412517))) (node (node (lf 11476787339) (lf 69823216705591) (lf 3449251) (lf 6936714443421567451156)) (node (lf 855771350710796430) (lf 778329) (lf 139646432804880) (lf 855771350710796430)) (node (lf 24741897609229) (lf 7181262891) (lf 98966650126366) (lf 24741897609229)) (node (lf 1098981675319574692) (lf 16980598973) (lf 9371783759039157452854) (lf 1098981675319574692))) (node (node (lf 12013707411) (lf 140200551866527) (lf 107214866432016) (lf 765702100364902436)) (node (lf 125906229469349) (lf 1728667) (lf 14227767312) (lf 125906229469349)) (node (lf 97318524510375) (lf 66528306159669) (lf 9372080983420424912926) (lf 97318524510375)) (node (lf 66524279136297) (lf 2040001) (lf 9372080998813587701818) (lf 66524279136297))))) (node (node (node (node (lf 1204357) (lf 66524279119897) (lf 3375389) (lf 136352327729216)) (node (lf 46732801155093) (lf 9371810785588751548590) (lf 1597456) (lf 8560081973902582349860)) (node (lf 88859811084653856798556166) (lf 1024093) (lf 1135043453861691408) (lf 88859811084653856798556166)) (node (lf 131403384938639) (lf 68727329169461) (lf 11677319212) (lf 131403384938639))) (node (node (lf 11074117765) (lf 68723839311931) (lf 3522875) (lf 6936714436824497684488)) (node (lf 10671562903) (lf 57729259970569) (lf 12886237248) (lf 1044926379994841126)) (node (lf 57727649128485) (lf 1990851) (lf 9150395792063801491480) (lf 57727649128485)) (node (lf 102816619602099) (lf 16712130743) (lf 6862999539014284247086) (lf 102816619602099))) (node (node (lf 92919001325701) (lf 105565801365684) (lf 3490139) (lf 792710503989641228)) (node (lf 10671579275) (lf 1728659) (lf 10603446288) (lf 855787287454646328)) (node (lf 129205167055019) (lf 16577781927) (lf 9372080980121890029592) (lf 129205167055019)) (node (lf 93091568025198314593337380) (lf 8523833403) (lf 9150404814656219037748) (lf 93091568025198314593337380))) (node (node (lf 9463480452) (lf 69823216672799) (lf 3416479) (lf 846758097833099284)) (node (lf 532505) (lf 1728663) (lf 1135006070465789968) (lf 532505)) (node (lf 33538393350181) (lf 1941613) (lf 102265185058846) (lf 33538393350181)) (node (lf 1107989974220161174) (lf 14093884496544902529118) (lf 136351656640566) (lf 1107989974220161174)))) (node (node (node (lf 1335431) (lf 94905178124558541550600218) (lf 3326247) (lf 16643981384)) (node (lf 117110136283283) (lf 12953575613) (lf 13087522846) (lf 9002812838871671652388)) (node (lf 8486285992611741450374) (lf 106994141370981130044981282) (lf 9150296712871999160344) (lf 8486285992611741450374)) (node (lf 35737416605737) (lf 139104664330421) (lf 1116992771199516716) (lf 35737416605737))) (node (node (lf 13221798021) (lf 68723570860077) (lf 3547567) (lf 6936642381429482881036)) (node (lf 10671546503) (lf 1925323) (lf 16644333688) (lf 1062942977796014122)) (node (lf 57728185999369) (lf 7315693637) (lf 102264782405656) (lf 57728185999369)) (node (lf 8929061900174174208146) (lf 17114783927) (lf 102266258800686) (lf 8929061900174174208146))) (node (node (lf 2885787659) (lf 1564735) (lf 3342697) (lf 846753699786588172)) (node (lf 499733) (lf 102762974726248130400632852) (lf 864783491727163408) (lf 499733)) (node (lf 1053937981793255562) (lf 66527500509225) (lf 837756396002181150) (lf 1053937981793255562)) (node (lf 134702859460787) (lf 16846250171) (lf 9371810779537410097204) (lf 134702859460787))) (node (node (lf 96217938911371) (lf 106115691372703) (lf 3359103) (lf 8707709960891962720276)) (node (lf 1351843) (lf 8120901717) (lf 1144016568389681168) (lf 1351843)) (node (lf 59927477755949) (lf 139654017663206) (lf 1116979577060130846) (lf 59927477755949)) (node (lf 35737953558581) (lf 17114718399) (lf 9372062982216054931510) (lf 35737953558581)))) (node (node (node (lf 1597579) (lf 138001394393259) (lf 3424565) (lf 139652204838996)) (node (lf 117110136283269) (lf 1630403) (lf 100066497314860) (lf 1098968476816965668)) (node (lf 22542605918217) (lf 1876163) (lf 837753097467297816) (lf 22542605918217)) (node (lf 106114751783081) (lf 9298276040563618382004) (lf 1144016568389681196) (lf 106114751783081))) (node (node (lf 11208302727) (lf 4362575917) (lf 3457359) (lf 6936714439023520940044)) (node (lf 84122707067016) (lf 1941701) (lf 17047249022) (lf 855780690384846896)) (node (lf 97318121808009) (lf 16443547845) (lf 954846689523990552) (lf 97318121808009)) (node (lf 64325255864371) (lf 13872496543863466164312) (lf 116559910174766) (lf 64325255864371))) (node (node (lf 11476770955) (lf 35738356211759) (lf 3375481) (lf 8781496932788888633356)) (node (lf 104464276209814) (lf 134154714497172) (lf 1144006672784883728) (lf 104464276209814)) (node (lf 26941055131661) (lf 136355080077480) (lf 95668115193886) (lf 26941055131661)) (node (lf 134702859460757) (lf 114852565098911132447113276) (lf 138550545711156) (lf 134702859460757))) (node (node (lf 10035244958226898321416) (lf 140200551866551) (lf 3473791) (lf 6936723459416915230756)) (node (lf 1351717) (lf 761883) (lf 1144019866924613648) (lf 1351717)) (node (lf 59926403915789) (lf 16577896691) (lf 138549069316126) (lf 59926403915789)) (node (lf 35737953558553) (lf 2089153) (lf 136351925076026) (lf 35737953558553)))) (node (node (node (lf 10000343173) (lf 9224218816401005428890) (lf 3359035) (lf 139654889193596)) (node (lf 954862087049461892) (lf 14295801989) (lf 13087719478) (lf 8707908128071660404772)) (node (lf 31338833174537) (lf 1892515) (lf 1143997876691894296) (lf 31338833174537)) (node (lf 1466419) (lf 8121147447) (lf 16643981356) (lf 1466419))) (node (node (lf 13356032135) (lf 8389107757) (lf 3539285) (lf 765688906225369100)) (node (lf 10268868744) (lf 696403) (lf 10200743952) (lf 846774590507515954)) (node (lf 1044931881915957384) (lf 16577798375) (lf 136349643374616) (lf 1044931881915957384)) (node (lf 33538930286629) (lf 13872496542763149099064) (lf 9372062977818008420398) (lf 33538930286629))) (node (node (lf 13624270987) (lf 34638576082975) (lf 3473785) (lf 6936723450620822208532)) (node (lf 253977) (lf 974937) (lf 11677319184) (lf 253977)) (node (lf 59926403964965) (lf 16846266603) (lf 9297969747952281223198) (lf 59926403964965)) (node (lf 93696104730989123407855638) (lf 16980549869) (lf 105565330604086) (lf 93696104730989123407855638))) (node (node (lf 7748434236364146507923) (lf 105015642808479) (lf 107215269134352) (lf 6936741473815424745508)) (node (lf 810740302977712260) (lf 2056347) (lf 1117009263874179088) (lf 810740302977712260)) (node (lf 97318524510351) (lf 68727597867093) (lf 11274649640) (lf 97318524510351)) (node (lf 66524279136281) (lf 139654890193088) (lf 12885491776) (lf 66524279136281))))))
set_option maxRecDepth 524288 in
private def p11946 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bba0e4c2ab011208a40d081c88a6f1c5421084e48a570224338445d815e11721d6c2ef05e614da184c30907590bee17d846a884b0e7c3834419859e072620c81c886730e04212415582aa14ac19c86ab02e618f2295c15302d2059c320433982b60574324415582aa1a1431981610cf505560aa863102da19fa0aac15702aa18da059c07901650416015833902090d061d0852a867f0d0419f82ea8e6f0e741cf84ea8e6b1bdc20144e7870a139a296c39d073e14b2383c2ef06fe0c0c37a4419887a106227fc6e509c9109638386fc88170f0c131833b09fe0fa2050c40b08490276050800701391c061bf83ba827f065c09f42c780ba006a01dc05d0075060e137824101921c040d381e3043208740c1805d058d1b5e1e186d68e670f1c13083e885330a641804731873a0eea09ec197021204f209fc109027d1bee1e286fa8e5f0a8c175453585360ae2198c3310a6a11b618e8394884f0834213846c8e5b014c033472b83e60eea038c0dd00df01bc038801a8e270d3c389472987420e62393c03702791c9614180d68deb1bd416743f1875e0a0c1f8472380921c86006809885c70b8c1dd471f804a019a38ec4730db20cea378c2f50de10f3e1e7831a8de3081c23246e38026026219ac33506d511c615783008403106c10044678576114c1f5445d815a006a22dc39d07330f0c1f4439780820aa218ac399062a0e5a22ac0ad00fd113e1e383e886770c1c1e2823107a500be017833b020911260d381e2888f04240f1442f874e0f02011c01f00460b5214ec29d0099065605886f0809f0594027418f831e06520a2c3070dc500ee079803a8063048c018410781d6041a076c0ed02890b3e15f82ce85970afc16543e986160fa21f5c30b07d50f9e18583e6857b0c2415e42bb86120aea213c42f084d0bee22482fa85cb1124172440588921012205c4490815111622e845a882f117420b444388ce110a1bac47106e9107e238841e885310a4227437588aa0dd217dc44705f5110e22282fa85cb110c17243ed814e035a1b1c30b07d907de1cf81f6863703cc18d436181e20d82163c0f306c50416077810480ff0b1c03f40ff81de03fa0a5c0f30295043e078810e85ab0b0c16a42d985860b62151c29705450536079814c82a303cc0a8414f81e6053a0d7c0f5035d06ae07a81aa835b03d40d6471b815602f2380c2750e01104607984108e33032413c80d885d30ba405c46d7870e1b5a38bc0a701791b5e15f8307047a1b5a37bc43d08d51b5e1e980890dad149e17a83070ded11961ce83c3060e08f41c0870707a50ede22c83b688730e741e182ef06fe0eec22c846708721194293459d812a1142237c51b010a1672215c42b05190406077810088631174218440d885e10321dec3bd08ae11c4185846f07d113961e3830b04ba0e841f4442189ca108238ac3c704ba086a389c1fd073e0ef2166c2bf05991c461a7859a8e1709dc385438f871e0b5a21ec44908791c3e01e8072886b11c421a4195832a1362386c0e909b10aae15f82ef01120e1418282ce80870d3c179804305420aaa385c1a708991c2613e836885af0b0c16b4707877607960f284648e0b0bd418382bf010a0dfc16786f58dea0eea37bc2bf010a1bda381c097011e006a380c0b10dff032406e41e588ce11620f1c1e305d2079237ec3c507021bee11583d28df30afc37bc37f059d1b7e13b86de8deb0dcc22c441d873a1b420efc1df041a1074379c467084111061e186dc883711c420d43ad854211c422082e487530ea41d6832a885b10bc216445388ee10de229843684030e7c0f982008a4f0c1c15f837f07a6033c167421b8342086a199c27d0a4d0b5e04a82d682030ccc08046f184de1bc401980da8de309bc3748349018a006a377c26d0a4d1bb606380d487470e941d1832a85a70b0c16b404d85860b4a025c04b00060132375c1a70431089e1e2822707a51ba613780b101ad1b9e27284388dcb11c423746e38472100a370c3a701621b7e0d381e684b30c2c1d0825907d11b7618583a104ce0fa236dc3a104b21b4236cc46708c91b5e23486d5059d10ee21d83d308ba11a236ac45d08751b4e13a80b10a4d1b4618583c308060fa427fc46509cb119c2394461814e02e2228c0ab017110262338408889b02ac1d781e688070f0c1e94369814e149a1a4c0c701ad0d1e1a4834705d50d7e012805900cd01860308300863701740bf814e82230334065801a8077060c01d814f0636044215ac2b5060100fe01f82ea809f0d64076804f06bd0d8601d810e86bf0da40a2430f861e100c226410386be0d84180400b826203bc0be845102060c44189800a88a3000c002810f0636053a005c10f0016053a225c0ef005e0cec0814027804e019a208c36500c60542200c40108960c3a1b4c36908221184228445f89ca13fc1c38506806300c419e81068857116c22e842a86af0d5c2b6443388be114c21943578a920d3c2ba435586ae0c441aa46cf85860baa2f0c05700cd0d8e1b1814e879b0f3c1e6832a8b9b031c00d437388ce10e21b8c37306360dc210dc0c30452083210cc21b05fe08622e3c0ad018a037229ac33106a5149e06480d6840306840ef41f785ea07fc1dd41ef83de07dc2f081f10b9907be29a852b03de149a0fbc20103ee171a02cc05500b20c020d6c07d0359) (ReplayFast.packedGroup 6 0x7261c281f30391049e35381270d410c9617682ce854f047c314425981ca13f2091c0e109f900c6091833d054e0cbc1a8803083470e7c1be81a304b10bfe35982ff07e10aee15082ba83c70db423341b384f20da2088c38d05a502ee05d852901ca13a205dc4e901d206cc05d85e70bbe0fec2f481e3064a17ac2ef83fb0bd202ec2f384e907860cac127811108e61b6419d85db0d0a0c9a195c4e9093a127c19541b3864a17ac2ef83fb0bd202ec2f384e907860c1c24e849f0b8a06cc1c0840308c61b94088824f0657035c193c0e10ac502ee1fe85de808f011c05d4325864a0fdc2ef432581d213a217bc0a30171078e1bd837f05ae179206bc0a701ad03c607a80f103c50b8e1c283b285a30c0c1bf841c814b029404580b882ab05542cc418580de061439c4219870a081c1d94015834e09ac22482d10431003e007801500e5080607a80f30441010e219804283bf0f141c08235040606841cf81df05ee0eb419c846305c208020efc39f041a077c1718422863b15742b381a10ac50bf607184c68323160c0c884f084eb059433d41c388be070c27e403980720a8a0e2c5d30c3617541c3861283870dfc27341bd84ea1b82094c37f06761bdc19040a180ca028208fc129023e19da0ddc1c50d1506de0dd816e827304e40db81c30d1904e634881bd0d7d040609c810085d3029c32042d183ba002c149417d848209ac0d38219089205f4149422f84c206fc21087328457068419284e4837f0f1411786bc83130f1411880c30419058e14782910d6d035e06b836482c302c41d782830d660d941a482fd0e1e0baa0adc3c5084e0f4a02bc3c5034208ac37a402780ae009a06ac3ef03120dc202ac06700aa0352083c16102b605e40b186308003103c20a8107000203b20dcc08108a1028605080d0835f0c740d7400d801a004c03941b5870e14aa0d9c23d0b89035e06b805b817a02e4019801f00b505b602e814a82cf16041a785d0813f0c9c00481af013e0ba40f34149814e00cc05e410d81260efa085c16702d903f613580fd034e08640f181db03ba0434085870307220e240a4832a81fb09ac07e416f82de1a3c36281bf0d8105be0b7869d036a1b2a0b7c1b303721a5a08ec6830d26047433a416782de0b440b381690ca90b460b7864b02e6113a0b7c17502ee05ac324416d82da05bc3198179089d05be0b782d082db1a2431d816d0d350d1e1a3872e857b0d8c22982bc86cb029c06d42df811208ec317413385be1b42087c365029d00de0f383b1017a0a4c01b8133021d0dbe05583a706dd0d661c5829c815b031405640fd81de03f217dc35905f50166161805885a305c431b42b985a20ae2162c3c307a90ae619a82b885330b1414c429f853e0b523a2c74508e51d1e052808b016d1d16379820e8e8714840c6851a877b0e741de407f811601fa0f6c0f501e207b23a0c0f501e60862102c20508c91b7e1c086de863f081418f471388b61b9c190443b860610ea380c2ef0e01032e179871280ff032c03f4227808e024405f419386fe089a0c7c18f0326134230ac109075e0a040f5432186060c8218fc34f063d0b8e170844505c5174e30a85d30bad1bee084813a8877021c21d43bb873e07e41dd446d86fe0f4a1cac31906520e52188c31108d91bd621386fa862f0c5c19383948c2b174c1c2861486a70cfc1a943b385de1bd21d5c1eb03c60eac0d7437786ee0e5418883b28df3065c149432185de1be2189c31306420e5239fc31306420e4a392c39f0e491cf61e283c30bf51c9e0f9833882831c9c0a0472b862a19a2393c72700910cde13183368e4b0e742f54711840a134236fc39f0e55174e1bf83810ba51af60a1820e8d771aec0ff82070b891aee29281f30a510efe01180b68773079418f43ad846a0e041e94193831e064c2bf4375873e0e742f14297852e0b14175407f8352029403f436f81ea03c40f4432588e61bcc106431f87720b7c1df42c1816209fc06d418b863e03c4079832506de062a056c0ad01a909661608374826f0f0c12c4021804204da17ac2f507591ace05887248d0b029c377410583b204121f4c3c704aa04461ce83e881fb069c07e80fb022119fe1d786de87af03241eb46418192035221dc38708760b3a2a7c295064e0c5c16a804d012a0e52296c0e1090d03de07b816102ea056a24cc4290d5e05ac354442982a6057c35d425f858a0a5c1d7825e87af0f24180425f81560baa088c1e30216043408883cd043903ae12f8554806303ac018432381e60544191801a809f0cbc0274361806e043a1adc0370686043a17dc35b06ba0bec1eb435186a210a42074345868a0d8224bc26104d2153a1f5c36d07d5016e03d805b00351256058826f01b5113e324868502ee1af21e7c57f0e22167a0b0c161079e19040af8636879f05941e741618caa1a6c0ae86b282b7056c0b081730d01056e321815b0c75026e002801301350ea6007801107510f9624a8497034212621e7c1770cfd04de09b80fe80b301640148066804b009404f434187ca14b41a043798192087410c83cf01b10cde1ce844e835b01f41bc81ad066d00b6026802d05a50cde1ca833705a901f6169804d00fa00b601680988053009401482d48b9b1ce406d80d9015e173239dc05300e51ce606280ad01ad115606284548e2b09b406c46ab815a)) (q (ReplayFast.packedGroup 6 0x3241e58299040209e40d980c905860f2c09a8301012e0ac422e8071011e056a0d4c61d0bee14dc2ea415b8352115209ac1ad079609ec126821c812f025c14f406b815609fc0ca405f86da01aa01cc0e301d2039c25f805f0072131a099c0e3022303a4263403987ea0444074815b09c614140998039014a13b2099c3f50a0a0fe428180a701921b4c17480bb026a0dec026829505860d64159800f060204cc19f83cc82b70fd408880e90366063c05d84e30a0a14dc27640938a6e17e202fc05f081d0236183815a807f024c14f4039814e0efc16183a708a21c6c367808d007e00e40d781e8831f029c14b836f0711051604b82d2801b00342e3413785461b3a09ac307046904ce1d283a3079a11c2081c10306d5017e1d583f900bd029629b80ba80bf043c07483b900be02940de814504aa06fc39e82890906121c26f80e3098e035c143813508e60fac27d40a58772017c10d81bf028a06f407482550266120c24384e301c6131c052838909a202ec0fa813708f210b40c7828c837b03a4282414581d213b209ac71b01560e9c12a86f30db206240a2819f06f607a41e0813505fd02960538227017a029402283ac80bf017c087c0e90a05017e0df83b901d2141402f84e30382038c05d86d3098d017e17e807f090e120c2828305037a0ba423080bb0e2e020404881370066006c239805300be0dcc36c810f06ce13e4176853505990fb62a183e781ca1412099c239060a0e1c09986d687a71b4c28642cf8e6a0b3a1dcc3f5075508de11b823906f90eae0748500808f0244023438b85920f441c3872a857702c433f4285850a096639c801103b1086e11282390bf106fe07380e9097d05d60c3850c82e7016c207860280d701ac15d4123880e13fc05d40a184620c1c06180a1037d016e02d812304b21a142b9403782fa00da02dc05b0be900de120826b006d016e1fb825907f613f40ba84ab095a185c3068611054203842b980a702e602ec12e821b062e016c0db425984b214f21b0c26f05250c5e115836484d309bc078817283c705e411541958e7201bc06d417987420d0a0bac3c7078a18620b9c71b032a007c228416582ca05cc34c81790c7105ce0ba81770ca5059632c869f02e61b32036c26900da078a0aec57d01be151a07fc1650d5e03fc0ae8694843f0f2410f412185860c02009c0130241076603785cc829b1c442804121862e1a0a084c10903b1015607284e2803b00740908054827304e40a6434581860d0e1e3814304c21d14399427584ba099c2ad414d829a0d0c0bb8274868718cc0af863c80cf019c2d3825d0b49019e13082650b85004e24c867d02b21a52003c013000e019a18bc4290d510c3e05d825d07dd0bfe1a183610e3500de0558449034e00da08ec3af016207ac17f811d01b50b6604a80be82b7030c0ad421b80d6078a0ddc1f308c902de05380b6836f08ac1f6414d82721a24356815d0c950526053864107ae0ac40a48072819b053c031814d019a0c020b2c0ff02ca05dc33e405d80ba01ca0c3c0e1097d05be12d821a80071cb4001873a82db000c390416981ca13220abc3b90675001600286e280030c3c0004087840e021c1c2866882a707c42f640eb892e03ac2cb4139827205a40b881570d0104e609c863b02a6190a09cc15902d618c2095c12b027205ba095c1b70375049e1f881270d06055c33e412782d20574354410f860e108a031c063021d04961f384530575048600e872c823b061c1a2411b81ca1402089c1250226047408d81210d0d04960b68127024a04ac351416d8cea19cc09686788227044c08c838a829705b40a580c701b1076605883aa813301340ec82d480130a54004801901320c5c16c41e586fe0e740f2814480230044296848e846b08e436d41c1860608d42104011838203a41e9847d0022039c23d41c1890e07041e984a50d0a039424641c188fe0f4c25080110381108e11c82c4802f032438a4011802e004417481b300e50f4e21184b107a6108c22d83fb096a153c256843302520cec040846308a21b9405d84e507ee12da22dc48d01ca121a227c15701a110ce256837f0969064e0f28192884f0dfc08341e583ca1c02207c0e909f90f4e20784a8876f0214094410585aa041402641c181ca1222083c3d30db20eda07bc0f7020d06ee0b781c1037604e20e0c16f038204e2211c40f07fa12a2210c3870db5103e0748486852f0e9c14b429981920a621d8c27100e503fe31a863f02be1942014c0290e5900ae01581d301fd08ae11582710b6509ce0408460845709c413985bd04e20ec4138840f0456093c1fe83ef0b7108ae11582710b6d08ae207827104e60ff41fd822b09c216fc2e082f308420394291442184de09c413985ad073e029c05c80950b560c1c393422b881e09c426f822b082b0394290422b84de02ec138824f014e02e404a822b0b51103e13682710b5d0fc6323863502a618fa1f7c45b06fe1c721eac09501710efe04a846087630fec2dd433f867e0f02115c0c3078e08a411542bd85420af21d6c01b00de1bb21c6c0e50a350866041830504310e2e08a86b8871309fc06b437d8b420d8e1fd835a82230254088435b8e1a166200ac24100290d1e0708550807f00fc1a3435181c213621a4c17f02d90cbe09a835a864b0c0c192432b815202f2193c01f0e45) (ReplayFast.packedGroup 6 0x93c156806900ad043e003805907b200b200cc01901c2141200cc5d90002038c1fe81e701c6043c02d81ab07f604642be86210bfa00640e485f082330fec0998089023200640ef41ab81120c142a285310556030c21f840d01a20194261410f83ce038c2a1857907f6092c2a780a704d2043408782710e7206540d580ef072a04aa087c3fb021d079e07185430d0a15e20f2c20703e217ba0f0c0e10a0500061a8800083bf187405d872500a1073e00685ca838f038427841c181c2055a000c363000106fe0068110837b18041b685b0837300341fc8606835f05cc0c98606834b003407284f68347003407284c4831b02d410381ee831303942784001800206241fe818c83431bc407284cc815b0b4c016800502da02b41d88738831b01540c6819f81ca140a0c9c39d0431024e04980ba831b039426e86f109b506260b08000830b0034304416181ca055e00684f082230394279400186c60002084c2710329010e021831e81f7003425384a9071203a2035c3fb01c6003425384a900d603a2075c00d0c0e16c42f985cb073a1ccc37382aa814b0fec00686070b6217cc1ce873300e711dc21b85ff09e2017c30040578b6217fc0398600800300342cc805707fa16840528551001a16640d9801904e2092c0008739032e06ac1e78355013e0f9436140a5801a166428e851f0a16144c138859b0e720bcc10281bb0afe1454369810880af00342cc858707fa16840ab80fb00ae154c2a5855501d603b202bc58b001a166400c85a100ae02942ca811d0b19015e00685990b22015c08840fb8a3a145c28f80fb0a25055e006859902ae1a142a841578a3a147c285851301da1b4c1328514826b0d3c083410984e20422035c0a7021a01aa08cc13508d610f419083250add00060008149023215642ad855f04ea139423986f3063a062208cc0bb0a6e159a000c17b029215a42be85650922124c2b0857b01860f140d08039060e07cc1cf838108c611a419c81570836107c0d1841705ba0b8416d8211038e078417d832d02320cf4000414984e2062c04f4133870e0e1431040ab860e100a00cc0ab04de09a414b854f0031047629b8381018e09942d7410f81761764087811187fa06a2087c61f00af0e0418381f3073e17ec061833900ae0bcc12d85b481f70984076c381018d03a600685cb001a02942f940e3801a182a06dc00d0a65031e183841c815f00341ba85cf0bc61814028c1f3015d00e618386fc801b038c063811101b600340df8173060a06bc17782bf014e0c2c01c817b01f603a424384ed09060e2411280c3078e0fa412a80bb077a11cc23a847908121bcc2218445085a0834107835d00a21cc414681a5070613e42408485069a100420980b901da020422740fb83f202ec073c27f01e2027a01cc0e901b600e40d7839d07a213b426f822501860d0c1be40db81d206fc0d986d301b606bc05d84e309be07e401c824303660f44144837d046e066c0c686b4818f031c01c409f8022035a046c2ef06fe0b3a01cc10f035e00e4006823902e6027c14582d0807303a428180e3035e04cc07480db007202340df80e701f606f40c940fb875e0a0405581ed04be0e22073c1af098e1c240e080ba81b303ec37d408d807206bc09980e9011a03640c281b881b313342758737036607e406c84ee811b039c07484c2807306bc09980390292047404681610327064c2b3408d826603a401c8149023a0ebc11c80e7035e0dfc25c84bb097a02c41418253011a067c0f3411d835e04740e780bb073e07e406c8566839f06bc18280bb06fe0e7c0fc8273076507061cf81f901b213b208ec0e7023a06ba0a4c0390266039c07480db02920f4c38481bd8e1615720a4c1af01ce08e40a48709098d05261bf82ef01761d0c0a482570a4106e62778193837204a20a4c1f9029100e601c828907fd061607486d30999052621583ba823b14bc05d839f03f2036206dc0e301b606bc101800d073a02bc0b940db81b6031e07480c681b7036c01c800d023a0a240d88249062a06bc11982030d95036e01c81af001a036c08e8203046605240b982ef060a0224155841906e6067c22c85790aee1b7c05d8277089905260d780db04061c2436981330112187c3928706826700340b9411d8362071206dc0db01ce0fcc2a140db835e003401c817301120e1410181b1013a1caa057c30501120b8a006c00d037e02bc074838f09c502be07180e9035e036c10180af037e131c27c84ed05e60fa423a84fb088a10c4150873106f6013438b829b072d036e074800d018f0fcc28240af826600340df82c303660522039c36d057900f6055816105060652006c0e905fa003405882c300720a241ff86b305060ebc06380db05d600f40398615015d03661818192815f0a0c08e409f83ca06ba01cc3b50071006600c809e80e303cc0c2405d85e210ea006c13301d2140c0df83bf001a03a405d81af09da09440ef84e2801b03a417e81af076a0a240de81af076a0a241ff800d079603243698071066609f406c81ad015e017411040718da601c209bc31106ee04da09ac30708060cec2b44105805e0412006c2bb04fa04d4038800c837b1c241ff41af81d200e4280415b839a073c1694135858603241e58301055e0ac413e82010532025c22e801b0dfe00f436783a9011f0e4414e407184f2))) (q (q (ReplayFast.packedGroup 6 0x88c05a82d9000500c61fb800d0446016c0188241000100c61fd83f700c201b4018873d00760dfc29385430a1a14bc1ce840a80db0ff429f80df00a901861fd80bf01020184035850280c30fdc39e8061064200ee37b803a80c30ff402a80e10a01017602e80610446001c1f9824c80c701b4278406180ba088c1fb800080bb018c006805d0c12090c1ee83e30b3213c4030807181ca14ca030c747017e02f404881d305ce02a41af80ff08220184191406d81c215aa02ec06300ba00340c4800d0a661c6c05f82d901760204212817280c7017414783f700c601b4122819e80db091428182450a821c5c035c0e10aed018e120822300c60f9c1ce870500b60394243848309b213b406f8345098e137c04b80678e720762031c24100c6150c38d80bf0102025402d81290e0e0e7c2ee40638482088c1ce8063030e143429784bf091a122c28d83450a4210e402d806704ba02ec05880970329019e0b180750c59018e05f8081012a00fc02d405d80ba140400680e100aa1c5c02c405d801a0ff402e81c700a9017600683fd0e2e13c402cc0e5009901562ba83fd0ad5013629983fd0a7d010e1b6853a807f0bbc1bf8303059d00ee181846c806315dc06f8540805f00342d8402d801a160a015c02b054e1a92015c02b022e047c348402b8c4e0454315402784ba099c2b340258aea0c3c2b3400f8022035c1b2818b001d008626080e10a1d00761ce83c3084d0066006860680270c14190843f0daa103423480d105f211b2004c4e50b1e0cdc2a64001800a00240018005000e000404180b5001a0fec1fc8013013a05cc00c801d0cca008433783df0ce20e14303402182d605c40ac865d05be009c330401d87f606740cd80b507f2004c0b9809d0106003400e83df0ce20e14088401d82f602d404e80830cde0074017810102620084335866d0cbe00c4312401d816a0274041866f02e619740af866102fe06fc1608193015d004e1fd8083016a04140878013004a006400e810a804b0b0c1ed83df009a00b403d82b4803b0fec05a8105021e0fe400e818d0c9e1a440bb86c8803b0fec0cd810501ee05fc160401385a60f7c02140058002000c0038055016a020c002809d00260ff418a867101ca070a009c025000b02d4041802b02c20ff401d810500260014082801c800b02d4002871f06260cc419a82b902ca042c07b8063032e037c1ab403b8da600fa015c083016a00ac04e803b07fa016c18a8087036a054c333403b80560096071800d01ca13d401284fc8057020c05a803b0055010e32e866f02ee18ba01dc03b07fa06b4082801302da02cc09b812a80770ff401d803f820a004c05680050e3e0c4c0a8833501ed00ee0d6826d06f20a4a015c0e3003200ac074401385aa0adc009402b810602d41ff80c9020a0b0c1ac81030026001438f810b01ee066c0a3831b0e31004e32e866f053e05dc0af862f0bc21982004c3fb039d001e00380550005001e00383fb0012001c001824b0da6004a014c3fd01be05a2009c3fd00250026003800300120002012c3c300b900261fe83fb0012004e00980df01ca132c37884c88027004c28480e10af5004e05a80df03420572004c00907f6016c17880b5013a020c18a808700261b5c0728506802707941c58620801302d41fd81050012092c14880170d5600b41898335002600940148138804b005c14883fb0586085c066803b00e2008c09d80e506aa044c26a86f109a5004e00b8291058607940098217019a00ec0388023027603941aa811309ad001e001800700321b4c12340078002000c12683f9001a06340d28025035e0414123824d0792016409382150426001c05a83e105a600b403c801901ba00ec193813a804b06340068111032605cc1268247079201640cd8105016a0f841f182d3005a03fc03c817f04261bfc00cc1c10345001e12683f9010600340c6800701f20394267400783220674331802b0d05000e00c800100060fec00383fd004a03842714025804a016c01f81e0804b04140f083070786038428084f909f60e74076838105e60a84036826708ca041c26f80bb029a0d2c09e401d80fa04aa003c3fb000e0074012801107fa016c18281c50baa175c2ae839d05de031c1e1868504d2041c0338167032e0522012c05b00220ff4012803f81120c1436b808d05da183a00ec03f003a0ff42a785d50bae157424d839d0d0a1724061822f036e0c5c2d480c500dd007601f83fd0a9e041400e80258aee1a141348092803b0c1c1e1801d0ada15c42ba84c705e60e741c081bb020e02ac05d834b06ae118c09e843500be155a00ec0a70d0a09a405d8537035204742518108800f001c1fe852500b60c140448541011a14fa003c3fd0a4a041428685410a7e12fc1c080ab0a7202b429d846305e60cc4021843508ca144402f86bb027a1482001c1c10032000400380db07f200342b5824d014e00340ab800300ca1c6c0c7801d0049000e126815700ca03a400681b305d2000c01240078002006400380da804b06f41b88656800f0ffc0358173001a15ac05380a5000e007401280b6814b0034303800d09e201940528623073a003408c80fb01d50296006824707c60da40d982e9042603540cd81bd0006196c32681590c8901ae1ff800d0ad60b0c0068607073a046403580a482330da41eb81b305d2) (ReplayFast.packedGroup 6 0x12fc28084d1076e016c03780230055005620a84de8027050c358826107d90006006802d007200041fb87090be5000600083f907fa182c0c285f30da60da40d980bb049e16c41d080730731000605380010c0e182c1ff85f3073a03243698369036619041e480bb049e01a4009804b004e180c09082ad00ad004e0d980a70c820324253800300fe1c5c2308033003e005400d821f00a607440cd8154800300141fd8685009a17e427685f7000201941df846100b602040094039805a000c006856b0ace00141fd83f707fa00242bb85790aea012c18383c3047e0e7401b80bb005e031c2b6824f04ca0bcc1498557020e065c1ab402d801a002c2b5800507f60fdc1fe822d00da15dc2bc85750062114401780550175002e00583f707e60fd43038185005a012c23083bf010204a40b9402d878a129c053803908c611ac20f843d0556180c086803d050a02ec0b785b08017002c035804a8017029c00583f907fa02e430584a7030a027c0408157049e001411883070186028403285b101a2063c091400b814e002c305861d07f6187c01880b88017002c11680048017002c02880e70c0e16c41ce80410009002e02380c3041602ec2728475088a002c30384a7009200b40228287013d012606585fe801702ec00283fb001605e425980110b75011e06183d104620ffc0028051077e02ec02781e3013d011605380470172011404580490dda006a02cc1fd03f614fa01fc085007d00460088058807b004401e4051802209a200dc0110035010e0218542809b08fc11685f8801306c4004404b801a172c00283fb00da08fc2eb4015802203cc163400b814e024405c400984760002002c00d0b320ff400283630b4201dc031858a800b167c0058009002a02ec006859907ee168c006800506fa166402585510d0a164a025c26700bd005605d800506fa0dfc00a81f70a35005600a839f001a00142cd82ef057e0df42cc845708b21b941b9844100ba149c28586ef01460c2428c4015801a00141be8599009611641b985270029012e1be800506fe07dc00ac3f70a3d0026006800505920df41bf83070b3208c4094833b0102118c23586e508de0df41e2846105ee002400a83f70b2100561be800506fe0bbc21e82cb0b360afc1cf8107054a0b9418685508017002c2cf859306fa00141db81290102114428d400b801a166403a826b0892000c3a081a700a20df41e8803705260054005804d00f20044025819880f31cfc04d814e80eb00340be8598800b01d426c8347000a01de1fb835a800b0e34053837d07a200342cc868507aa001411880630b1101d6006805b0b3101c6137806080df112c04c404380861482036c3f700090116022832a800f03940034031846200c4002406b84520002033c2d300b5018e11e800480bf0dfc02f406180061be202fc713019e031a02ec5950a4e145a02cc27100cd015612e80c6809f03d418c80ef06520e4c027405180061baa027c00303b9013600181da8097000c07e4049802201ba020c0c3045a0d0a01dc50504ca137a01ac00306c100be1bd837f005d00c604080950252016a017c2d700b500a61bd837f028a016a012c025098d009e1cf8050804b038400ec0df097d00661fd8030800f03842864003801a001c00780070006006430483f30c160e741118001048617cc0618599068600bc25484a7071e180c18281c70ad60e2405d84e509e211cc0328024803306e430440038006001c0074003800e0f4400183b507fe00a438482490be60efc00e86028007001c001800f831214ca001c007004e182c1e180190952129c1118001060e00a40018041077e118430184f101ae02040e681d7049e003c05d872908e611d423b84090de61b642188437058a182c2ff860105da0a8402f82a9005e06cc2f980c3041e013c0684029800e018a013c3f50031003e053800e804b102413980d0803b09cc094400f874e063c0f4832f085d001e1fb8223000e0fdc148828f003a1414007802181ca150a007c505001e03842bc401d805209041fe83fb07ee0a4414780030446007402d8021001e0b5c2ce837b0176009c0638024803b00a41fd83f705220a3c00e8503004a00c60728540804b140c007806a803b0bbc182839d04820ff4147800304460dfc01f801d018e0204042834b004a14bc28d804b068a097429080bb088e072c09e402588c2114405d8267004900a61fe84af09620a3c144850101c2015406b80588043012c161808f012e012401a8353028207540e982d28007000c00684f100060084006871700e10086001800d00c5000e1fb80210482000c1fd83f705220a3c02e8223005200c410481ff00760df430f84b3096a17e405d8585073a030c1a185bb01b2019a01dc05d005200c40ff820900060fdc14780bb0dd203041f3824104460e7407284d909da13441db834300b6137c0ad84468063000c38b83f70a86000c38b83fb0a8200a41ce824100061c5c147805d044614bc245848d0a3612fc1a280650a42019c04b83c3060e016c17a846d07de0074235825d0696101405d82c1027e01a4288812f025a01da014c0030e2e0ff4006811b0099000e1fb80030043088c0004003806209040ad800307ee0a3c02e8021044605d410481ff01760f9c1ce80df0aa2159c2a48345088e155a010c3fd00520082001c03107ee)) (q (ReplayFast.packedGroup 3 0xa409a85108017002c00980070049004e00580110a0a131c1318013002b0ff42804013800a08fc1e880c700620fbc1bd806680230384000400b800a002402582890022002c0094011802a02ec0618005047e120c282825d02f21ca426f847300221b641fe80ab00521402009c0050012012c00a80bb018608fc009822b02f20082009c005041608fc001801b0296004c20a401b800a00240258061000608fc00a83fd01760394288854300b209743634015878a082c002823f060e000c028826f016200d424a80f106920ff40098015002201c40c081eb0736006c072853f0a22025c014853905ea04d200dc005047e) (q (ReplayFast.packedGroup 2 0x442764007802200dc05d8685000a08fc28284c707861b7423986d9015600bc00a4003800e12fc276801d098e00540c180bb04da14142418005047e000c01f81ff00b61b1c01d809704b1001e00380210786001411f830701ca122c297826d0306005c1fe80690a7e0d0429c82f30a760494021825900c2) (ReplayFast.packedGroup 1 0x2800101c20034001856a8003034c0008003001a003a002c15700070fdc001800507f6140a002c0e100020062001c0050012012c0058003000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11946 : (runProg 5 (evenMask 217) (s11946,get4 s11946 0) p11946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h86 h92 h102 h108 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u112 (R u104 (R u102 Z2077 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2086 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2090 102) 104) 112)
  have good : Claims4 f s11946 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1425,Z3322,(R (R (R Z5770 u56 56) u103 103) u120 120)⟩,⟨Z459,Z1616,(R (R (R Z4033 u56 56) u72 72) u120 120),Z7419⟩,⟨(R Z931 u86 86),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z931 u86 86)⟩,⟨Z1180,Z2959,(R (R Z5348 u56 56) u120 120),Z1180⟩⟩,⟨⟨(R u65 Z64 65),Z1518,Z3591,Z5872⟩,⟨(R Z511 u78 78),(R u43 Z1789 43),Z4516,(R Z7502 u92 92)⟩,⟨Z998,(R u113 Z2515 113),(R (R Z4975 u56 56) u120 120),Z998⟩,⟨Z1255,(R u43 Z3018 43),(R (R (R Z5504 u56 56) u86 86) u120 120),Z1255⟩⟩,⟨⟨Z141,Z1546,Z3716,Z6962⟩,⟨Z618,(R u45 (R u43 Z2114 43) 45),(R Z4748 u72 72),(R Z7695 u92 92)⟩,⟨(R Z1041 u92 92),(R u113 Z2604 113),(R (R Z5052 u56 56) u120 120),(R Z1041 u92 92)⟩,⟨Z1320,(R (R Z3102 u92 92) u108 108),Z5586,Z1320⟩⟩,⟨⟨(R u65 Z237 65),Z1587,Z3866,Z7218⟩,⟨(R u16 (R u14 Z779 14) 16),(R u43 Z2214 43),(R Z4825 u72 72),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1103,(R u113 Z2713 113),Z5246,Z1103⟩,⟨Z1384,(R u128 Z3197 128),Z5669,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1433,Z3452,(R (R Z5784 u56 56) u120 120)⟩,⟨(R u14 Z478 14),Z1625,Z4084,Z7430⟩,⟨Z967,(R u45 (R u43 Z2393 43) 45),(R Z4902 u72 72),Z967⟩,⟨Z1194,Z2982,(R Z5432 u86 86),Z1194⟩⟩,⟨⟨(R u65 Z68 65),(R u14 Z1525 14),Z3613,Z6797⟩,⟨(R u107 Z547 107),(R Z1859 u40 40),(R (R Z4576 u56 56) u120 120),(R Z7568 u92 92)⟩,⟨Z1003,(R u113 Z2519 113),(R (R Z4998 u56 56) u120 120),Z1003⟩,⟨Z1286,(R u107 Z3037 107),(R (R Z5517 u56 56) u120 120),Z1286⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z1568 u78 78),Z3763,Z6973⟩,⟨(R u109 Z660 109),Z2155,(R Z4781 u72 72),(R Z7737 u92 92)⟩,⟨Z1088,(R u113 Z2617 113),(R (R Z5204 u56 56) u120 120),Z1088⟩,⟨Z1330,(R u109 Z3141 109),(R (R Z5604 u56 56) u120 120),Z1330⟩⟩,⟨⟨Z300,Z1592,Z3876,(R Z7255 u92 92)⟩,⟨(R u16 (R u14 Z791 14) 16),(R u107 Z2240 107),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1107,(R (R Z2757 u38 38) u56 56),Z5267,Z1107⟩,⟨(R Z1410 u92 92),(R Z3234 u64 64),(R (R Z5703 u56 56) u120 120),(R Z1410 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1491,Z3517,(R (R (R Z5839 u56 56) u103 103) u120 120)⟩,⟨Z499,(R u128 Z1666 128),Z4249,(R Z7444 u92 92)⟩,⟨Z988,(R u113 Z2506 113),(R (R Z4948 u56 56) u120 120),Z988⟩,⟨Z1213,Z2992,(R Z5453 u86 86),Z1213⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1529 14),Z3654,Z6933⟩,⟨(R u107 Z557 107),(R u109 (R u102 Z1925 102) 109),(R (R Z4712 u56 56) u120 120),Z7597⟩,⟨Z1016,(R u113 Z2550 113),Z5011,Z1016⟩,⟨Z1307,(R u107 Z3045 107),(R (R Z5547 u56 56) u120 120),Z1307⟩⟩,⟨⟨(R u1 Z213 1),Z1573,Z3810,(R Z6997 u92 92)⟩,⟨(R u14 Z696 14),Z2201,(R (R (R Z4795 u56 56) u72 72) u120 120),(R u14 Z696 14)⟩,⟨(R Z1093 u86 86),(R Z2651 u56 56),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z1093 u86 86)⟩,⟨Z1341,Z3158,(R (R (R Z5621 u56 56) u100 100) u120 120),Z1341⟩⟩,⟨⟨Z343,Z1606,Z3881,Z7263⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2246 43),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1111,(R (R Z2837 u103 103) u120 120),(R (R (R Z5294 u56 56) u103 103) u120 120),Z1111⟩,⟨Z1416,(R Z3263 u111 111),Z5707,Z1416⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1513,Z3569,Z5862⟩,⟨(R Z506 u78 78),(R u113 (R u65 Z1723 65) 113),(R Z4326 u86 86),Z7456⟩,⟨Z993,(R u113 Z2510 113),(R (R Z4959 u86 86) u103 103),Z993⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z2998,(R (R (R Z5469 u56 56) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1535 14),Z3708,Z6941⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R u102 Z1994 102) u110 110),(R Z4734 u72 72),(R Z7647 u92 92)⟩,⟨Z1028,(R u113 Z2557 113),(R (R (R Z5025 u56 56) u100 100) u120 120),Z1028⟩,⟨Z1312,(R Z3074 u64 64),(R (R Z5581 u56 56) u120 120),Z1312⟩⟩,⟨⟨(R u65 Z227 65),Z1579,Z3859,Z7027⟩,⟨(R (R Z774 u80 80) u111 111),(R Z2205 u108 108),(R (R (R (R Z4809 u56 56) u72 72) u86 86) u120 120),(R (R Z774 u80 80) u111 111)⟩,⟨Z1099,(R u49 Z2688 49),Z5235,Z1099⟩,⟨Z1353,(R u128 Z3185 128),(R (R Z5649 u56 56) u120 120),Z1353⟩⟩,⟨⟨(R u65 Z434 65),Z1612,Z3886,Z7406⟩,⟨Z894,(R u45 Z2311 45),(R (R (R (R Z4872 u56 56) u72 72) u100 100) u120 120),Z894⟩,⟨Z1115,(R u113 Z2928 113),(R (R Z5309 u56 56) u120 120),Z1115⟩,⟨Z1420,(R u128 (R u112 Z3302 112) 128),(R (R Z5748 u56 56) u120 120),Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1426,Z3328,(R (R Z5775 u56 56) u120 120)⟩,⟨(R u14 Z471 14),Z1617,(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z7424 u92 92)⟩,⟨(R Z932 u86 86),(R u45 Z2335 45),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z932 u86 86)⟩,⟨Z1186,Z2960,(R (R Z5378 u56 56) u120 120),Z1186⟩⟩,⟨⟨(R u65 Z65 65),Z1519,Z3593,Z6066⟩,⟨Z512,(R (R Z1833 u100 100) u103 103),(R (R Z4538 u56 56) u120 120),Z7507⟩,⟨Z999,(R u113 Z2516 113),Z4978,Z999⟩,⟨Z1258,(R u107 Z3028 107),(R (R (R Z5505 u56 56) u86 86) u120 120),Z1258⟩⟩,⟨⟨Z160,Z1552,Z3722,Z6967⟩,⟨(R u45 (R u14 Z628 14) 45),(R u109 (R u107 Z2129 107) 109),(R Z4750 u72 72),Z7700⟩,⟨Z1044,(R u113 Z2605 113),(R (R Z5053 u56 56) u120 120),Z1044⟩,⟨Z1322,(R u45 Z3108 45),Z5587,Z1322⟩⟩,⟨⟨(R u65 Z239 65),Z1588,Z3873,(R Z7228 u92 92)⟩,⟨(R u16 (R u14 Z780 14) 16),(R u43 Z2224 43),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1104,(R u113 Z2725 113),(R (R Z5254 u56 56) u120 120),Z1104⟩,⟨(R Z1407 u92 92),(R u128 Z3199 128),Z5671,(R Z1407 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1466,Z3456,(R (R Z5785 u56 56) u120 120)⟩,⟨Z488,(R u16 Z1631 16),(R (R Z4106 u56 56) u120 120),(R Z7434 u92 92)⟩,⟨Z970,(R u45 (R u43 Z2394 43) 45),(R Z4922 u86 86),Z970⟩,⟨Z1196,Z2986,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1196⟩⟩,⟨⟨(R u65 Z69 65),Z1526,Z3616,(R Z6839 u92 92)⟩,⟨(R u107 Z548 107),(R Z1862 u40 40),(R (R Z4678 u56 56) u120 120),Z7569⟩,⟨Z1004,(R u113 Z2521 113),Z4999,Z1004⟩,⟨Z1301,(R u107 Z3041 107),Z5520,Z1301⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z1570 u78 78) u86 86),Z3769,Z6978⟩,⟨(R u109 Z663 109),Z2176,(R Z4782 u72 72),(R Z7739 u92 92)⟩,⟨(R Z1089 u86 86),Z2628,(R Z5209 u86 86),(R Z1089 u86 86)⟩,⟨Z1338,(R u109 Z3147 109),(R (R Z5613 u56 56) u120 120),Z1338⟩⟩,⟨⟨Z310,Z1599,Z3878,Z7258⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z4848 u72 72),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1108,(R (R Z2782 u86 86) u120 120),(R (R Z5273 u56 56) u120 120),Z1108⟩,⟨(R Z1411 u92 92),(R Z3235 u64 64),(R (R Z5704 u56 56) u120 120),(R Z1411 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1494,Z3521,(R (R Z5857 u56 56) u120 120)⟩,⟨Z500,(R (R Z1672 u80 80) u92 92),Z4251,(R Z7448 u92 92)⟩,⟨Z990,(R u113 Z2507 113),(R Z4953 u86 86),Z990⟩,⟨Z1215,Z2993,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1215⟩⟩,⟨⟨(R u65 Z115 65),(R u14 Z1531 14),Z3656,Z6934⟩,⟨Z559,(R u104 (R u102 Z1970 102) 104),(R (R Z4714 u56 56) u120 120),Z7601⟩,⟨Z1021,(R u113 Z2552 113),(R (R Z5017 u56 56) u120 120),Z1021⟩,⟨Z1308,Z3047,(R (R (R Z5555 u56 56) u100 100) u120 120),Z1308⟩⟩,⟨⟨(R u65 Z221 65),Z1574,Z3830,Z7004⟩,⟨Z724,(R (R Z2202 u108 108) u110 110),(R Z4796 u72 72),Z724⟩,⟨Z1096,(R (R Z2675 u100 100) u120 120),(R Z5219 u86 86),Z1096⟩,⟨Z1350,(R Z3181 u64 64),(R (R Z5639 u56 56) u120 120),Z1350⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z1608,Z3882,Z7399⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2250 43),(R Z4865 u72 72),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1112,(R (R Z2838 u103 103) u120 120),(R (R Z5299 u56 56) u120 120),Z1112⟩,⟨Z1417,(R u128 (R u112 Z3293 112) 128),(R (R Z5713 u56 56) u120 120),Z1417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1514,Z3572,(R (R Z5869 u56 56) u120 120)⟩,⟨(R Z507 u78 78),Z1731,(R (R Z4454 u56 56) u120 120),Z7457⟩,⟨Z994,(R u113 Z2511 113),(R (R (R Z4962 u56 56) u86 86) u120 120),Z994⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z2999,(R (R (R (R Z5477 u56 56) u86 86) u100 100) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u14 Z1536 14),Z3710,Z6942⟩,⟨(R (R Z615 u92 92) u108 108),(R Z2021 u40 40),(R Z4737 u72 72),(R Z7648 u92 92)⟩,⟨(R Z1036 u92 92),(R u113 Z2558 113),(R (R (R Z5038 u56 56) u103 103) u120 120),(R Z1036 u92 92)⟩,⟨Z1314,(R Z3075 u64 64),(R (R Z5582 u56 56) u120 120),Z1314⟩⟩,⟨⟨(R u65 Z231 65),Z1583,Z3860,Z7031⟩,⟨(R (R Z775 u80 80) u111 111),(R u43 Z2210 43),(R (R Z4810 u72 72) u86 86),(R (R Z775 u80 80) u111 111)⟩,⟨Z1100,(R u49 Z2699 49),Z5236,Z1100⟩,⟨(R Z1354 u92 92),(R u128 Z3186 128),(R (R Z5659 u56 56) u120 120),(R Z1354 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1613,(R Z3976 u72 72),Z7411⟩,⟨Z923,(R u45 Z2312 45),(R (R (R (R Z4885 u56 56) u72 72) u103 103) u120 120),Z923⟩,⟨Z1148,Z2946,Z5311,Z1148⟩,⟨Z1421,(R u128 (R u112 Z3306 112) 128),(R (R Z5749 u56 56) u120 120),Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1428,Z3397,Z5778⟩,⟨(R u14 Z472 14),Z1618,(R (R (R Z4035 u56 56) u72 72) u120 120),Z7425⟩,⟨(R Z934 u86 86),(R u45 (R u14 Z2336 14) 45),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z934 u86 86)⟩,⟨Z1188,Z2962,(R (R Z5413 u56 56) u120 120),Z1188⟩⟩,⟨⟨(R u65 Z66 65),(R u14 Z1522 14),Z3595,Z6755⟩,⟨(R u107 Z542 107),Z1840,(R (R Z4540 u56 56) u120 120),(R Z7522 u92 92)⟩,⟨Z1000,(R u113 Z2517 113),(R (R Z4987 u56 56) u120 120),Z1000⟩,⟨Z1267,(R u107 Z3033 107),Z5509,Z1267⟩⟩,⟨⟨Z175,Z1558,Z3735,Z6968⟩,⟨(R u109 Z657 109),(R u109 (R u107 Z2139 107) 109),(R Z4774 u72 72),Z7703⟩,⟨Z1065,(R u113 Z2614 113),Z5055,Z1065⟩,⟨Z1325,(R u45 Z3115 45),(R (R Z5594 u56 56) u120 120),Z1325⟩⟩,⟨⟨(R u14 Z261 14),Z1590,Z3874,Z7229⟩,⟨(R u16 (R u14 Z788 14) 16),(R u43 Z2225 43),(R Z4835 u72 72),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1105,(R u113 Z2726 113),Z5257,Z1105⟩,⟨(R Z1408 u92 92),Z3211,(R (R Z5694 u56 56) u120 120),(R Z1408 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1489,Z3458,(R (R (R Z5803 u56 56) u100 100) u120 120)⟩,⟨Z489,(R Z1647 u64 64),(R (R Z4108 u56 56) u120 120),Z7435⟩,⟨Z971,(R u45 (R u43 Z2395 43) 45),(R (R Z4933 u56 56) u120 120),Z971⟩,⟨Z1203,Z2988,(R Z5443 u86 86),Z1203⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1527 14),Z3619,(R Z6840 u92 92)⟩,⟨(R u107 Z551 107),Z1890,(R (R Z4680 u56 56) u120 120),Z7574⟩,⟨Z1007,(R u49 Z2526 49),Z5001,Z1007⟩,⟨Z1304,(R u107 Z3042 107),Z5531,Z1304⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z1571 u78 78) u86 86),Z3774,Z6979⟩,⟨(R u109 Z664 109),Z2177,(R Z4783 u72 72),Z7787⟩,⟨(R Z1090 u86 86),Z2636,(R Z5210 u86 86),(R Z1090 u86 86)⟩,⟨Z1339,(R u109 Z3150 109),Z5614,Z1339⟩⟩,⟨⟨Z320,Z1601,Z3879,Z7260⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2244 43),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1109,Z2807,(R (R (R Z5281 u56 56) u100 100) u120 120),Z1109⟩,⟨Z1412,(R Z3236 u64 64),Z5705,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,Z3525,(R (R Z5858 u56 56) u120 120)⟩,⟨Z501,(R u113 (R u65 Z1714 65) 113),(R Z4318 u86 86),(R Z7449 u92 92)⟩,⟨Z991,(R u113 Z2508 113),(R Z4954 u86 86),Z991⟩,⟨Z1218,Z2994,(R Z5461 u86 86),Z1218⟩⟩,⟨⟨(R u65 Z116 65),Z1532,Z3680,(R Z6936 u92 92)⟩,⟨Z565,(R u102 Z1975 102),(R (R Z4716 u56 56) u120 120),(R Z7643 u92 92)⟩,⟨Z1025,(R u113 Z2553 113),Z5018,Z1025⟩,⟨Z1309,Z3052,(R Z5558 u100 100),Z1309⟩⟩,⟨⟨(R u65 Z225 65),Z1576,Z3833,Z7005⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z2203 u108 108) u110 110),(R Z4797 u72 72),(R (R Z772 u80 80) u111 111)⟩,⟨Z1097,(R (R Z2679 u100 100) u120 120),(R Z5221 u86 86),Z1097⟩,⟨Z1351,(R Z3182 u64 64),(R (R Z5647 u56 56) u120 120),Z1351⟩⟩,⟨⟨(R u16 Z370 16),Z1610,Z3883,(R Z7401 u92 92)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2252 43),(R Z4866 u72 72),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1113,Z2916,(R (R Z5307 u56 56) u120 120),Z1113⟩,⟨Z1418,(R u128 (R u112 Z3296 112) 128),(R (R Z5739 u56 56) u120 120),Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1515,Z3574,(R (R Z5870 u56 56) u120 120)⟩,⟨(R Z508 u78 78),(R u102 Z1774 102),(R (R Z4498 u56 56) u120 120),Z7459⟩,⟨Z996,(R u113 Z2512 113),(R Z4963 u86 86),Z996⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R u43 Z3005 43),(R (R (R Z5495 u56 56) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1538 14),Z3713,Z6959⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z2022,(R Z4740 u72 72),Z7656⟩,⟨(R Z1037 u92 92),(R u49 Z2579 49),(R (R Z5043 u56 56) u120 120),(R Z1037 u92 92)⟩,⟨Z1316,(R Z3077 u64 64),(R (R Z5583 u56 56) u120 120),Z1316⟩⟩,⟨⟨(R u65 Z232 65),Z1585,Z3861,Z7193⟩,⟨(R Z776 u111 111),(R u43 Z2211 43),(R (R Z4812 u72 72) u86 86),(R Z776 u111 111)⟩,⟨Z1101,(R u49 Z2700 49),(R (R Z5243 u56 56) u120 120),Z1101⟩,⟨(R Z1355 u92 92),(R u128 Z3188 128),Z5662,(R Z1355 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1614,(R Z4008 u72 72),(R Z7413 u92 92)⟩,⟨Z924,(R u109 Z2324 109),(R (R (R Z4890 u56 56) u72 72) u120 120),Z924⟩,⟨Z1175,Z2950,Z5312,Z1175⟩,⟨Z1422,(R u128 (R u112 Z3309 112) 128),Z5752,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1429,Z3451,(R (R Z5783 u56 56) u120 120)⟩,⟨Z475,Z1620,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7429⟩,⟨Z959,(R u45 (R u14 Z2339 14) 45),(R Z4901 u72 72),Z959⟩,⟨Z1193,Z2965,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1193⟩⟩,⟨⟨(R u65 Z67 65),Z1523,Z3596,Z6784⟩,⟨(R u107 Z545 107),Z1853,(R (R Z4574 u56 56) u120 120),(R Z7526 u92 92)⟩,⟨Z1002,(R u113 Z2518 113),Z4988,Z1002⟩,⟨Z1281,(R u107 Z3035 107),Z5510,Z1281⟩⟩,⟨⟨Z181,(R (R Z1566 u78 78) u86 86),Z3739,(R Z6972 u92 92)⟩,⟨(R u109 Z659 109),(R u109 (R u107 Z2141 107) 109),(R (R (R Z4780 u56 56) u72 72) u120 120),(R Z7733 u92 92)⟩,⟨Z1083,(R u113 Z2616 113),Z5056,Z1083⟩,⟨Z1329,(R u45 Z3121 45),Z5595,Z1329⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z1591,Z3875,(R Z7248 u92 92)⟩,⟨(R u16 (R u14 Z789 14) 16),(R u107 Z2234 107),(R Z4836 u72 72),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1106,Z2734,(R (R Z5264 u56 56) u120 120),Z1106⟩,⟨(R Z1409 u92 92),(R Z3232 u64 64),(R (R Z5702 u56 56) u120 120),(R Z1409 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1490,Z3506,(R (R (R Z5811 u56 56) u100 100) u120 120)⟩,⟨Z495,(R u128 Z1655 128),(R (R Z4240 u56 56) u120 120),Z7442⟩,⟨Z985,(R u49 Z2505 49),Z4934,Z985⟩,⟨Z1212,Z2991,(R Z5451 u86 86),Z1212⟩⟩,⟨⟨(R u65 Z71 65),Z1528,Z3620,Z6908⟩,⟨(R u107 Z556 107),(R u109 (R u102 Z1924 102) 109),(R (R Z4710 u56 56) u120 120),(R Z7593 u92 92)⟩,⟨Z1009,(R u49 Z2528 49),(R (R Z5008 u56 56) u120 120),Z1009⟩,⟨Z1305,(R u107 Z3044 107),(R (R Z5538 u56 56) u120 120),Z1305⟩⟩,⟨⟨(R u1 Z200 1),Z1572,Z3800,(R Z6992 u92 92)⟩,⟨(R u16 (R u14 Z683 14) 16),Z2178,(R Z4789 u72 72),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1091 u86 86),Z2648,(R Z5211 u86 86),(R Z1091 u86 86)⟩,⟨Z1340,(R u109 Z3151 109),Z5616,Z1340⟩⟩,⟨⟨Z340,Z1604,Z3880,Z7261⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2245 43),(R Z4858 u72 72),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1110,(R (R Z2834 u103 103) u120 120),(R Z5282 u100 100),Z1110⟩,⟨Z1414,(R u128 Z3246 128),Z5706,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1501,Z3566,(R (R Z5859 u56 56) u120 120)⟩,⟨Z505,(R u113 (R u65 Z1720 65) 113),(R Z4322 u86 86),(R Z7451 u92 92)⟩,⟨Z992,(R u113 Z2509 113),(R Z4955 u86 86),Z992⟩,⟨Z1232,Z2995,(R Z5463 u86 86),Z1232⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1533 14),Z3684,Z6937⟩,⟨(R (R Z613 u80 80) u108 108),(R u104 (R u102 Z1981 102) 104),(R (R Z4720 u56 56) u120 120),(R Z7644 u92 92)⟩,⟨Z1027,(R u113 Z2556 113),(R Z5023 u100 100),Z1027⟩,⟨Z1311,(R Z3073 u64 64),(R (R Z5573 u56 56) u120 120),Z1311⟩⟩,⟨⟨(R u65 Z226 65),Z1577,Z3858,Z7006⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z2204 u108 108) u110 110),(R Z4798 u72 72),(R (R Z773 u80 80) u111 111)⟩,⟨Z1098,(R (R Z2680 u100 100) u120 120),(R (R Z5231 u56 56) u120 120),Z1098⟩,⟨Z1352,Z3183,(R (R Z5648 u56 56) u120 120),Z1352⟩⟩,⟨⟨(R Z376 u40 40),Z1611,Z3884,Z7402⟩,⟨Z883,(R u45 Z2301 45),(R Z4867 u72 72),Z883⟩,⟨Z1114,(R u113 Z2921 113),(R (R Z5308 u56 56) u120 120),Z1114⟩,⟨Z1419,(R u128 (R u112 Z3300 112) 128),(R (R Z5747 u56 56) u120 120),Z1419⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1517,Z3589,(R (R Z5871 u56 56) u120 120)⟩,⟨(R Z510 u78 78),(R u102 Z1775 102),(R (R Z4500 u56 56) u120 120),Z7479⟩,⟨Z997,(R u113 Z2514 113),(R Z4965 u86 86),Z997⟩,⟨Z1254,(R u43 Z3009 43),(R (R (R Z5503 u56 56) u86 86) u120 120),Z1254⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1539 14),Z3715,(R Z6961 u92 92)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u45 (R u43 Z2103 43) 45),(R (R (R Z4747 u56 56) u72 72) u120 120),(R Z7688 u92 92)⟩,⟨(R Z1040 u92 92),(R u113 Z2603 113),(R (R Z5051 u56 56) u120 120),(R Z1040 u92 92)⟩,⟨Z1318,(R Z3078 u64 64),Z5585,Z1318⟩⟩,⟨⟨(R u65 Z233 65),Z1586,Z3862,Z7206⟩,⟨(R u16 (R u14 Z778 14) 16),(R u43 Z2213 43),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1102,(R u113 Z2712 113),Z5245,Z1102⟩,⟨Z1383,(R u128 Z3195 128),(R (R Z5668 u56 56) u120 120),Z1383⟩⟩,⟨⟨Z455,Z1615,(R Z4012 u72 72),Z7414⟩,⟨(R Z930 u86 86),(R u109 Z2327 109),(R Z4891 u72 72),(R Z930 u86 86)⟩,⟨Z1177,Z2958,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1177⟩,⟨Z1423,(R u128 (R Z3312 u120 120) 128),(R (R (R Z5757 u56 56) u100 100) u120 120),Z1423⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11946 ok11946)
