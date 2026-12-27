import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s20968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94566456066072) (lf 57349) (lf 57349)) (node (lf 61027123601455) (lf 116009886015530) (lf 61027123601455) (lf 61027123601455)) (node (lf 581655) (lf 828740400788733966) (lf 581655) (lf 581655)) (lf 16980549861)) (node (node (lf 13624254603) (lf 6442975272) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 1044957719029415956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 8560081977201117233194) (lf 1827023) (lf 1827023)) (lf 8120967233)) (node (node (lf 12282159251) (lf 102263037575214) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260913) (lf 122607492366386) (lf 35738356260913) (lf 35738356260913)) (lf 108807456308923179341512744) (lf 3293509)) (node (node (lf 57728185999397) (lf 112158642372672) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 8781415865796572561416) (lf 114912724033677) (lf 114912724033677)) (lf 132507192090831) (lf 94568939520044))) (node (node (node (lf 7158066364012550996100) (lf 4295295006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446953) (lf 1044957718224109576) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002143725928598) (lf 8707610890496253411364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136904835801273)) (node (node (lf 1679501) (lf 1117009263874179112) (lf 1679501) (lf 1679501)) (node (lf 34638710399019) (lf 1062972118612672548) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892547) (lf 7231952435987167510576) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 120956615032972) (lf 1135039055815114798) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681115941660810297348) (lf 129756532932668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117024664621449416) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 1135043453861691456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644899552838074382) (lf 8560145008904202862600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584211025) (lf 109962102112320))) (node (node (node (lf 11074183301) (lf 102258876825630) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 116007872462860) (lf 16308953267) (lf 16308953267)) (node (lf 1007643) (lf 855774093315112996) (lf 1007643) (lf 1007643)) (lf 8389615677)) (node (node (lf 14026924169) (lf 837764095133827116) (lf 14026924169) (lf 14026924169)) (node (lf 11658900736126696767532) (lf 950356289807319082) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693605) (lf 1044936275599523896) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 10773348921001831055364) (lf 9298077847537477845046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1071986468652433516) (lf 1646665) (lf 1646665)) (lf 110016824881924623630630988) (lf 3162479)) (node (node (lf 59926672416805) (lf 1135017065716875336) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192781) (lf 7674584201973245181964) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074449) (lf 918844288233209928))) (node (node (node (lf 40134926082057) (lf 113254932529192) (lf 40134926082057) (lf 40134926082057)) (node (lf 134152768077988) (lf 1004400582968360974) (lf 134152768077988) (lf 134152768077988)) (node (lf 9224371956932425629850) (lf 8560081975002093977638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523849841)) (node (node (lf 10134659219) (lf 954857685445673004) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148511) (lf 1071979318270083114) (lf 34638576148511) (lf 34638576148511)) (node (lf 7986815079) (lf 1062977062656868412) (lf 7986815079) (lf 7986815079)) (lf 3227955)) (node (node (lf 1035927981061849222) (lf 1116994970223116346) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 7010501413119470108680) (lf 5302231115) (lf 5302231115)) (lf 132507057627309) (lf 3441023)) (node (node (lf 130304007577741) (lf 1080980466318442580) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 828739301277106188) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 136352529055840)))) (node (node (node (node (lf 155655) (lf 6442975256) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 950349690455752712) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827033) (lf 1071934784022216718) (lf 1827033) (lf 1827033)) (lf 16712130803)) (node (node (lf 7453250302387237781643) (lf 8456241192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 1004396186398179364) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 882798990016872490) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 136347495432238) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592305) (lf 1071979318806954034) (lf 4362592305) (lf 4362592305)) (lf 136905372803303) (lf 3391821)) (node (node (lf 57727649128457) (lf 113258154016832) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 7674647250169005228040) (lf 130305886822541) (lf 130305886822541)) (lf 1080995317913796814) (lf 10939269166))) (node (node (node (lf 4630585349) (lf 837764092583575582) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333678124) (lf 1004380791624548364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120901717) (lf 7010528450110397169700) (lf 8120901717) (lf 8120901717)) (lf 9187586568371679461560)) (node (node (lf 13758734477) (lf 8456503336) (lf 13758734477) (lf 13758734477)) (node (lf 105015911211163) (lf 1004396186532397094) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925283) (lf 882802288551755824) (lf 1925283) (lf 1925283)) (lf 3293461)) (node (node (lf 303139) (lf 138546921832494) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1004410481794383934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960491) (lf 3473761)) (node (node (lf 26941055131685) (lf 7822338331533634011208) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 8560226073697495678984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695761) (lf 10939531328))) (node (node (node (lf 1006706695) (lf 136347495432222) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 1004410478438940684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810635) (lf 1062939679261163556) (lf 1810635) (lf 1810635)) (lf 68727329366077)) (node (node (lf 11879424137) (lf 954857684640202796) (lf 11879424137) (lf 11879424137)) (node (lf 1564735) (lf 116009885728810) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1044939574134423612) (lf 15906709733) (lf 15906709733)) (lf 3211559)) (node (node (lf 1026915284114751620) (lf 100064014630966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 7231754255613330292744) (lf 57729796874249) (lf 57729796874249)) (lf 110016824881924623227781164) (lf 3178869)) (node (node (lf 33538124849165) (lf 1117004865827766348) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078755400) (lf 6494019602851450667020) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507057856689) (lf 927853686511222860))) (node (node (node (lf 9740205152083657170950) (lf 100059853537320) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1499191) (lf 1004410478573158414) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 936839987327369254) (lf 8389369933) (lf 8389369933)) (lf 8523817057)) (node (node (lf 46730922074117) (lf 1135001672419639340) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216705567) (lf 1004403883784994864) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040927463) (lf 7674728344649111994430) (lf 16040927463) (lf 16040927463)) (lf 3178809)) (node (node (lf 22542605918217) (lf 1116994970625966138) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 8707601867903835865096) (lf 15772278987) (lf 15772278987)) (lf 9298240007368016167116) (lf 13087014936)) (node (node (lf 8707655931444491223180) (lf 1117009264277127252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135043605) (lf 936825693676208140) (lf 64327135043605) (lf 64327135043605)) (lf 13724936101522781798484) (lf 13087260768)))) (node (node (node (node (lf 1138821) (lf 131948912312344) (lf 1138821) (lf 1138821)) (node (lf 61027123585063) (lf 1004396184519131144) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728711) (lf 855765297222090772) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 9887797121270128132100) (lf 1117002666804314152) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136281) (lf 1004403882979688484) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1071950177185005610) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 1269907) (lf 109957605818414) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 1004417078461595704) (lf 4362543153) (lf 4362543153)) (lf 132506789388489) (lf 3457359)) (node (node (lf 90068884532267570048622626) (lf 116556688949312) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8707854109071898132620) (lf 882780298319200264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385) (lf 131954482479150))) (node (node (node (lf 2483200005) (lf 102258474074142) (lf 2483200005) (lf 2483200005)) (node (lf 16107577516) (lf 1004393985764278284) (lf 16107577516) (lf 16107577516)) (node (lf 6510288921) (lf 792723698397610020) (lf 6510288921) (lf 6510288921)) (lf 8389615675)) (node (node (lf 13892706439) (lf 1135043453861691432) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078618) (lf 122606687060006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 1071953475719888944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 1351843) (lf 900819985864589366) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 1071979319612260414) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 3309929)) (node (node (lf 33538124898341) (lf 918844283602698312) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523156041) (lf 639588116927201292) (lf 44535523156041) (lf 44535523156041)) (lf 62129722499121) (lf 136350381572160))) (node (node (node (lf 10134560903) (lf 94562295316520) (lf 10134560903) (lf 10134560903)) (node (lf 12013838485) (lf 1062972117002059788) (lf 12013838485) (lf 12013838485)) (node (lf 2056415) (lf 8707718976887310499876) (lf 2056415) (lf 2056415)) (lf 139105000128748)) (node (node (lf 14027202701) (lf 1135001672419377196) (lf 14027202701) (lf 14027202701)) (node (lf 69823350956091) (lf 950367284923760682) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443613413) (lf 936856480001851452) (lf 16443613413) (lf 16443613413)) (lf 3162411)) (node (node (lf 88859811120685952419553314) (lf 900822184887844922) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595131529) (lf 7010402333927667777544) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757) (lf 3309941)) (node (node (lf 97318390292645) (lf 1080976069211586636) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 7674611223571009454092) (lf 16174948559) (lf 16174948559)) (lf 1085498367919587504) (lf 1135019269370642508))) (node (node (node (lf 1006739467) (lf 918836583665713192) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1071979316391034894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 1098969576328626214) (lf 16980353229) (lf 16980353229)) (lf 8523620417)) (node (node (lf 1220755) (lf 1116987274044571692) (lf 1220755) (lf 1220755)) (node (lf 69823216607263) (lf 950367285326413872) (lf 69823216607263) (lf 69823216607263)) (lf 16040911047) (lf 3244349)) (node (node (lf 57727649128487) (lf 1080973869248479296) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 7674593206973476683784) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 13087014942)) (node (node (lf 26941189349415) (lf 131949851967584) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 1098955282677465100) (lf 134704470204565) (lf 134704470204565)) (lf 16712114419) (lf 1135043458626453624)))) (node (node (node (node (lf 1597575) (lf 138546921832472) (lf 1597575) (lf 1597575)) (node (lf 26941189365801) (lf 122604673794056) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023647) (lf 747687702123823140) (lf 2023647) (lf 2023647)) (lf 8121032761)) (node (node (lf 13758472331) (lf 113256140750888) (lf 13758472331) (lf 13758472331)) (node (lf 11511308769138242404392) (lf 950373881590972452) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876163) (lf 8707800044979138199594) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 1269909) (lf 131948912312366) (lf 1269909) (lf 1269909)) (node (lf 1663171) (lf 1099000916973879352) (lf 1663171) (lf 1663171)) (lf 1117024664621465828) (lf 3408215)) (node (node (lf 129205167038635) (lf 8456503360) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 1071931485487333384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946225) (lf 100066497396790))) (node (node (node (lf 11074084997) (lf 837769590141796382) (lf 11074084997) (lf 11074084997)) (node (lf 11289920813158002606098) (lf 1004399483322499084) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711885013) (lf 8707655926492527198244) (lf 16711885013) (lf 16711885013)) (lf 16980598971)) (node (node (lf 11879440525) (lf 918828887084220460) (lf 11879440525) (lf 11879440525)) (node (lf 68723839311931) (lf 1044957720237375526) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 9002866888664269963312) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 1351717) (lf 1080963973643763766) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1062972121565462608) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 3244397)) (node (node (lf 59927477723179) (lf 1117002666804510792) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 6493992581253686394892) (lf 62127843434569) (lf 62127843434569)) (lf 7583965233) (lf 138546787147840))) (node (node (node (lf 11208351879) (lf 94566456066088) (lf 11208351879) (lf 11208351879)) (node (lf 16443187365) (lf 1004393985898496014) (lf 16443187365) (lf 16443187365)) (node (lf 1728667) (lf 765703200144965670) (lf 1728667) (lf 1728667)) (lf 139104597410012)) (node (node (lf 1712305) (lf 7600977387255553949740) (lf 1712305) (lf 1712305)) (node (lf 35738356146207) (lf 1044951123436044330) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547813) (lf 1098986069003108412) (lf 16443547813) (lf 16443547813)) (lf 3211569)) (node (node (lf 127005875298439) (lf 102263037624378) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 6125057697579801018376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057823949) (lf 3219847)) (node (node (lf 130303739125925) (lf 1080977167783559246) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118984) (lf 792710504258076684) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1990771) (lf 116561319559252))) (node (node (node (lf 5033517067) (lf 109955995140136) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 1004399483859370004) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 8560226090190170095654) (lf 794719) (lf 794719)) (lf 8389533761)) (node (node (lf 2080579607) (lf 1135007169977434158) (lf 2080579607) (lf 2080579607)) (node (lf 1564858) (lf 1062972119417978928) (lf 1564858) (lf 1564858)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 31339370061861) (lf 112156629106752) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 765686707470549000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826572574767) (lf 10939777064)) (node (node (lf 34637904994343) (lf 9298276037806919712880) (lf 34637904994343) (lf 34637904994343)) (node (lf 9002984002601856041108) (lf 738668408241160206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980582645) (lf 138546786926616))))) (node (node (node (node (node (lf 90117) (lf 100059853537304) (lf 90117) (lf 90117)) (node (lf 61026184060943) (lf 1004379691844468744) (lf 61026184060943) (lf 61026184060943)) (node (lf 974871) (lf 882783596854083598) (lf 974871) (lf 974871)) (lf 16980549845)) (node (node (lf 11476787339) (lf 131948912050216) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 1062972117538930708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517712) (lf 8707655929791062081578) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 7584096321)) (node (node (lf 12282159239) (lf 109955995140142) (lf 12282159239) (lf 12282159239)) (node (lf 4362592317) (lf 1004407182454145074) (lf 4362592317) (lf 4362592317)) (lf 108807751456828358694338600) (lf 3408201)) (node (node (lf 57727112224777) (lf 113256140750912) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 792708305234821128) (lf 121510062301325) (lf 121510062301325)) (lf 132507192058063) (lf 107213927219244))) (node (node (node (lf 1089541) (lf 6442778654) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681343016) (lf 1062972116733624328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777753) (lf 6494019616045590200356) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 13758734477) (lf 131948912312360) (lf 13758734477) (lf 13758734477)) (node (lf 33539064487979) (lf 1071979317867429924) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 7674674293757002055728) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 10551960982613777399830) (lf 131949851967534) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 129757338239036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3375457)) (node (node (lf 8633913990596238000266) (lf 136347898544192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 8781505937789120135176) (lf 131405666967695) (lf 131405666967695)) (lf 7584210993) (lf 109964249595968))) (node (node (node (lf 13221666949) (lf 102263037575198) (lf 13221666949) (lf 13221666949)) (node (lf 12550824083) (lf 122604942229516) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608356753915930) (lf 882795691481989156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389566573)) (node (node (lf 1450127) (lf 837764097147093036) (lf 1450127) (lf 1450127)) (node (lf 1423205656265465914) (lf 1004399485335765034) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564549) (lf 1062950674377441336) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 10773348923200854310916) (lf 1080963973644025910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1099008066416705644) (lf 57729796874309) (lf 57729796874309)) (lf 110016824881924623630630956) (lf 3285391)) (node (node (lf 33538393350157) (lf 927853679867445324) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 8560027917512914272268) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074417) (lf 927851487487967304))) (node (node (node (lf 9740061028098481635332) (lf 6442827816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134152768077972) (lf 1004403881503293454) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510321749) (lf 828753594928267302) (lf 6510321749) (lf 6510321749)) (lf 8523849825)) (node (node (lf 7748434236364146507923) (lf 954857687458938924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1098994318964588586) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274567) (lf 1071984262045827132) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 1035927981061849222) (lf 1135009369001033786) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 7231862342004387381256) (lf 13893214411) (lf 13893214411)) (lf 139104127590605) (lf 3473791)) (node (node (lf 130303739076749) (lf 1117009263874277460) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 8707691942095406694412) (lf 1990867) (lf 1990867)) (lf 68727597867093) (lf 138549404860512)))) (node (node (node (node (lf 155659) (lf 131948912050200) (lf 155659) (lf 155659)) (node (lf 34637770743823) (lf 1004392885984198664) (lf 34637770743823) (lf 34637770743823)) (node (lf 1777863) (lf 7674701296663068655630) (lf 1777863) (lf 1777863)) (lf 16712130791)) (node (node (lf 1155085) (lf 918844280247222312) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 950356289404665892) (lf 35737953558553) (lf 35737953558553)) (node (lf 827427) (lf 936842186350624810) (lf 827427) (lf 827427)) (lf 3227907)) (node (node (lf 84628054252196339615170568) (lf 138546787123246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222010417) (lf 122607895019576) (lf 35738222010417) (lf 35738222010417)) (lf 132506789404873) (lf 3359055)) (node (node (lf 57728185999369) (lf 116554675683392) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 828737102253850632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131957436268750) (lf 13086752814))) (node (node (node (lf 1409392645) (lf 94564442800158) (lf 1409392645) (lf 1409392645)) (node (lf 11216124835161333678120) (lf 1004384090159480844) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5973385241) (lf 7674611236765148987428) (lf 5973385241) (lf 5973385241)) (lf 1121531562716496056)) (node (node (lf 1171471) (lf 1117024657037197352) (lf 1171471) (lf 1171471)) (node (lf 138001528610987) (lf 1004399485067329574) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990851) (lf 936845484885508144) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 319523) (lf 837769590544482358) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1004417078864248894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3178857)) (node (node (lf 33538393350187) (lf 918844281589432392) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125265038) (lf 8707800026287440527368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695729) (lf 13087014976))) (node (node (node (lf 2617319431) (lf 8456241182) (lf 2617319431) (lf 2617319431)) (node (lf 12416606373) (lf 950373879980359692) (lf 12416606373) (lf 12416606373)) (node (lf 2056413) (lf 1071946878650122276) (lf 2056413) (lf 2056413)) (lf 139105067245805)) (node (node (lf 14026907785) (lf 94564442964012) (lf 14026907785) (lf 14026907785)) (node (lf 35738356244535) (lf 122606955495466) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443580645) (lf 1062953972912341052) (lf 16443580645) (lf 16443580645)) (lf 3227943)) (node (node (lf 1368103) (lf 1080963974583681078) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7674476113383164837896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104396091627) (lf 3195253)) (node (node (lf 59927477723173) (lf 1135019264605683788) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595533) (lf 6789167508031340363788) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081) (lf 954875284275494988))) (node (node (node (lf 9740205152083657170948) (lf 1135007169977434152) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34638441930803) (lf 1004417075643023374) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832804045) (lf 1044926379994873894) (lf 14832804045) (lf 14832804045)) (lf 8523817025)) (node (node (lf 1243006692703223812) (lf 94566456492076) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307647519) (lf 116010288382000) (lf 34638307647519) (lf 34638307647519)) (node (lf 16577798375) (lf 8560172060188781084734) (lf 16577798375) (lf 16577798375)) (lf 3277113)) (node (node (lf 57727112241189) (lf 918844280247222336) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 6494001586253917896712) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167084) (lf 13087260696)) (node (node (lf 1062946280693907596) (lf 1135023662786642004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 1044912086343712780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13724936103172250566740) (lf 1135039060579942512)))) (node (node (node (node (lf 1335429) (lf 138546787385368) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 1004399483054063624) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023635) (lf 882786895388966932) (lf 2023635) (lf 2023635)) (lf 2039929)) (node (node (lf 1207006484530044932) (lf 109959619084328) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 35737953443865) (lf 116009483075620) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 7231979454286396899370) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1269899) (lf 109959619084334) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 1044957721445335096) (lf 565315) (lf 565315)) (lf 136904835899593) (lf 3244369)) (node (node (lf 90068884478223274941366282) (lf 131948912312384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 936823494652952584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856946281) (lf 138551552344110))) (node (node (node (lf 4630683653) (lf 4295344158) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 950352989259120652) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 7010555471708161441828) (lf 5973286937) (lf 5973286937)) (lf 8523833403)) (node (node (lf 113259295359110) (lf 136347898544168) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004372998013082) (lf 1004407181648838694) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 1098975073886765104) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 1368227) (lf 918834384642506806) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1099000917376532542) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 3342697)) (node (node (lf 24741897609229) (lf 927851480844189768) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 666609714691473420) (lf 53331750412365) (lf 53331750412365)) (lf 7584161873) (lf 136352529055808))) (node (node (node (lf 11208302727) (lf 918828887084204072) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 1071979316256817164) (lf 16443138213) (lf 16443138213)) (node (lf 1826971) (lf 8560226089090658467876) (lf 1826971) (lf 1826971)) (lf 139105000128732)) (node (node (lf 1450121) (lf 94566456229932) (lf 1450121) (lf 1450121)) (node (lf 35738356211759) (lf 1004410480452206634) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676933) (lf 1044942872669356092) (lf 15906676933) (lf 15906676933)) (lf 3195179)) (node (node (lf 88859811084653856798556166) (lf 954865381221597242) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 7674485120582419595272) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639725) (lf 3252619)) (node (node (lf 97318390292621) (lf 9298276018015710412876) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579145) (lf 8560054939110678544396) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919390896) (lf 112163273293900))) (node (node (node (lf 2885787659) (lf 927843783054671912) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 1004393986301149204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810637) (lf 7674701309857208188966) (lf 1810637) (lf 1810637)) (lf 8389599329)) (node (node (lf 1220741) (lf 1135001672554086444) (lf 1220741) (lf 1220741)) (node (lf 12819316918) (lf 1004410480854859824) (lf 12819316918) (lf 12819316918)) (lf 16040911015) (lf 3277117)) (node (node (lf 31338833174537) (lf 1117002666804314176) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 8560036922513145774088) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007367613317292) (lf 131954482479134)) (node (node (lf 34637904994347) (lf 1135043453861691488) (lf 34637904994347) (lf 34637904994347)) (node (lf 9003002018649834406084) (lf 8707718963693170966540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549875) (lf 136352529105016)))) (node (node (node (node (lf 1204363) (lf 3087335454) (lf 1204363) (lf 1204363)) (node (lf 35737416622121) (lf 1004407179635572744) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826967) (lf 7010510435711887654948) (lf 1826967) (lf 1826967)) (lf 136905641238745)) (node (node (lf 1155205) (lf 1080977167783411752) (lf 1155205) (lf 1155205)) (node (lf 16711622839) (lf 1004417077119418404) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 8707908131370195288106) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 1269901) (lf 136347495694382) (lf 1269901) (lf 1269901)) (node (lf 1613893) (lf 122608297689148) (lf 1613893) (lf 1613893)) (lf 1080992019110461640) (lf 3424599)) (node (node (lf 129205167022219) (lf 1117024657037197376) (lf 129205167022219) (lf 129205167022219)) (node (lf 100948774286038799349235726) (lf 1098953083654209544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7584211049) (lf 107214598307894))) (node (node (node (lf 13221568645) (lf 100059853537310) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 1004400582834143244) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711885001) (lf 828752495416639524) (lf 16711885001) (lf 16711885001)) (lf 16846315707)) (node (node (lf 14026924173) (lf 819749694476828716) (lf 14026924173) (lf 14026924173)) (node (lf 68723570860077) (lf 1062972118746890278) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 8560226095687728234544) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 10773096719422698307588) (lf 1116992771199598646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512007) (lf 1071979320820219984) (lf 13490512007) (lf 13490512007)) (lf 9224444023324234301610) (lf 3260781)) (node (node (lf 59926403964941) (lf 1135017065582428232) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 6789140486433576091660) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241) (lf 138551552344128))) (node (node (node (lf 13356032135) (lf 100059182383144) (lf 13356032135) (lf 13356032135)) (node (lf 16443187349) (lf 950352989393338382) (lf 16443187349) (lf 16443187349)) (node (lf 2056395) (lf 792724797909237798) (lf 2056395) (lf 2056395)) (lf 8523735103)) (node (node (lf 936845489046913160) (lf 7822338316140471222316) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 69823350956079) (lf 1044957720505810986) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369543845) (lf 1044949469739221052) (lf 15369543845) (lf 15369543845)) (lf 3244337)) (node (node (lf 100066766635142) (lf 900822186498523194) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262138234951729288) (lf 6272631650169745866760) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057823917) (lf 3416479)) (node (node (lf 130303739125901) (lf 113258154164302) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 7010555458514021908492) (lf 1728595) (lf 1728595)) (lf 7852679219) (lf 1080980471888609364))) (node (node (node (lf 9597722763) (lf 112155286831144) (lf 9597722763) (lf 9597722763)) (node (lf 105015642841255) (lf 1004403881905946644) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 792726996932493354) (lf 778319) (lf 778319)) (lf 8389402689)) (node (node (lf 1677910023) (lf 100064014286894) (lf 1677910023) (lf 1677910023)) (node (lf 1564854) (lf 1071979318672736304) (lf 1564854) (lf 1564854)) (lf 1908841) (lf 3178821)) (node (node (lf 26940786647049) (lf 1080976068271767616) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 7010528434717234380808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856700463) (lf 94568939257900)) (node (node (lf 26941189316623) (lf 1117024657439916144) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002017000365523092) (lf 747675607495917582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114405) (lf 94562295316504))))) (node (node (node (node (node (lf 155653) (lf 109955995140120) (lf 155653) (lf 155653)) (node (lf 34637770743847) (lf 1004380791356112904) (lf 34637770743847) (lf 34637770743847)) (node (lf 103367511432038938879508502) (lf 936826793187835918) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523817079)) (node (node (lf 11476885643) (lf 136347495432232) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 1004393987374891044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 828755793951522858) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 100065692762246) (lf 6442975278) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356228145) (lf 1004410480989077554) (lf 35738356228145) (lf 35738356228145)) (lf 108807751488355205487591464) (lf 3424585)) (node (node (lf 31339370061833) (lf 1117005965339246656) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 7674638242969750470664) (lf 130306155323533) (lf 130306155323533)) (lf 1080995317913796814) (lf 94568939765804))) (node (node (node (lf 872488965) (lf 138546786926622) (lf 872488965) (lf 872488965)) (node (lf 91882494649641645491191848) (lf 1071979315988381704) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510288981) (lf 6789167521225479897124) (lf 6510288981) (lf 6510288981)) (lf 1121531563521933496)) (node (node (lf 11610988677) (lf 136347495694376) (lf 11610988677) (lf 11610988677)) (node (lf 67624059232299) (lf 1099000915631702052) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990891) (lf 8707691961886615994416) (lf 1990891) (lf 1990891)) (lf 3227925)) (node (node (lf 10551960982613777399822) (lf 1135043453861691438) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 130856849883196) (lf 125908377215173) (lf 125908377215173)) (lf 7449976939) (lf 3408225)) (node (node (lf 1053944578863022218) (lf 138546921832512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 7674728314962298044424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856716849) (lf 112163272884288))) (node (node (node (lf 13221798021) (lf 109955995140126) (lf 13221798021) (lf 13221798021)) (node (lf 16308986035) (lf 950363984375562252) (lf 16308986035) (lf 16308986035)) (node (lf 1827037) (lf 936838887815741476) (lf 1827037) (lf 1827037)) (lf 8389566525)) (node (node (lf 1712271) (lf 900814488306450476) (lf 1712271) (lf 1712271)) (node (lf 1423205656064114732) (lf 950357389318963242) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7852564517) (lf 1071957873766400056) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 11611185285) (lf 1116992771199860790) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (lf 110016382146554406048989228) (lf 3342703)) (node (node (lf 59927477755949) (lf 8855365009061525962828) (lf 59927477755949) (lf 59927477755949)) (node (lf 12396716465226540220488) (lf 8707601870102859120652) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 132507191877809) (lf 109964249792584))) (node (node (node (lf 9740205152082650513412) (lf 138546786975784) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134152365310100) (lf 122605076447246) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510321741) (lf 7674674288259443916838) (lf 6510321741) (lf 6510321741)) (lf 8523849793)) (node (node (lf 1220629) (lf 1080958476085887020) (lf 1220629) (lf 1220629)) (node (lf 34638576082975) (lf 1099000916034355242) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047274535) (lf 1071986461069115452) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 26940786663461) (lf 102263037886522) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 7674584199774221926408) (lf 15772262603) (lf 15772262603)) (lf 139104127590573) (lf 3539327)) (node (node (lf 792728653582860428) (lf 1135023662652194900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 855760899175579660) (lf 1728659) (lf 1728659)) (lf 13724936103172250681444) (lf 138551552344160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787123224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585067) (lf 1004393985495842824) (lf 61027123585067) (lf 61027123585067)) (node (lf 2023641) (lf 747678906030800916) (lf 2023641) (lf 2023641)) (lf 16712130743)) (node (node (lf 1206988890263601156) (lf 927851479636181032) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 66524816023607) (lf 1004399484933111844) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1044928579018129450) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 10330573028832560988168) (lf 8456241198) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575929) (lf 1004407182856798264) (lf 4362575929) (lf 4362575929)) (lf 136904835915977) (lf 3408207)) (node (node (lf 32438747504683) (lf 1117009263874179136) (lf 32438747504683) (lf 32438747504683)) (node (lf 8117504253868195217548) (lf 7674674271766769500168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131957436235982) (lf 10939531310))) (node (node (node (lf 2483134469) (lf 94566456066078) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333661736) (lf 950349690724188172) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288969) (lf 8560054952304818077732) (lf 6510288969) (lf 6510288969)) (lf 1121530463204868280)) (node (node (lf 43433863667727) (lf 1135039055815114792) (lf 43433863667727) (lf 43433863667727)) (node (lf 855786745484361882) (lf 1004400584578973734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990819) (lf 1044931877553012784) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 352291) (lf 837769592691966006) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1044957721847988286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3211625)) (node (node (lf 26941055131661) (lf 8855355999663247949896) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 8781587002582412951560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584194641) (lf 131952334995520))) (node (node (node (lf 2617368583) (lf 131948912312350) (lf 2617368583) (lf 2617368583)) (node (lf 12416606357) (lf 1004417075508805644) (lf 12416606357) (lf 12416606357)) (node (lf 1810587) (lf 7674701308757696561188) (lf 1810587) (lf 1810587)) (lf 139104664527069)) (node (node (lf 1450125) (lf 1080958476085624876) (lf 1450125) (lf 1450125)) (node (lf 35738356244527) (lf 950363986388828202) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241477) (lf 1071961172301299772) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 30239724216359) (lf 1116992771602710582) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 6272532570977943535624) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873101) (lf 3228021)) (node (node (lf 59926403915789) (lf 112158642536524) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 765688906493804556) (lf 14027448525) (lf 14027448525)) (lf 132506789224625) (lf 112163273048140))) (node (node (node (lf 109960357789828) (lf 100064014286888) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796967) (lf 1044957718626762766) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353237) (lf 1062940778772791334) (lf 16980353237) (lf 16980353237)) (lf 8523751521)) (node (node (lf 10182981044251920580612) (lf 9298239971626505338924) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216672815) (lf 122607358148656) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257863) (lf 8560226103384309628990) (lf 15638257863) (lf 15638257863)) (lf 3178813)) (node (node (lf 31339370061863) (lf 927851479636181056) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634004080183119200394) (lf 747672308961034248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855504637150434525356) (lf 13086605342)) (node (node (lf 1062944631225090188) (lf 1117024657037197408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 1062926485121630220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028083) (lf 131952335110256)))) (node (node (node (node (lf 1597573) (lf 8456503320) (lf 1597573) (lf 1597573)) (node (lf 61027123585039) (lf 1004400582565707784) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728663) (lf 1062930883168141332) (lf 1728663) (lf 1728663)) (lf 8121131065)) (node (node (lf 1155211) (lf 1135019264605519912) (lf 1155211) (lf 1155211)) (node (lf 66524279021593) (lf 122606552842276) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 7674701312056231444522) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 1532059) (lf 1135020364117164078) (lf 1532059) (lf 1532059)) (node (lf 1614019) (lf 1062972119954849848) (lf 1614019) (lf 1614019)) (lf 136905372803273) (lf 3293521)) (node (node (lf 90068884532266470469812234) (lf 136347495694400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898083468) (lf 1044909887320457224) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211053) (lf 10939777070))) (node (node (node (lf 4630814725) (lf 138546786975774) (lf 4630814725) (lf 4630814725)) (node (lf 11289668611578869858322) (lf 1004396184787566604) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901657) (lf 7674638258362913259556) (lf 8120901657) (lf 8120901657)) (lf 16980599027)) (node (node (lf 9597722761) (lf 138546921832488) (lf 9597722761) (lf 9597722761)) (node (lf 1126002723126591642) (lf 1004410480183771174) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315726437) (lf 7231979457584931782704) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 1400995) (lf 954863182198341686) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 1062972120760156228) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 3178861)) (node (node (lf 59926403964965) (lf 8855365006862502707272) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 6125057699778824273932) (lf 62127843434573) (lf 62127843434573)) (lf 7584161841) (lf 138546787123235))) (node (node (node (lf 13355786375) (lf 94564442800168) (lf 13355786375) (lf 13355786375)) (node (lf 16443138197) (lf 1099000914021089292) (lf 16443138197) (lf 16443138197)) (node (lf 1728715) (lf 8707908128071660404772) (lf 1728715) (lf 1728715)) (lf 139105000063196)) (node (node (lf 1712265) (lf 900814489917128748) (lf 1712265) (lf 1712265)) (node (lf 35738356211743) (lf 950373881993625642) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 1062957271447273532) (lf 15906676901) (lf 15906676901)) (lf 3244331)) (node (node (lf 88859811120682653817520134) (lf 102261024358458) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 8781289765007005958152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307900154029) (lf 3449251)) (node (node (lf 130304007577771) (lf 1117004866230616140) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948557) (lf 8707628891700623392780) (lf 16174948557) (lf 16174948557)) (lf 1085498367650955440) (lf 113262784675918))) (node (node (node (lf 2885804043) (lf 102261024309288) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 950352989795991572) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 8560145025396877279270) (lf 2072797) (lf 2072797)) (lf 8389599297)) (node (node (lf 14295408773) (lf 837769590141796398) (lf 14295408773) (lf 14295408773)) (node (lf 12819316918) (lf 1004417077924724784) (lf 12819316918) (lf 12819316918)) (lf 16577781927) (lf 3326269)) (node (node (lf 57728185999399) (lf 1135017065582231616) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 8707610875103090622472) (lf 59928820162573) (lf 59928820162573)) (lf 1957999) (lf 13087260702)) (node (node (lf 26941189349391) (lf 136347898544224) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117540287063797563540) (lf 8707800028486463782924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028069) (lf 138549404876924)))) (node (node (node (node (lf 1335435) (lf 100059182333982) (lf 1335435) (lf 1335435)) (node (lf 35737416605737) (lf 950373879711924232) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023623) (lf 7674593222366639472676) (lf 2023623) (lf 2023623)) (lf 136905641238713)) (node (node (lf 11610988677) (lf 113258154016808) (lf 11610988677) (lf 11610988677)) (node (lf 1531963) (lf 1044951123033391140) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 828759092486406192) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 1220749) (lf 138546787385390) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 122608700391484) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 3359067)) (node (node (lf 837764100167843978) (lf 1135039055815114816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465358) (lf 7231979435594699227144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913489) (lf 107214866743354))) (node (node (node (lf 11074117765) (lf 100062001020958) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 950360685840629772) (lf 12550856883) (lf 12550856883)) (node (lf 761931) (lf 7674674287159932289060) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 1171593) (lf 819749696624312364) (lf 1171593) (lf 1171593)) (node (lf 68723839311917) (lf 1071979318001647654) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 882806686598266936) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 10773348923201055662114) (lf 1135007169977516086) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503843527) (lf 1062977070374420584) (lf 15503843527) (lf 15503843527)) (lf 1941613) (lf 3309933)) (node (node (lf 33538393350181) (lf 109959619280968) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 738667308729532428) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107217) (lf 10939777088))) (node (node (node (lf 7305658333200028598407) (lf 102258474074152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443023509) (lf 1004396184921784334) (lf 16443023509) (lf 16443023509)) (node (lf 1663131) (lf 7010555472807673069606) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718)) (node (node (lf 1204243) (lf 9298077842039919706156) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 1062965521945559082) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 1062963868517138492) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 126456052375714) (lf 900822188511789114) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443769480) (lf 6493992579054663139336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091597) (lf 3383707)) (node (node (lf 97318390243469) (lf 9298239990318203011150) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 7674638245168773726220) (lf 696403) (lf 696403)) (lf 16846315699) (lf 131952334995552))) (node (node (node (lf 10403029131) (lf 113254932676648) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 1004407180440879124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1040479) (lf 7010555475006696325162) (lf 1040479) (lf 1040479)) (lf 8121098337)) (node (node (lf 3691192343) (lf 102258876825646) (lf 3691192343) (lf 3691192343)) (node (lf 12819316918) (lf 1099000916437008432) (lf 12819316918) (lf 12819316918)) (lf 66527500509225) (lf 3227973)) (node (node (lf 57727649128485) (lf 1117004865827602496) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 7231889363602151653384) (lf 130305886871749) (lf 130305886871749)) (lf 69826438094895) (lf 107213926957100)) (node (node (lf 61026184060967) (lf 1135039055949430896) (lf 61026184060967) (lf 61026184060967)) (node (lf 729159) (lf 765690006005432334) (lf 729159) (lf 729159)) (lf 16712114389) (lf 954857684640038936))))) (node (node (node (node (node (lf 90119) (lf 116553870213144) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 1004384089891045384) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777875) (lf 1044913185855340558) (lf 1777875) (lf 1777875)) (lf 8523800631)) (node (node (lf 13624500363) (lf 138546787123240) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 950352990869733412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 855777391849996330) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 31337759285257) (lf 131948912050222) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592313) (lf 1044957721042681906) (lf 4362592313) (lf 4362592313)) (lf 108807751488355205353373736) (lf 3375437)) (node (node (lf 57728186064937) (lf 1135020364117164096) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 8560081958509419560968) (lf 130306960629957) (lf 130306960629957)) (lf 131957436268774) (lf 107213927465004))) (node (node (node (lf 2483101701) (lf 8456044574) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795126824) (lf 1099000913752653832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5973385289) (lf 765702100633337892) (lf 5973385289) (lf 5973385289)) (lf 1121531563521802424)) (node (node (lf 13758472325) (lf 138546787385384) (lf 13758472325) (lf 13758472325)) (node (lf 105015911276715) (lf 950352991003951142) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 855780690384879664) (lf 1925315) (lf 1925315)) (lf 3277077)) (node (node (lf 10551960982613777367054) (lf 136347898544174) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 134155384815676) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 3440993)) (node (node (lf 1417261) (lf 7600977402648716738632) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 8707745983091911983112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584194665) (lf 113262784528448))) (node (node (node (lf 1105927) (lf 6442975262) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 1004407179904008204) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 1044925280483246116) (lf 1810643) (lf 1810643)) (lf 8389500989)) (node (node (lf 1155209) (lf 918828887084367916) (lf 1155209) (lf 1155209)) (node (lf 1423205656265465900) (lf 950360687853895722) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6778560549) (lf 882809985133166652) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 15369347237) (lf 1135007169977778230) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 630578718649188360) (lf 57729259970569) (lf 57729259970569)) (lf 110016824868412175078228012) (lf 3482023)) (node (node (lf 59926672416781) (lf 1080976068271931468) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473473078771784) (lf 747674507984289804) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 132507057856721) (lf 109964250038344))) (node (node (node (lf 79791760605869319544422404) (lf 8456093736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134152767963284) (lf 1004407180038225934) (lf 134152767963284) (lf 134152767963284)) (node (lf 6241820749) (lf 882796790993616934) (lf 6241820749) (lf 6241820749)) (lf 8523817073)) (node (node (lf 46730922074131) (lf 1116987273641721900) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216705583) (lf 1004400585250062384) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449927719) (lf 1099008059235991612) (lf 7449927719) (lf 7449927719)) (lf 3424567)) (node (node (lf 31338833174565) (lf 1080966173606936634) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 13086752792)) (node (node (lf 1062946280693907620) (lf 116556689047636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 882782497342455820) (lf 1744981) (lf 1744981)) (lf 13724918087124272316500) (lf 10939777120)))) (node (node (node (node (lf 1106053) (lf 8456241176) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 950352988990685192) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777815) (lf 792714902304587796) (lf 1777815) (lf 1777815)) (lf 16577880247)) (node (node (lf 1207006482449645572) (lf 109957605818408) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772715033) (lf 1004400584444756004) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 1062942977796046890) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 3959676955) (lf 927851479636181038) (lf 3959676955) (lf 3959676955)) (node (lf 4362575921) (lf 1004410481391730744) (lf 4362575921) (lf 4362575921)) (lf 136905372803301) (lf 3440975)) (node (node (lf 90067113590792198824411146) (lf 1135023662652096576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 855758700152324104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131407344877774) (lf 13087014958))) (node (node (node (lf 4630618117) (lf 100059182383134) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 1004392886252634124) (lf 16174686381) (lf 16174686381)) (node (lf 8120967257) (lf 8707628904894762926116) (lf 8120967257) (lf 8120967257)) (lf 8523849851)) (node (node (lf 13892706443) (lf 131949851967528) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078634) (lf 1004403883113906214) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1597603) (lf 1062946276330930224) (lf 1597603) (lf 1597603)) (lf 3424537)) (node (node (lf 417827) (lf 837769594705231926) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 1062972120357503038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726091) (lf 3228009)) (node (node (lf 59926672416811) (lf 9298077857433082495048) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 9002947931467330224136) (lf 1712209) (lf 1712209)) (lf 7584194609) (lf 131954482479168))) (node (node (node (lf 9597689991) (lf 94561087356968) (lf 9597689991) (lf 9597689991)) (node (lf 16443187379) (lf 1044957718492545036) (lf 16443187379) (lf 16443187379)) (node (lf 1827019) (lf 8560145024297365651492) (lf 1827019) (lf 1827019)) (lf 1139548161054703836)) (node (node (lf 1712269) (lf 1116987273641459756) (lf 1712269) (lf 1712269)) (node (lf 35738356244511) (lf 1004407181917274154) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241445) (lf 1098982770468175932) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 88858040197222780681601030) (lf 1135007170112225334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 639585917903945736) (lf 114912455598217) (lf 114912455598217)) (lf 132507057873069) (lf 3277173)) (node (node (lf 59927477723149) (lf 9298239989218691383372) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 7010528436916257636364) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587536) (lf 1080976073842098252))) (node (node (node (lf 1138699) (lf 102258876825640) (lf 1138699) (lf 1138699)) (node (lf 34638441930791) (lf 1062972117136277518) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 1071947978161750054) (lf 1810645) (lf 1810645)) (lf 8523751489)) (node (node (lf 1243039678052057092) (lf 1080958477025542188) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823216672799) (lf 1004407182319927344) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257831) (lf 8781587032269226901566) (lf 15638257831) (lf 15638257831)) (lf 3195197)) (node (node (lf 26940786663433) (lf 109957605818432) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (lf 9298240007368015970476) (lf 13086752798)) (node (node (lf 1062946280693858444) (lf 1135039055815114848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632852) (lf 1071933684510588940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320661) (lf 131954482593904)))) (node (node (node (node (lf 1138823) (lf 131949851967512) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 1004403881100640264) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 6494001601647080685604) (lf 1827015) (lf 1827015)) (lf 66528306077753)) (node (node (lf 11610988683) (lf 112158642372648) (lf 11610988683) (lf 11610988683)) (node (lf 11511056563710617518104) (lf 1004407181514620964) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990885) (lf 8707718980185845383210) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 12550627467) (lf 1135023662652096558) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1071979319209607224) (lf 1630403) (lf 1630403)) (lf 9150666052579048063176) (lf 3391829)) (node (node (lf 102815948431499) (lf 138546787385408) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 1062924286098374664) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946257) (lf 13087260718))) (node (node (node (lf 10000343173) (lf 8456093726) (lf 10000343173) (lf 10000343173)) (node (lf 11289920815357227327522) (lf 950356287794053132) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14564368585) (lf 8560081973902582349860) (lf 14564368585) (lf 14564368585)) (lf 16980599019)) (node (node (lf 1171597) (lf 94562295332908) (lf 1171597) (lf 1171597)) (node (lf 35738222026797) (lf 1004417077253636134) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 7674701315354766327856) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 1466531) (lf 100062001102902) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1099000917779185732) (lf 13893181639) (lf 13893181639)) (lf 16846250155) (lf 3195245)) (node (node (lf 33538124898317) (lf 1080973869248675912) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 6272631652368769122316) (lf 53331750412361) (lf 53331750412361)) (lf 62129454063665) (lf 138549404860480))) (node (node (node (lf 10134610055) (lf 1080958476085461032) (lf 10134610055) (lf 10134610055)) (node (lf 12416491669) (lf 1004392886386851854) (lf 12416491669) (lf 12416491669)) (node (lf 2056403) (lf 6494019617145101828134) (lf 2056403) (lf 2056403)) (lf 1139548161054703836)) (node (node (lf 14027202697) (lf 900814491930394668) (lf 14027202697) (lf 14027202697)) (node (lf 69823350956087) (lf 1004417077522071594) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 1071964470836232252) (lf 16443547845) (lf 16443547845)) (lf 3178801)) (node (node (lf 88859811120685952352403462) (lf 1116994970222854202) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091621) (lf 3187075)) (node (node (lf 95119232770189) (lf 1135019264740130892) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 6789194529629104635916) (lf 16174948553) (lf 16174948553)) (lf 1085497268139327664) (lf 113262784921678))) (node (node (node (lf 2885902347) (lf 102263037575208) (lf 2885902347) (lf 2885902347)) (node (lf 105015777091751) (lf 1004396185324437524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 9002866883166711824422) (lf 1826911) (lf 1826911)) (lf 8389533793)) (node (node (lf 1745045) (lf 100059853537326) (lf 1745045) (lf 1745045)) (node (lf 12819316918) (lf 1044957720908464176) (lf 12819316918) (lf 12819316918)) (lf 15503777959) (lf 3350935)) (node (node (lf 57727112241161) (lf 109959619084352) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 6494019600652427411464) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574799) (lf 10939531304)) (node (node (lf 61026184060971) (lf 138546921832544) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002018649834406036) (lf 8707908114877520871436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028053) (lf 138551552360572)))) (node (node (node (node (lf 1597579) (lf 102258474024990) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 1004417075240370184) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023575) (lf 8560036937906308562980) (lf 2023575) (lf 2023575)) (lf 136905641107641)) (node (node (lf 1417357) (lf 1080980466318344232) (lf 1417357) (lf 1417357)) (node (lf 34638710399027) (lf 1044957720103157796) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990887) (lf 7010591507102250238000) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 1810573) (lf 8456503342) (lf 1810573) (lf 1810573)) (node (lf 97926681079912863791333380) (lf 127558314950716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117024664621465800) (lf 3391835)) (node (node (lf 1053944578930204834) (lf 131949851967552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929432590) (lf 7674701293364533772296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913457) (lf 1116999922454822970))) (node (node (node (lf 13221601413) (lf 100064014286878) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 1004403881369075724) (lf 12282388627) (lf 12282388627)) (node (lf 614427) (lf 8707691955289546227748) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 11879440521) (lf 819749698637578284) (lf 11879440521) (lf 11879440521)) (node (lf 1423172670715281452) (lf 1099000915765919782) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7315693637) (lf 936849882932019256) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 100064014368822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 1099005867393450088) (lf 13893165191) (lf 13893165191)) (lf 68727060930637) (lf 3342701)) (node (node (lf 26941055082509) (lf 1117002667207360584) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 7010501415318493364236) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107185) (lf 13087260736))) (node (node (node (lf 1122313) (lf 4295344168) (lf 1122313) (lf 1122313)) (node (lf 101167016476820) (lf 1004399483456716814) (lf 101167016476820) (lf 101167016476820)) (node (lf 2056347) (lf 7674638259462424887334) (lf 2056347) (lf 2056347)) (lf 8523849849)) (node (node (lf 3422724115) (lf 918828890439909420) (lf 3422724115) (lf 3422724115)) (node (lf 34638576148527) (lf 1071972721200316458) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449944167) (lf 1071971067906097212) (lf 7449944167) (lf 7449944167)) (lf 3195187)) (node (node (lf 126455045701766) (lf 1080966172667281466) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443753096) (lf 738665109706276872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091565) (lf 3408255)) (node (node (lf 130304007577765) (lf 1135020364251758670) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 8707655913298387664908) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138) (lf 131954482479200))) (node (node (node (lf 11476770955) (lf 116553870213160) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1004410478975811604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778271) (lf 7674638261661448142890) (lf 778271) (lf 778271)) (lf 8121098305)) (node (node (lf 3691241495) (lf 102261024309294) (lf 3691241495) (lf 3691241495)) (node (lf 35738356260921) (lf 1004403883919212594) (lf 35738356260921) (lf 35738356260921)) (lf 108807751488355205487820840) (lf 3260741)) (node (node (lf 31338833158153) (lf 1135019264605519936) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 7674611221371986198536) (lf 130306155323589) (lf 130306155323589)) (lf 110620845065368920025317422) (lf 918828892922937388)) (node (node (lf 34637904994319) (lf 1135043453995942008) (lf 34637904994319) (lf 34637904994319)) (node (lf 680007) (lf 792711603769704462) (lf 680007) (lf 680007)) (lf 139104664461525) (lf 94564442800152))))))
set_option maxRecDepth 524288 in
private def p20968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e22137c6a305520aac5bf826f175e1aa4351826f175e1364374c131096d1aa6098819d1a1e094c34bc11505610aae35188d9171a0aa45cf82ff16e209bc5d784d9025604c410282a10556177603981b7057e063c1afcd250dd90aa65b8812b051a2d5c35188d9171a0aa45d58b9306be2dfc0dc85dd004600f40228b4b174a01cc25f83771a3a02445c4869701be09b415186870dba08d22eec26f175e1364351846b826205221afc26f175e0aa45c984d916e21a8c0988149175604c4008803d008a06845a58ba5071e14d41bb81cf0efe2eb2154cb9304de2ebc26c86a30262287450f835f055211ac5bf81b705572d2c01e8148855309bc5d784d916e21a8c46c8b8d0262287450f85c917522dec0ba86190bba2dfc298819f03420aa4155808708c2193423985708bbb09bc5d78b7102560a345ab86a311b22e341298b8901be09b4151823505321b743ab86e886bf09bc5d784d916e21a8c46c8b8d06be17242df8ba9175a05d42ee8b7f0412213a2eec6a30a7f04c42988cf8896f00440a4435f8d4623641378baf16f613640988a1d143e0d7c5bf846b8a6215ac0cf81a10c9a192c1548b5486bf2dc435180c316a6081c45b426f96e20a345ab86a311b204c42f0835f172609bc5d484cf117205245d28023007a0fa45a588db0b92348a137cb930c8a1a8c46c8b8d0c2e12dc1468b5702ea13941378503068215bc2f5874f0d1e1bfc3a6868d0de213fc4298b890bc211ac29f45a7862a011426d832c8a7f1a8c29f85a7175514fe2c884d50ada14ac2cd8bac88d70a345ab836f08d62e941898033064511ae2c886a311b204c418a804509b60cbc23585a7175614fc25285dd0ca615aa2b7c3e707d22e942a0c315008a136c197426f8d4623645c68617096e09bc5cf885317120a345ab81310e5a1a2437787370e9617ac2f283e707d212442ec8ba5062a011426d833106de2e4c29f8bab0a8e15040e781b90b262d2c5bf8bad00fe0a9c2c6453f972609a41c48b4b16f60b0c163829d036e09245bf801b0a62068a1afcb71051a2d5c35188d9171a22e45d28313098600cc1f48ba31752185c27281751a4e17ac31f835f0d8e1a1c37d872b064613fc1b785910a7e15bc5d5435f971a05d4095835f009a030c5a946918d221aa2693c17509ca1d2c344872d09fe16441184ba3851a2d5c35188b9174a0fa401988d90262133c0a4803d16962e8c69148db96962e9450e8bab071e0ddc0e788db08de0fea692c7570da1348e5c984c306262e345bd86450c2a17ac3a6874f0d1a1a3c37886ff058e0c8c0e781b706de2eac5bf85310ad92e8e5c98b4b174a17842e48bab071e19241bb81cf11ba236c237865890a704ac1468b570d4623645c680df0bb609b411c86dd0d0e1d2445c8ba509860fa430a85e6851b1a8c0988041051a2eac26a81488dbf1d6436f428d851a04745a5428d851a2dfc02086a31726073c45c808b0a7a1a8c0988ba5071e0ddc0a486a311b22e340988493092a133c5d4885302ea2dc41cac15f002e0682146c07303760a345c9438f872a11241c7433b86ba0cec39ec11302411a8e5d18ba509b6077c5d58b9303ba2d2c0e88b7f028a01cc29381a7051a2d5c3518b8904a62ebc25e8baf0c922d5c01580730a4e069c50e8d230a8e024439e869f8e421a7a691c31506de0cb41988d21886e347e23783f68d4700ac18a8073025a0a8c06f81950da21a1c34b86a3012203bc1b783e706610a36293812d04ae094412e8b8d17122ebc15184bd0c92176c0ca86d10daa1a1c34686ed0e921b8416085e5051a08da5d1c1dd169607445bf807303be2eac293812d1726069c25f8377005e34745c482a3032a2e8c3684d1d805e0c4c128825316ae2ebc1f480910646346e34d8d138ea61bf25d1c6871a25236609888b9174a2364008802300822d5c125825917122ebc5c9812f01be176c1f480ef0d461a1c36e823b053a0a8c0ce8b7e91b322e45d281310292095c1258259092a12cc26a8b5717122ebc5c98bab01be0fa409785db0c9217a43a486870dba08ec14e82a3033e2dfa45cc131008a136c0a4477f917208245bf85350a7222e446c877f1746030c5c24d198e721afe3a986be8eff14d429c88b911b212743bf8d1780b2057a46ccbad143e0ea446c857d11bd345629c80870345344e34b809097472dc43bf8217117214840fd81fd16a62eb404185738a6a06822b7c56f092a15ca5c0c75d0d612dee5c9830d171922ae02584e502a5227e45688ab0bc6227a5aac08708c12d4625885830ad92d365a88b4d16aa082c5c04b4d842a08345a64b5196f62d441078ba29a0713cc295858e8a432dc45c281f116fd147e29084930a3d2d9e0b8816516cd2bce2408d0295e32bcc5788420948b291452384209a230a9c12484a50349343e29b81a09a1b0bec54b4d0b856a342631e863b09610d7e272815486b30d7c20583589a0f0c541f884d70661044e08881130041341639285078eb61c5a282c507090a141251eca3d061a2902681c337075534061b1838a8b1b14d40d2458b8b1a12742c54cff821a1ac43ae86aa99fb184425842af833a068408a85370a721182156c2af08be0ab267dc5270a8533e60a48011034133de2a88563096133d62a98565096133ce2ce859719c102065d68bab0b322e1203ec07d01021182678c129027d) (ReplayFast.packedGroup 6 0x1b843a986d482a3024412b8b8c81db1944225865881232e4c0758baf04d62e1418580ed16960aa404884870916130c5d288b903b22dfc290807303261b4434386ed17262ebc32282c681232e4c0758baf0c8a0aa426a80ed169609ac5c28b93061603ac5d7822904c605440ec825116fe14845ab812d00e600ac16386ed0de21bcc343868d0d1e1b443a6869d03260244248836f0bd20f9c1f48ba506470c54198426384d62e145c9830b01d62ebc0228041174a2d5c1f482c70de21a343a686150bd508a614480eb171208a40a8804104c508a609782a904d62e145c9830b03b22dfc290822885530c8c022831504d62e145c9830b01d62ebc5d586490bba051c25e854706de0cc42d383e7086e15241288b890bb60aa42f44549943a347a2a3c26b170a2e4c18580eb175e2eac32485dd028e12f416386f10de61a34347874d0e76151c2a484910d1102060758baf17262eac32484bd04d62e142a385490a4616442d58081175213a42c3432384d62e145c9830b01d62ebc5d586490bba051c25e80ed16962e94189802f06ee0c8c5ab82511712176c349831f06821a64347873b0a9216442d58081175213a428d4699974a03b45a58bab01d62ebc25e826b170a2e4c185864906462d5c1288b890bb61d3c30a85e48d2703ac5d78b931756192425e826b170a1bf437f868d0d1e1ce43a785490d1317942c885ab0102184c5d484e90a31179e3a1874e86470ddc01783130c9212f41f482c70646344c37845dd81da2e4c0758baf117205445d2804116ae0fa446d40ed84d62e145c9830b01d62ebc01e815103ae078c5bf8521175604b432480ed16ae09445c4822985460a341af82c081db00f40a880eb175e051c07683e707d22e9418a80a3066103b61358b8517260c2c01e815103c603ac5d78bab0c92051c25e81d716fe149c09685210452061c0b68ba916e217742a187350e721a1c34686d10d4a1d340c985eb0006002c14a80ec8bbb13bc0758baf17262eac32484bd0a4e04b409885910a32184c2f587490d0e1b440c980751a2e2d4a114c0eb175e2e4c5d58649097a149c1358b85045216442d58081175213a428c86130bd60aa63a6868d0de20b1a114c543044a1bec39b415184d62e140988149099e13545d48bab0b56061c2eb885681d72e4c154826b0bba07640eb85e716961a4c0a8826b170a097412c825316ae2e345c4802b061604bc06f82bf0dda1bbc37886870d121a3436e86d90d4a0aac112828f01d5054614e869304d60aa42ee81d90bce075c5c281310452020c2c681a5175a127468b8b710256139c12c8253171a2e24185816d0d960542114cb4b04d62e145a9807104ba09645ab8b8d00560c2c04682290d321bee3ac86d88d270aa41358b8502621a4c14e873f16e21bec0af801700b216345a9820317591cfe1358b85026207f40fd8bad16a6020c2c646fb84d62e14098849d09e606945d6808304062d4a365c26904da2dc4351c15b02ba005c24e81a48d270aa42ee81d7169609ac0ec85e7170a04c412e825904a62d5c5c68b8900560c2c09780df057e1bb437786f10d0e1a2434686dd0e5a1a94155823b01d609a41368489091e0a3c1488b7109fe05742778ba88bbb0aa426c826b170a04c40a4825d04b2094c0088b57171a2e24185812f0bba0afc37686870df61b745b8826d05551776098829d03390aa626c826b170a04c45bf812d0a420aa40a4825904a600f45c68b8917262d2c18582a30bb90aa62908b7f025a09ac5c28b9305520a3436882590d0e2e34376830b057d0aa65bf82a3055114865bf826b170a14840fa869300b22d4a349cb7f04d62e14098852103ee057c2798bac8d0b1a4c39f415182a20892308c7570d8d179e5d585af1709054636d81510adf1a34365428d834e09ac1468b84896f1b1c3ab86d6858712c4010815909620084308810305090a3614681911696149c0f18baa851b01cc0d6818e84df1d64369426b8d4604c4137839516fe09ac5cf82c30292003c0ad827b17120a341518b92851b1a8c137839516fe09ac5cf813105860524007815f09e62eb4294815b04f62e2401e8b4b00e609a4427828d16ae0aac3708b930d1a06dc36a819484d709bc42784b704d50b0e1468b5709b22ebc351826f1172133c1ac856f11b22e345d486170966124c1ca8b7f109e2e940198313026205740af804700b22d4c03a877f05862e7c13d8b8901be176c00685e70e961a123bfc269051a2d5c26c8baf0d4609bc45c84cf06b215bc46c8b8d1752185c259884f04d62e7c13d877e872b04c437d8149092612541ca484f8d4604c4096812f16fe2e2437d8149092612540ae823d033d1bee007801102be12740d044b78d4604c414e82c316fe067c0ce8495096d0b0e1508b9284d70a3435188b9174a09ac5d788d9171a04c437d803d0292133c26a8ba91756185c1618b928eff2e242ed82ab0bce1b743a5c7570e910b0e5ab83e909862e3417f86490bd61d3434686f105851bee1468b570d4609bc45c8ba504d62ebc1f484c311b22e345c982ff11b6135432282c30de21a343a685eb0c26185c5d484ef0b921462135c28d16ae1a8c46c8b8d026213640a48011007a094c5a58b891726037c14f826b05fe08d436e86870dda0afc0e781b717562dfc354c531034109be1378b928557037c11a42a984a6)) (q (ReplayFast.packedGroup 6 0x492095c12b029d08e60978238846f04bc11b4235825e08ea0c9c12f0469054e095815282af04ac0ab412d825a064a0c7c12d031d06560968194832304b40c8431386260c7a190c313064104f6094813c873711ec1cd43eb87ba0faa093c47f024d197623e865c874311ec1d0439f88f60e7a1ccc47b07310e7623d839c828304a40a0413b825204ea006c75300191af63ac86bc880b1d5420247198eb61c62384c75b0e11110e3ae84428def1bdc3a2471d8dee1cca38ac7210e291a5639086948dd71d0c37546a78e861a9a38dc7570e81110e38e84428e331c7c22144058e361012345c71908090036345800c917713940aac12b02a903fe07f812388fe048a241c43108f311e424143f388da0fca2b9c3df0ae51a76096869c8d1b04d434647fb8266345a27bc13509ed163609a858c86530c54194432f862a0cba2efc3e30bbd038e1f280e282c704cc0b1419d826a06720afc13302bd0576099815c82b704cc0ad43fb87be0fea1fac3df07e90fe61ef83f886db0c641b6432b862a0caa196c31506590e9e24083a6834b04d40d2419f826a067a0d1c1350345068609a81a0875312041d443a589020e921d5c48107550eb624083ac8efb02045b24249826e0922369c1350da51a4e09986928ef704d468a439583a20e5230fc03b071917fe30f85ff1196348c466877b0efa234c33188d10df711d42fc88ed06610fde21c83f68a2711d421d85f90c4e0cc4329860b0a2618da1fbc46f07be03dc1fb461f8bfe232c30f8d1f11a10fde2fe83f68d5f03f42188479021a236437d461f9a4e1fec4288d29118a018421c861f1192118c144843108f20a6c45d80ed01fa043446986af0cda1d5446687270aba1bec1de88c69a5310ec693c77b0efa233c4668d238cda234a5d1c43b0a2a188a467c4750bf22e9432986590c6d17fe4658ba3119d0fce1ef85ff07e52dc623783df01ee2dc232cc5570c02196204ac0950041348624083370841347e33188d299f311fc07c81228c6f18dc31a84b08e0b1d543824bab99f20cc2478c5570a9612c2473cbab11e2239a5d5c68117551b863a986e09a3b18342fc829b0c4d0fb61ee83ec9a2313540764d0f82620982683c62b09da108267cc5bb01d91c2e3ae870a975f18e45d6c5f90ca51aa609a86a884e70bb41394bab8cd623aa478c67111e1107e207841f0c4d2e9630585090c452e8e33488d287e70c941f94b8981da2e243134b8d98da0dd45e34b898aae152c42c4b8588e21952139c14d04e52dfe1e78af284ff029c090427d84fa107c13f4b7b81f20fba5b8c60307ed2d5e1ef8d2096a70f7418e83ea8dcb1d74372476387be347a3a3c7630e231d1c3884b4b88e602842ae83d507211a1e3018686943b13bc28d48ed8a121be431a865291b70f441d546f98a1e12c4327c54b0c6e193a35cc6f90d711b9e3aa86e691b31c9c45bc7550d5d216630588558c1212c2428c85510a11d2623a874890ab216433888548e9318e4329473f88f2043c24187230eba03e4172873e8d631d2435848578992146a429c20f1961213e1ef83f68eff028423983cd06c60e323a8c3df07e51c0e07c8702897b13a426484bc8e9f17c42fd84b08e9b11d432a474b847a0ac23a4c75d0e451cfe358812287df10ac1ee83ee8e7710ec28a862a8e6f11c42ae86548e5f14542ea4717866e0d72381c47f059e043c091470186961c5c3ad870287df0fbc08486ad8e2e1d6c35645f58bda17d425846ff8bfa1bf621c86268df710c4241413f806a04fa2b9c43708de0fd227bc07f0ae513d627b84f50841058609984f702c11bd6254849d00a6057a379c2290d751bbe26485188dbb13242b646d38a6201fc0ed81a28da313cc2c346cb810a1182363c531033d1a962e484c909de146234ec529041e01d40c9469389de345a242c04d040e04a434e8153090a123409e86510d251a7609486c70d921d5c3ac86bb0da604f424386928d331d0c379469380ea081c0c946918c8e0b02347c13704f60924688849f002e058a346c08303411a2623a86528d0f11b432946519a4a1aea316c7210e01189630886ba828704a40a145eb82d62dc22f4c4eb096116ae2c985aa8a8f07d403a85468bbb04a4262813c8b5714942a1454980e202322a3c1290352063a290c437084112f62dd851a82c3016c0b0448b8086341a198c625081a18b2163c6db0ea61cba135c4e90a5616ec2c3426388e2194a112c6d10d0e1bb415f4151894a161a0a4c201044903ae18a8389066102461c3837d08c102061358b85026202040d38091029200f45a581c317250246040826b170a13545d581c5172502065c980eb175e02440408023008a2e940208b570c8a0542114c7570db905461f484c3171a08a414680df02a108a62ed815184962e22040c091171a2e4c0758baf04d62e14098815116ae08a45d584bd0c9203b42d7830f04962e2409785db01be098c34386dd04760a8c5bf848b0292075c5a5802b058e0a3437a86850101122e26781470bae23b2154c45b07210a362f480ef0d221d42040c22902a22d5c0758baf07ce0fa45d283150101098e0758baf172608a45d58649097a05445ab87350e9217a41f383e9174a0c5426d808186620dbc040422982a22d5c0488b8d172603ac5d7813109aa05240ec824b16fe14845c4812d0546176c06f823b051a) (q (ReplayFast.packedGroup 6 0x35d454181e11492280c5158d8114a9207e437881f05ba21da541ca2315062d0c59a8d8187e2356a6bdc04d02a535d659e81e1149d35ce4cf899d0cc6264a6b8c4e702a535be24085bb0b1535ae6b982f8911b209404f8a2e9117223c44683b3111528d624088978a6a35ba439c4810a6a13a42c74825946a075c6b58825053a21cc240889d104e219c0568a290106358c2c68a3103fa294a439ca3503ae0764412829d082e106420d84091ae20ba417c8a4490e3020c2c64825946a075c2408417081220944548899104621d40cc88630afa02b45298a290b1e13a405e80c5149e280c1ae8a4d0692223a412ca3503ae07644388d710902113c2228825113a219c0568a29018a29341c883b3112d20962288453104a0ac45288a43088a21ac6ba88730cae28ee12e812090e7120420c841b0ce221f442f8887015a19245148a551ac60964141486b84d20bea412ca51148611442228253054e08f452a8657148e192445a882505de21aa438c871090221cc40f80c5145202b442e4871890221cc2278445149a0e444384a3588a6114404f8a35148635fc12882b5147635ec15188770ce221ba6bfc09f1afb114c22281209af7290c51a845308a20ad451d82a310e921c61d988708ff3284c57c8aed08a211141288253049629e432b8afd15d2192408387f89ae7114c2288d729af310642048d778c56189c284874e9aeb114422286630caa21aa5b3c42516cd35ce11e82b49ae3208c4138451088a198c32a88249adf13cc2c74d6d84a60a026b5c1d103ae28e26b4c4f30ff5359e016813a9ac712046b14d65890207cc0ff8ae114e2358e0418d6180b202ca68dcd1b16262ba40be8a909a37346c57b81811519346e0bc8187153d08365778ac3041a2bea047c43b00d900be01783131a36023a678c02719e1346602d8059074d271629881d50d1926d668c8544935b137c4d6426f80e609ba4d6c4bb1a7226b21d1c52b09e616f41d149ad805a33c24d3c34f0b4d09be29481f7044e09bc09644b7809a13941e1c1fb044e12dc0a943c1936a26b41db89c487730f041e143b5876a0ee44d543c387760f0c4d349b587660ef44da405180a2354a6afc43908da17dc3a84d5d8b060cf41d24d5b86a2133401d832e9ab311cc05481209aaf2f6461881cd195d35560cf81a500fe07ba5b5c03b099a0d441964b598a6213540ec856c8eab134c3aa443d887a05f40b8818916b110f621e818302d62daa21ec43d16b932066408c8d188e06a46564c81990206ac0de8c2c990330dc0d88c809aa700dc0364bc1978231140d98be8978306dc0d88bc09aa3322c5e881c9185535166a88d45179a06d45de4d45837635126a8cbed189206cc6474d4f9a9e06dc0e48c2e9a9f2f540d88bc49a9b06ec66e4d4b82d605c46184d499a92352c64b81b717e5352e0dc81cf179d35266658c8703762f926a3cc7d186606c465345b389aa11aa2c4c5b30a010e8e1d185889a4f10946934d45839a309a60bc535033d10f60bb8c16873b0e7421e84789a8711bc3a84d41822a0482384c7090e4934fe225844d056534f61b580209a77068429a85310ba534e6280871d0d890e2e22d838a81630cfc05883a68d631ac424140958136025269bc50100ca34d634a87308e1710d402f870a9a6712942b64105820a34d46998c7b03922f2269ac1a9037e06f45e64d33836206cc5ec4105820a30c45dc81b7184504160828bb70386309a698c1a9038206f46474d2f836206d46574105835a06ac5de40e181c2041247acd2f11ea0bc4173883891eb20bc17488f49a5f0b7c17182ef10610b7e17582df05da210a5bdc46316f534b605481ee9a57010c19144eb89da13ac21047098e120dea68ac4cb1a29042607e810887db0c741f645738c72195415a832783b61aa2137c26f0db103d619380f50ae534a630080ec9a3f194c076845b0c6a157468f4ba38a120cc242acba3174a2152693c6b116cd348e238855d0715347e38f83a49a2f10ec28a83549a2b13240764d019a0203b2372c07f03411aae37286aa9a0317241984b7188ea2eba5b3c46308f12d9618e8cd08e7b14ac2584099802211cc04c873c91c3022c090475b821e1d6a3fecb650ffa10c44704b65885610943ff4b5189a60cb2476c4d70651236e3ac812091b30f54050839091a700fc19548d188ba0e42466c4d7065d0e6619a8398919702c401048c9865e134c1c848c787963402123c2470bbd231626d83228e531c4439448ab87da141c392847881ff0b8408780fe8ebb18e432a4701863a119c38083ec8eb70ba467c4759807e0cb2297c1150c7214ba3abc5f9066114be32a865308c21344297856c8eab135c076468b8c1e09042ef436986d216041d2410187ba0d741ac833306361a2c28383ea81c70404071475381320d9a3a2c43716e11d0e5d287418c6e194a1b3c36707191c2e07e8291021908fe268856a8207040c38540e3847e038a39fc4cd06590e661b083988e671074315400d801a1a6a357c28f0d5d015602a84208e4313442698623083a0d52385c10100410de61bc83990e161c1a37cc5090df11c7e2958b50855f04d415742738c0e09ca363c4310e7d1a8e24088da827f131c09f468f854e1a3a2d5c1330d8d11fe09a86a2863f12d42d542ab826a1b1a11dc16f16cd04be09782aa829f05dc455412588fe) (ReplayFast.packedGroup 6 0x9c09d86bb0d8a1af43088d250e3a1b64002809f03de294c2988d6f149e12ec2c5858f0b2216f426e8023149901ee33580778d0219d44fb4047861e2c6a011c3490a01001610b8129034e079c0f28023008e01dc03d80b70a5635bc24082270b22161426e8005029e16dc0678ab680f72c9455e804b0256054c134848d03220a7415082f7166101de240848700ee2c945388547053a0a8c1508b09166209ec17b4077890214ac27980ef0b09011e2408ae11ade2b6c0a78d031551008e05b80468013000c05c8217111a2094240800903ce0794011804700f602d40598a1100b207c450640478902011c681807714ba07c452c407783ea07ec554404795c207d45384023834e01dc6b7802315b6288402380b514d9011e6b78481090a340c55c4023897604f435e86d90902089c2c8858a8013000c05c888d034e00240ed8a53140635bc52784bb027a1aec3088023008e28d45184047890213940a98047009a28a404180b2804712046818a3103f628a404182a48013000c05c8217111a20940d381ef00fe08d435d86c50d7a184411486850db2008c1758009144a2d041828a7103f607fc55e8b31064208b42d880cb16750c8618582fb04ee2c5a004c07f146a002450681fb016e2812004c58d053a14d4240858f09ba162c2c88a35060a002452c8abb03fe130455982a7155a21ac11b84910a85002614e81fb03f2299c1538a6110d605540048192860b120415242eb89022c9450c8a35156207ec53282a5809e02ca011c1a7044e008c03bc0c71449008e2c884810b15001655c8d7b14d9000e05c888d034e0bac42e800303b600140118077044e16645114235825204fc09d813d0bba00c425d84c10a4501de0658076825b0c041828b0a804707f4101802314de29942608525027a01e636286851039008e6b180b5141900160ed885d034e00140fe8203040201e409680bb004608b2096c02702761b143428a6f10b6299203cc0b714ca2964533830b05f609dc531400583b621740d3800500ef089c011c5a50b322ce2002c1a7004e04ec361869503b6217400283410176089c0328599009229ba002c1a7015208d2001c88d01720bac42e8217104a069c0f38489000a1aec36186111a4a18b434a80030046131c01a807700f20a941a2812d070a08d2096c48115ae14a434e812d14d601bc0038d711ac22ada152c48906260dbc11a822700ca16940038ad70a5204b211ac48107b203be2c8822680f3017c20b8409019e0d5a03bc1a7004600d4263853d10ba01e41a08a0700ed01e60d380ef014601e2077c1a70912089a03cc4810b2216941ec8ad7143e1a7405a8a6a80ef008c1a0832106260f74233848908ee03bc294869d032204b403c8077044e16941bd870708860a9453280b5143103be5088adb06a60d42011c0ef0a522b4a001c005007e0e24269832d068208d45038002800b04ec002813c80071224269803f07120cb41f3852901d61aec3608d250d4e04b4001802301ee21ba11ac4890682281c1f38529004e08d4328813a940f12ec2cf84df1a7204f211ac3410912009c09d86c30d8a1a5438e8235097622ee2cf881b89be1402244c48103ee07f41018aa914ba121e02c807b016508d611a83e795b60d341a8cad70b4a089a11ac341025a001c03240ef89022b4c0fb869d025a29a403780071ae2358455a4023807e0e24075832d07ce03bc0fb802281df28441a88ada804704b400580ee800b131425d84c70912121c2598023000600140138031103607dc09686d50dc222ec58e8a7f166e095458282a3046922ee1c4832d10de122c59f8b6b144d21be50383511501217609481a70db61b5c35f8d25027e04ec09e8003004e00c4259848709761314260852303b6206c0fb812c90372b4c53b8ae507120fc4695452395062cf2175c0b9111a069c521852310360bac09d481b898a295425d8a4f098e29240138031140636045154523948604f4175c6bd0db2168c187822c817322340d384170832106c20482eb0a4621bc35d86c50c221a1405c81d503a6290c5288a45098221745188a351036294a42ec1d310ba28a4026886d14a621cc527886b117521b602682131ae121760e98481010602cc117804705f6162c1348a5309ce055205cc88d0a4621bc36286850d76349417581a70d22291c5678b1b03c22cbc260885d16621a7405c8a6690bb12042c585910c8e33ea42dc4c11037149440e46919ad60bea291c88d104a069c2408a390a46079c5618af10d761b143088d250e3a1a4457d869d14be01ec0598059008e2aac1048d708d2312046b7852b0b16340c2c78af70b2216f455584dd0976140457a84850692297c05a8a128a470bac51c888d104a069c0ed8af9098204f435d822915de2bb429182fb05f209a440d452395f2130409e86c10d3201fc576869115f2130409e86c50d0a2bb46aa858d0a462bec40ec5950a87191c2a1481b853a0a9c573812f046e29e42ed8afd04b60c345744691853a1a42175c45308a20b2440f82b1047a206c175881d05e221b240ec81d05d70bb417588269037216c40d82ef10cd207e40f8d7505ce21726bac82705d20b944334b3585c22402578c129082e106420d8409027e04ec2ee8af100622bf41c4848b14f1217642e886705d2206a437c129034e04fc09d813d004e00c425d84c50982)))) (q (q (ReplayFast.packedGroup 6 0x1a74425800505a60b8c41f469d89020b640568988844b00ac11282e305ae20dc47d82d512190b5e34e883305ae20ba34ec2dd05de23da112c235031f063c48082dd1061063e16782d1106d01d601581a708a6114436482b30ff21a745778aed15861b541508075025e063c09682248d3b00ac36487f908a61144159869d0daa04bc09682348dab23d441b8b3511f51a76015800316361a74559816d02ca2c3454b825910b91a7601586c9159e2c6c00181a710722cc434e86d50dc2216c42ec6451665216e42d8825152e096c127817d02f629f458186ed01be0a8c134819290b7106420d825904a60a0438348399636000c24084190836122468184f3165e05743248b3304b235b23fcc7f903fe07d456747f995de082c561474b830e062450b470795de2c340b68185030e1b7e3768ab28d9300ac05580030b0a122424681570ca319ec332891e86f70dec48f8673124d0dee331865f123504be14d82e3025e2bbc576830304690b8e22984510e9504be097890d0cbe2422097c309008d00ae00182fb05f21a44134829d047a00ac13b858506f621cc32886e3025e2aac55e830f0406055a097c12f03f60c3c0abc9050cc62432097c04d15ce2bec171821309ce096c0ab8a790d921b7c09746e3952a2bb40b28ab08ca31a440158453088a07540e985430923096c090437b88860754248870702d6194458f402b86f600aa33bc677031605fc54f467794420604505437b86f61a42312c67713310dee0018585104a034c0ea862502fe1c1a015c2fb05f208f414e82690d22069c57f87f904be29ec0eb812f147e1b8c038802b06f51fe658580030ff220940ec825d10711fe60ea87f890732c643248b14904f13bc00c48259a3620e44138ae902ce05fc41248399a362a34548816d030a2a142ee8a0a904f05940bc817b155e177450b48259a362aac2ee8a128c4b189450c481d80a6057a3fcc54716151c1e54a864715411bb60ae815b09de014c51046a780a6056a347c16d1561161600181d903a21614248854304b217942918547030a061c312805302be13bc328c647167918963238a228bcb2bb45858185030e286458f85dd80a616c6277815e8a87150c5938643164516162c28aed164605b43218b0b04b22c9a2c2c52302da150c12c85478c8e2c522a1c6470c8a2d0a291c64715f10b8e1718aec89232ac43238aba891312240f38873146a110a244c4811ade340c221c44309122a140be8ab8891305c40b28a9e88872a3457b816b15550b8e3228afc859b2a140fe8aa284871204413889d015a219a106c205041a340c555406f8c4a21b2001c06f0006022c12182cd03ca0a9c1718443091204b60968aed05fe2ba2153c2a705f10b36248869108a6114415982cc89230b8c228844503aa08bc32a82110ce21a0c457448d891a03be0778201025503be0778aee891b29c459881ff15f512262298445049a0482037c2e308a6114403782fb05620b341658442890f13142ed85e485970b2c16e82d705a220e2165c2cb125e0b3c41f42cb85960b544214485906e0b5447d4443808e2bba166c481045e0364061881f0b162cc45958a67072e226c4308579113901be001808b0902114c2288445090a121c14d812101ee096c037822f01b2162c16686530562207c5998b311656168444f406f890a000c0458243034e114c22881ef03ca14c416682b1103e069454b806f005a110c6b34487890a106420d82cd050112160d3800304862a3c6b386c30d3e00b4580808d00e22984061830f15cd0b3617c829d04d2090c001808b034e114c22282cd0242096c2428487154a176c11b82290dda19141624487805a359c35d86c304521a7c0c9800b0119121654a8b271ace176c23bc6bb045208da166c6910486000c0d3841908360a0c6b18a35059a2a54532802d1ace01c4221c37b0d850b3616683e7861a0c3c57442cd88a211140ea822f0caa0c3458a8b170c8e165445642438006022c22984450486095c0904243859a000c045845308a2090c15a838584a235f2121c2cd0006022c229844504860d441a9c25102410d4622984510832106c158828305f5090e228838503b20b340cc81d106a2051c09884190486177c00c84a106a500660af80190961090e121823d0d1e056c02987f9025a011a1c2c00304ba114c22288e086f71a7c0464351859a120422984510832106c410888910fa0d4412c8253056a0ac442f82fb015a15f41418d63146a29c21a8c88111120b342298451088a0d4412582b503b2195c331888686a32204204888908320d421a9c2cd028e051409880030116114c22884190836111409080f104ae097412885df056a0ac40cc819705f612c4010815905050b3616682e286a319a4190c62711090b8e440888908a211140c88669175a2212166c00301160b8c16642eb96160c4457642e388a6106420d84450242095c12882f905010b36152881f0006022c229844505ee2c6c090825704a22c34581830b05462bbc0e88ace854b21d4338887684f70bbc1718840846b23f441982e91219084645386651151064644388890cc622020a9c04b1ae1053e1708958825708541088a5f1ac62aaa077c20303fa299c6b18ab281730b94173884a8047014c279815e80130c24111400585b60b6416688428007223441281a7090202e410b80030012) (ReplayFast.packedGroup 6 0x114422287070daa04bc15882b304a6076432b40dd81ba114c22884450812092c12c8257109e0bec15886d515662ccc53e816f02e2286c5968d5b16520fa4329891681bb05740ad84ef00a604ac12582fb08a6114415886d5106d01ce2288419088a102431386530449006600180370032085c0a183e70bc900660a1807304d2011c0a38145026200dc10b802b0006069c2f2819505f21a44153829d032e066451a82c10de21b8406e81590032176415082370be6063c58440dd82be1284277802101ba064c57f8187160d065620c841b05c60a0405c8241161a061c0c28b2d14361bd44134143808e095c6bf407380f20a6c03940798832106c1428283054e1a42039c0470056114420c841b088a092c12c82870d22076432b82c4808f00dc10b8003104a122403986e300f20a6c0238165059a050a023c003006e085c4128079053601cc31286e309122af40238143861e03be482890d0cd2242203cc003006e085c03986e30912209401581a700f2059455e82fb15660c040774047840607dc52c8047155103be22984511566080436a829d05620b04127824d0de22afc53986bf098a00c40a14079800600dc03982170dc62a1417d882f1a1901ce039815d02b613bc0298079153e035e0c48a0a80f305f40bd86ec80e7085c412827705c602e454b817d02f6065201bc1a70832106c06b80ef00e61a441538283146a00dc5858ae9162e07440ea81d315222c5403c8a3e806f01cc34880ef0836106406b82a7050628d409a82f90332065c14e802b034e114c2228037028a051c0e881d703b22b9c57d8af9046a006451d82a0846b09a425084ef02b2008457b80dd063e064c3708738806f08d4039869101de106c20c80d7054e0a0c51a813505f206640cb829d04d200ac00181a7104a097c1308a8f1546075455082a305ae128427781590cee2a7c01b831f00421cd406e822903250b5e0af801900a6132c33b42a38be617c4162423581de106c20c80d700e61a441538283026a0be40cc8197053a09a400181a7027206040bf882504be09840ea81d3046a19dc5118a15140613bc26584c1005a00640a185d908ed08d6029803702be12842778021167a293c58380dd098200b40c986f3028501ce07780d70006106420d82e300e60a1405c8b0d152e06040bf8195965a177450d40ef81ae00ac00181a708a6114417d80ef00e6065405c829d056607540e982a3060608d4160869d0de21afc16b8a91162a28fc260802d02850b5e16b8a57017e358c505817315090b5e0b3818102fe1bb452c80bf14190a8e5858a9502ce06040bf86ed156106565868a9702ce06040bf86de80e703bc06b802b034e114c22881d103ba077c15980b916362c34567830d0832102420b841b148a01cc597852716360e1458182a305820d7c0ca40ef81ae000c2298451088a2bb44128aef0a46075c05c83530561035e001845308a2035c576830505f62bbc29180b90562092c2448afb01de0b5c2428234860b0a6c0158451088a0b14329825b1afd035e24080d7045e162a162c2c500f627fc33889f2858b26944cb86691341035e11780d6831f120448589a50afa261a06bc0d7031e00ac0d3845308a2105c20c841b088a102418286550ca607540f0824f056602e458d8a45159e2c0c0398529054606541af82c4860b035c0158481060a24a4490857712290c162408305091a27f42be89dc891b12042bd85790d06276a182c9a50af226720c7c02b08a2111417d86910536075432a8481044a063c2bd857913bd063e6b989ef0d0227e206bc003005611442278445031e0bec348827703a207540e98abd15462d04529865502d2289406b8b3b072216b41ba89ce831f114c2288445166202e415882b3049a074c09040b9800a063c05c823485df13cc0ae4225925224743348924825f24a441a82ef11f1020e313851880f31304292802d00f2050a023c083060900ae015804700e900ae112802b0006299457685e50d922c6c2c2848d025d179657685e50d1e2c2a345c05902b51616001845308a22c6c24686d505620acc0cb824b1ac60c14312448d83f207cc5588d6315950a8622884190d16177c12282fc82571fe43a58a20808f0894001848d0d9204ac2c2804705421fec27784f30baa030441b8301046a08046b24837943606245964047905e2b3c02381f102ad20be18081f904691fe60c4818516250a86229845105662aa41508ab28b0b04ac24680031ac6020c18285850c49148e577845308a22b0c15982a18542063e2918005800a063a291c2351082083617889588257089424686c915de1204291830302ae04ac1068ac28257089400185850256122457d46c9844a000c17c8691032e358c18285850c7f18945558a1302d22a32312c62502ca05bc5054625941a05ec542448d844a00ac001848d0d2218942c288248c4b1a4417d82250056297c001827714b216140b28a56891b297c53383010c4a08d40fc848d146a296211ac90d046a0b8c16b462594ce114c2288a5d056607cc11a4225845e01d631f8075044a35cc33d89f0844b19e431240758c7e19843328d72805700ac03a822f02ae19e43328922805700ac1128b1b00ea12043fc8acf041e081c5988ab31a061b223fccb1b03aa1b263238b2e844b00ac112869d8d3a0b6c17382f105da2104171883a8d3b)) (q (ReplayFast.packedGroup 6 0x349c09142ff85fe12c2193c475063f18e4183c11508c10c1602382b485ff1fa433787aa85fb17e434442e3815e0dac1d342df87e20cba12fc5f70e9103ae27485330961037612f80dd037a072c57c40dd951a071455040b9807e134c075400381ba000c01b85ff017209ec16f8aed151a06c40e58ac3008e2be216fc0dd000600dc2ff80b904f60b7c54a81ab038a2a240238aa085bf037400180370bfe02e413d81bd0352097c0238aca85af12044cc898907662602160c7bf0f5619a43d941438f5e1efc33687aa8173000c05c814304ae0b0423584950006068403f8d7c858b26444c586691319050e00181428173000c05c8143858211ac26a803708a2111432a814302b10b0601e80411af9050e22284510caa04c424a849909b235e416240b9800600dc2ff845308a2092c15a814301720b02162c5430589050e22882590496114c15a82f7053600dc22884450ca6050a164c88510fe178c44342c19636114c2288acf05660b040db8a46854f06cc52142a592b22554334895681bb0a94229845101ba0b2415980b8854b0374001845308a2105c20c841b08120a9415382b3159e2c6c0db82c114890a9e06e8690844b0dec11242a5806e000c2ff42a38a6a1a320cac57d130903760018231019a000c01b85ff032a0a8c06e8395025e16ac29882e30342005c0ad42a38902030c43e88211112217c05682f114cd037600180370bfe06542298451019a034c06e81f9070a0ac20fcc19d033e004415240dd825e172406e4195806e000c22984450bfe0be415381f906a2034c11880cd0186048412b812f0b7e172406e819483f30a9c17c8003006e17fc6b18395146a0a8c06680d3025e08c40ca85c903f10656240887d1042222442f80ad0afa29c2097c195148628bc0e58a50808f01fc1934037808e00dc09742cd826e04d415a4037819a00da129c53b09610136273804d0785037606e8a85153e05dc50540dd81ba28340b58a2081bb05a40c18ab8808f00dc066804681af08f417d4047808e0b5c16682df008e0a6c353829f01ad011e16682530546093c02340d781ae0372175c49d03410a8e229845105460ac216fc253006e000c2298451007a092c23582b5092a1b92166c03700060b3416b82df02ae18fc063803685bf1064204862304b2110a16bc253088a2ebc0c742cd84a600dc2298451088a01cc329824f056a01fc2b9425385f2094a12fcb2315da070454a425384a600dc001825f0136031c0668a1b15de20dc0bd8a97099e11aa160c2c1165e1b4c56781b1152e0b2e01e85b2858306e40e58acf152e01fc0d1803d054b1254235425f8606094c01b800316360b0410e80cd15d9094e40f8b1b0006214415b82a4846b01fc0ce4157899e04b601e846a80f31a044b24037806e08d416582cd059604b411a825f08a6114413d80791af904b60968235006e0b2c1668d7d04a6114c228815700f3094417c82b51ac601e417d4157817a000c0ab8850859b298c532830b14bd0b2e11a80370186298c1868a64825b08d401b812d0186298c17f8a6485830b0441682cf11850b0616e82d110510a8e13b82fa854309dc14fc4ef02b909ee13d8a39148606f4517427b85422a340e18a94806f00dc11ac45308a2111413d8235053d0a860df81c915d90a7e039828785360bea13dc453088a0484001845308a2105c20c841b088a102412d824d04ae194c1588073053600145228b1b16662a5c32281c9048723a433888f2846b124432942118ce222920c7c2110ce219ec45a4037806e12041218671104622640568862806f08d42288419088a102409780d301b235f401b825d0ca6063a01bc12f08a211140fc82871522285c01b81690caa194c55785f90d4900de51f8b0b025e000c22984510832102403986270bfa132c12a82f9056a04d41a8823109de09ec2e48d2b0a8e2c3c01b819511b90a1e1868a1902fe2a52142c10f19f109ee227844507220e342a683150e9d09be2678261807211aa0cac195039a072459141f98cee07e4548425f825a094e5778311161908de361869500c508d611a8b1b061a2c3211ac303060e2c2a0fcca1703062c4a0f9c06503331a543614197893a15b20caca95039e2a820c9c1ad04dd063e313807280eb01d40c789fd0ce227ba0c7c66f0d0627da0acc075132e2694336899c81af035c510817b153d035e0be80d682af055c0ac8a8d02fe284a0acc18502f2282a0abcae9152205ec50b4143858a050c4d1814f8cc626520a1c6730cbe2662097c3e705d504ae3df87bb0cc61eaa06eca8d1426060c57b407b89de058a023c04700e701ec162867b0cca27d2023c451088a194a01bca3f06e62c42002c2cb000a09ec0a7884a805713bc02981628033055c485400591ea001449f4003800600dc00c802b008e05740ad80dd09de014c17d8836808f011c039824b0056006401b800305f6114c22882b102562acc0b881fd03e22cb45988873159d04ae0fc82df11ea2ac4556829f125d01ce0158019006e085c00180730e0e08040fc81f301ba2abc55e8aa9030e21cc55c40dd84020bbc6b2407380320bea015c019008e04c401b802b0006114c228844501ba04ac17e807304a60ad40ec81990caa0894494891d0f2635e4336892080e70064001802b006e011c06e80728257000c0158037008e006406e821708a6) (q (ReplayFast.packedGroup 6 0x1c7e08281e50bfd1c2e3bd85310d96068a384c347005d01f603e84608cfb0e6421684650cf91c1e3838cf319b6164c66e470799be338c2d48ce48a531c1c698852918f51c1e6188c49035e309a380c5571a5119f639484788ccf157c24645fb85361bea2edc5670919161e2ac84b0888317ec264833084a70f841f1845508ae094a217c4cd065d0c4e1b883450625016e02d815e878b12542c3428d8b2e0e5c1e240df8bb6037c1464199833210bc220867d0cce26620a0c561071d01be03781408def35146a781cf03722eda37acca9188605946334129805204a403246ed8976050233fc167028104261458108814b03cc05281208333066433f866f0d0627d233fc9ed0ce227ea220c42f133e19a44c9442f8cd619fc34089f0833310bc4ca4129833204a221fc441087d1b1e29b81a28a7b17e46804539875e048a1b4c60b0c1212c42fa83688a23014c0364441888214440de81bf17d914462208bdf0392355a220c1cb039a07045ec443f887e11045dc81cf1aad11060e28510887f30e45e281c31891100e29b819e880311d43ae412785661952092c127024a1004201843f08820e843a3865c8a4314e40d043fd927e19b449c43ab875619c433d89ea8757263c3318990873f14f4331867b12ed0a4635b82910e220ff41cf40e1875619ec290405780ae03821e0c43b0781091e307824687db109c1f645f18a7217c2297c4750a5d1afe28686228cef0acc34446598aba12322f9c40b0e6516ae08a8d588a7b25d433889c08a43268433889fe8a23071c5de445f86320c541c9435f815a0d7a217c9a30cda266a214c66310190eae4d1866313410e76147827286f7018435743698a1e0cc21b1c0f9024d0cde288833686bf0b6409343378a1612c2182c56703d90b961b183cb07210b86239845d02360e4a142c46f0509038e07880e28227044c09042d78e46120a148c6b717021c44391839c81eb19a4340867301ea2692142c0f71a8103fe06780cd0bad03d6142836f04421a04334880f01ea24fc07c87bd0c260dac33e899f08ea264432c80ff08b618e431b8959021e0b8409183af076635744c440ff8cd21a0433e899f101e03d449f8291132211d432c87bd0c260dac1b786890caa17842f9853d0abe152c5bd84b101ca03fc34e808b016e0dec4c4871f02070cf435140ff8bc219a4340880f01f226443de861306d619f44cf8959021e0b8407f81230d7e1acc35a83af12ee141c45b870b020503d607a8284852b19dc1c642858cd21a0433e8673134a26044cf8b4b08b61cda07ac6690d0219cc1b789a5101e0884334868101ea2644142829511110a1633986690d0226943a485e108ea18e432a8b7b01ca0c1434e42218c0603dc34380ed08be16aa07ac6810cd22434340866912b203e433989a508ea1ef4309836b0cfa267c232836f085e0b943638285075e0ef416b83b30d661ad44bb89890a0e22dc19b836901ea2644376810d00be1964081835f1a3d040e2f085f3085212c418d850b06b103d619b82e307be10dc1d580f50206088467e85208d7f119421783bd08f21c8c3928b810a0e1afc403828512a51bce5d48c5302d231e2378c4d306450b3608a82cc8ddb0a54370c8810cd2222216fc04305bd1b3e37b86ce82a705bc0a9421f843e087445146df8ac208bc0f7461f85ca2432089c47308ba187c08946d591920e321e6c38111a50db61b183cd072101f603e836c87330ec41cc46c987ae175a35fc31d085310a423383ea8d4b134c194469d88ea3502300c6010be612c234dc56f0d351a4629c836c8d1f33441bb8be8860b18e408a823d060918fe5aa82ae8a2f132428b406986c201a2159c44b0c7d035e15a80d7056519de22e8120892308bc248463f88be04821a9c4a1062e129c18c83528c4b011446245ab88de0fec5ab85ab11b517f624d84a90ad917c604381a4892f125c69945e58a62068a2f1c131026a07922eec40d081e0a0a2ecc34d0e7d16ce26c81dd0259135e26b803f064516b620484608b57134426983fa815f02bc46544ad895a0ba417888fe895b2594172891e8443183c25682208223153c25840e38222038a2c2c74501720d62110c3371a420b8c081421f8442087c428457b987214a46414097812e02740104579995232cc1f48c0e8aef304466383e9199d01ae1ae8357099a0c8a034c3dd08ce1c62000c069000201aa1f6c46707d915ce09988268a8f05f450344b782e212da2a1c4270e010f06264872087770ee41e043b587760ed2294c1a91a5d149e23988d885bf135c16f413f88e61d4a094c129027d148e0ea85aa87e7109423188aa875710dc1f9433f87560ea419f8d3c8a430f7c290437986c20de228cc5190cf619cc3d945198f761a043f844cb99862f841bb8cbc8923027c0f5448d8bf203b2244c43108561f62242c315063211cc05083d50719120666c8ce706ee2fc223bc4391a850d4e2c383ac847710f41a9823b183e05ec5b9444f978235421c2c3d50709111622f8688888704e46a281cb1a9d106e6aa81e687cf11d418c83e1063d0f0e1d78351070a0ede1db83b3077a1f0a1dbc7c9076e1f021c2c3150632348a1bdc46507660d843848b6686d70dac34086710fe50dae3d986690f7d0d7e2af80ec86a710f45c38c3702d231821a8c315062e345a17fc4b105fe1a0c33687be8247) (ReplayFast.packedGroup 6 0x1b0c35d861104521b040338ad1006a2b241f283e30d3e07240038ac504920a7434c82548117059c01886bb0c2208a4361869f00ce2b4401a8ac90392001c562808b0119095618682be811b116422382550241001e003808c846f079442840678d8a1c7436186950d3e059c09c83df00ce28cc0168237159207241c08a0f009601941a0832b06de024a1c0c3df1ab62b6427284c315aa0e041a08588870311541ef84470701130e1ef834f06560dfc0f68242846f00ec0218a0f14ea012c11b43818daa0caa033c6c50e3a1b0c34a816707be00fc1c08ad509862b646ad842f141e0d04013804b00ce047453a4381807e0f7c2ec838115b2135c19584e515c60d0430b850289870f7c05c8add007e13942d4850109fe0d0430b88cd15c500c6018816707be131c2608ad115ba02e45198d6703922b22018c67f006200b453a811d1465122620385ac846f05a40138107046e19fa146c371051911a6273886d0d9e15fa21fc1ab17d90fee1fd843f179206e45ec443f839e06ec63d43fb97be320c0db8cae878b0fec4c0407789260f12039c61300ee01cc334843e884f109c5a9414f80e6268c0a789a0887f197c4cb443188e61b521fdc3fb13a90a3600f83451a261c4c14643ff8c1e17a2189c7970d6e1e3a019c4c30065007e25f8312803b007c00e43f588ca11a21f6c0390a210d4e1a9803687cf07740ab42cb83c60b2a043c0870d210b0e043852082ab1fec24e868c81330554161401d803a0262051c0a30dbd091e31d8246876f10fc0f7824282930c240a44067820e019a1c2c47308de0c8a005c8a3001622a21afc35f070a30d40b88c52870b05ac0b28cba86bf31e462f817d18390d4624a801103450b062608cf0806f0d4401b861305810d463188036859f1d4412e83f4815b0c5418b835501820d6a01bc0ad0fd202b43d580ad059e1e741ff803707cd02b61c284a7095612bc250849906a202b417f87ce815b0d443a1848907da1fbc1d980ad0f210d461c285190e861d741db867d06a21dd42be876c86a31d0c28c83850eba0edc1a8843101f21bdc33887d308461c8c5c0835f0f2d0d461a886f78f7e02b43c5467d8eba19f43e386710f4519f633e87d30ce21e92148c6710f8d049621d835a815b02b42be82f10522049235bc6710f150e1625584af0932129c25082ff07360e143f786710f5d0e6e1cd86710cf61fda1cdc39b0f751466167879f0fc21464333c00307cd14e66458c7f037a30aa1e1c55f048505061ea80a302810b3e1e182cf0a7218c6340866b0fd114e61b587e087871eac1b582cf87860b3c3df43c3859e1dbc167876707861eaa234c46908ce1d4a1e1c0f905d2043c3a184a7095612bc25084990862198c67c8b810e46108c17f83c30f021faa244c4a7095612bc250849905fe1dca221c24308861bda1cdc6630f7d0b3e1cd82cf0ed11216333824287ff19943f2439b859e0d46338876a859f1d0c3b18775059e19e433d87430fbe0e6c1d783510f8a0ec41ff439b859e19e433d87430fbe1c0c35b87110d66043c318839b07ff12143e6439b88f60d84234871907fe0e6c056878e859f1dec3818b810e46043c16780f90e861d8c18a84a7095612bc250849905fe1e0c6af84890fd2108c1e1c3151abe14e43e783c30f9514e623a83151abe0c6424280a10fb614e41c643c38786048a3c1c7430fca1fac21884230f0312143e844238766108a3bdc7430eea1d8e338866f0cca18cc23d87710e06043c35987e50ea61f7c2fc80ed0aba01a43e6475d87ae0d423a9c3150fca357c3ec47438f4e1f5433887d687db12ac2578499094e128417f40e18a621a3203bc07701c227d203bc077134a19cc4cc41118ab60442085c42702160fb237dc2590c4511b623683151abd11b621c846c8d5b0964688846a8c9f15842e945f796be05bc60c44978c161424315439d873a328c632816518790e761ce8c3502da30721cec16702f2317a16ac0fd0739090e16a82430bfd0b5624b85ff11d619bc47287830f020b5224bc5ff0ce21a0c47787850f0e0b5647382d50df5098e31a8263092d11e662d8bff040e31ea192c27705dd0b562ff82d5064a19c440043258ffe0b562ff824308f2214414482d50f021e0c475866f08ea239419285f7117a2ebc46780fd118210ec46a8061105633fc3ad45f7853611e216ac5ff048611e4341867111de20b423a87850f0e17fc07c829b117e2ebc2fc83f7119e0b5446180ed11c610ec087855d11ae048c1de88de88db357c2fb846d0eaa1d0a23cc8e70bfd042e356810a8487090c33d866511d5108e2328478864b1ffc21987fd11aa357c23685f7064a193c3ff87810f06108c21987fd11aa17dc42a474b80920d1c0328d350a091d1e29585bf0ad91d1648389190ce2248a39fc86510be19ec43145d98702176239cc3a70b1d1cd626687588e5b069c45c46dd8b921b72376c03b16a11a1e4be89d30cf62722301c41d0c45037e39686bd0dd900ce1f4803301bd0fee34089cc84230844459422188ea180c07b83fb0d0e088407683890565198667a848c891f250c49c867112950d7607b876284fb0b9c2be86330cb908e621d835c824f11d40934155826e04cc13e400b8cda198445340078016001c1368239091e0552399c733183a05dc37947338272060c37947298abe1d72390c3bd16cd))))) (q (q (q (ReplayFast.packedGroup 6 0x5b413688688027014c01080bd0111001e0038001150e00ec018400780022a1c01881df15ba2b240ee8a3308ae1154223806315c6195c324800701b22b541c883751129001e0008a8700c62b1c0098a0f0262104c203817303162a9c56c84ef099e001c041406380022a1c01881dd08b2111c51d403180022a1c22c8447006209742d981208063004c571806300022a1c0208ae3141e104420984071172095c2358ad1158e133c56c862906b6185c0c5803080c700045438459088e018c56c81570241018e53a8001150e22e456883e90822101c00984fb06b6283c568834708aa0f7c22380cd01b228cc56a838d06e626a2016c459088e0482009c0bf00c62b1c0008a8708ae104c2238407005a0974571801304c209bc24984d515b218a4564865715ba185c32480671161004e0008a87005a09745718063007204c422c845708aa0f841ef83e5088e07740ef80891592195c56e80210c92014c0098aa715ba28cc5638001150e11542098415088e2b441c9837704a20a0c562826d128100b60008a8708b2111c0168a7500c62b1c0008a8707be104c203826104de22e424984d915b22b44571862907d2185c450806782ea2074553406380022a1c12c8ae304ae29d40318261117213541258ad115ba2b2456286490065018e0008a870077095c22c8447005b077409040138c4a15041a78390801300ec3784001801204e4016800101a60792004c0c70001001e2e485c304a50006507806314b601240138007068200040f980668003002420384110026001c1ab84cd005a0004560822f08aa018c1d38a0f08ae0f8c1ef8169154e13bc2b9815f001e162c19185550a75001e0168001158208bc0098ad5141e018c52d8049082211541d38009004e069c0038ad1068a04a40b48aa7143a13242c58add051a2b7a003c007158e002428f861d15c613140318a5b141e009c2668a1d0a362a9c274816900de2b7a031c00101862b02009c00101b22b02004cad9141e009c0c180670d8a1c74361869509760004560800901b22b52004c34900ca01240258a5b154e1fec6b484dd15be16742804001941e009c01681a7000e2b1c0bd80670d761b1435e86110e3a1b640048ad500022b7c2d2808b044e2a9c1008acd05422b6425d834911750006507800915aa009c0bd80670d7a1b64362871d0d861c5434a802d034e28041ed801315b216dc1a480010a0a1a041164013941e002456a802702f6019c361869507be13a403180950266004c553804b00ca0d041a2842f15a1018e507800915aa009c0bd80670d8618b410b802d02720f7c208840715ba07a400f8ad1099a00fc19780a900d50026507802702f6019c35e86d90d82179c10b802d027201cc1a0806315b203ec27485c1018a296c09d8aa70266002404a81e8827700b40d381fb0446089c09e8ad909d2001c5638517012a184c30e81370cf22b8c2438ac481f7283c10b807300c62b641a0802702f6019c35d861115be022c55384ef01f604ec2cc8adc80e7283c013817b00ce1b0c34a8217005a04e402e8a5b029207a4032804b154e01cc1d18adf0b4604ea0a4ca0f02f6009c03386c30d2a017405d8a5a82772b64507813b15bd01ce560802d034e04e451981e907462b7c2cf89ac80c700b409c806300e607a209ec5af15b904ee013817b00ce1af436c86bb0c2200b40d38007158e022c0a48aa705422b32004c02d034e001c56380bb064a296c56681ff001103ee26485c70a35022e0fe8152800305ec01384bb0b6e0d2402e85010a0a0f1c03280010792137c27184e1086a0d8407d84050e1e0e82039c3df06820d1c568837f0d49019e01681a70275018e1ef8066806b01cc0a7402d959200b412181c9019a28ca016cac1159206f412140078272001c55381331592022c560830b037a05e403184ef005a1af436c82230d26296c1018adf006a02561f183e109921cf2016c08b158205e456481bd027604f401684c115b9018e0458ac1159206f409c8063006b079c121402d87be00d40168ad1017228ca031c063141e022c5608ac9037a04e4063808d83ca090a031cad901162b040bc8ac9037a04e41ef885100c607941a380b915a1022e564830d000e2a9c0458adf0046283c279813305120f8c1f084110826101c046852b0962132426884d315b22b8c3148ad106b6185c1a38972811b001c553808b15be008c507817f1592115c2238add0caa191c443408b8116001c55382890826101c046881d09de2b6431581810c3222ca046cac9061a283c0bf888881172b240038aa7061a022c04684ef103a283c0bf885f0afa21f2046c2890826101c56c862b0c320654484408b8aea115420880c30759019e1a0834706922b441e68ad480c7009c0bc813b0d861a540038aa70a8e017456f8d6914b50176024806480630d1c448400782ce0f7c01886c30d2a001c26384c1098a12ec5688add15c62b6405c8d5b1466283c016804b00ca018c1a0810705be29d2003c007018600c4033826d158a0f8c13483e504922b2414e86c10d32022a003c0071466031c02e408b95820c2c0de82be80bb019c1368ac5026e001c519814b0822105402e83e107ca0252033cac9000e28cc01886c10dd6059c1868297023a29d408380c7141d001e01886c10dd6059c564808b15c6001c134830d0c2a0a62003c1670062) (ReplayFast.packedGroup 6 0x172025c4c1136a0b02013c01f004e012c1db838315260194121404b876e0e0c025406581ba017601983b700fe0aba025c24301ba00cc1db807f03822c8415740279a5a007e019801f09c6090c025870700ba32ac6188caf196232b41a480270982127c398869505060194262804902aa2ffa02ec707023e01746248c47188a149425a84df069222ec39586110e36022c262815517f2080c1cb857e80bb009c0e08cdd19c20d2425d80df1175012e06783b6803f00cc1db807f019e017400f824301ba012c57584c680970edc067805d003e090c02585d309ba047c04586cd0d2a01d466e8c49004e01941a083450e6a335203ac08b0c221b5c0fe824301ba0edc01981c1152608d4115852f00e9007e02583b7034e089c6558c31195e009c16086c30c5a1a5400f8ca90e6a0d040324227809613741138ce519be312c01382c10d8618b434a801f00ca335c1a08734844f022c0fe86110dae089a02ec3b7019e00cc08d8cab18622bb46578cb118b613bc02e81a702aa2ffc1efc03f005232a202ec02719560b04361862d0d2a007c654873506821a4c02e8bfe82370edc06784e309ba174c1db80330986002a01fc20700fe133401f87350646138457983df010e046a271c09f076d047e67281c11895046e08f811b08c1138609a8d090d8d13162628c1889bb16bc2d18ce489af18dc3a644c7823e0aba262cc5b038231b20e8c1d10a6a0e8a0e9c1d30dc90d361a685a6898711d420081fa893f164c40d448789aa077c130447b896a0ddc384446989a61d6222ac937120a053444044498a0e07a21dfc97913160c744b743b5876a26cc1df89c2888f2f8461d81cd198510fe6258bef0366324221ac81d01b510be5c18cab068a32a219fc72904850a36103833e805300a4146415980ea056209cc63b027102263048088803f00a400f401d802e0072131c26301d90c8602f873283df0e5c109846883cb07bc0f2854f03490c663388968862f0c5c18c832088533314642820f1801109e33d87f4884700dc1e88206884310e431143ab884219941d589e48493093412444218756279a20ac4150d0619ec4e74415938e19e44e544138c1a0a6c37f440d8ac2090a1fdc8591aed0fce305860902210f961f286650ce2272a1f2c9cd0cf6275a0a0c14104850f8e66d8c4502d631a21f0c66507c10f6e1ed86650ce2251a1f0c67110250f6e4a7867b12910f3640c867b10290f263378683123d016e21084f500b50f1e2648a1c874b1c9421143a38dd206821d0cbff10a631ea1c6cd5500650c061a48282858b0b141c6866b0602279a1c6c9e30ce227a21c0c16518890a06307828086730ce42c7437f88b61174158436188920d5e22d865286a3112c22d838c869f15342c34321875a00da185c6f906610c06185867106010c2e4c6866913210c064c8868113d10b3e1678301188e073c5e14301839607345f542cf97ee31540e48ce0846f169c1674191820a08da081c5830205063e0c78190858f0bbc0b086a2857f203c2148808842f0eac4c54211842e084215ac2b50d0219c449342b5923e19ac48d42998ef219c43bb42978dc2221210bc6810cd622a20d7c1af02ca05a413641a98a72085c0d881a8842f085c62242838096139469b426d970606c45bb42558816103427c42539922080c5fe42498c720ad2122c0290e95065e18c81968167160c059422d858e08aa114cb791922022c62c4223968e2fbc0458bc6842f14e40d58c348353322c0d48caa840f0c5c18c83a5006d07162948207042e06ac0e28c2e842f30e40dc8c22840f14a469881cb0af505d60ba8242840308041038bd7038a2f8a103c1cf03863292100cc9d17c2071c66141fb80fe1b4c363865483e7102c30141e988ce109a0f3c2ab080619520eec5d309d2175a0d7c1af18b206a462d41af837a06c462b4197862e054401b406988f601a20cac5f9174505d61fd8175032a06b421f419582ea323c0e18bd482eb07140e381af1799059e0fd8c5882a7124c24a858e82a30f441d3414f90b2189a0a5c5090be9052618e83bd07e504f624f81508017002c09dc8ad0cc622ba09cc2450bbd045e0d082c3033e045c2304129825204e461481bb177d04e60e681b5179d04a65f98c510366325a07dc6010c6e1a2205fc1b3036e2a4a04bc493032d02564b589ab0ce226c2044c5ed0bbd020e238838c80e710ec1ab406f9736190c5cb402d805a2db2035c22f048500b60168c6a80cf081c1078c6e80c7079401dc105048500ce0f38529048500c65c18177195900b60c18c1880430cac1a883288027267c4ce865f1335001e2cc852506ee1512000c001023a004a000c02d00262b240038ac108ae111c0188add038a0084563830b0bfe19540038ac100022a1c09883e107ca221c0b68185154e283c0298096804329d40188add000e2b0456481c500022a1c1258ac504b22b8c1218013000200845434031802600041658a86805b2b240008a8700260b2c3238adc80430f7c0198ad101521892009c00715822b2451981c300022a1c009800f028a00e442885ff141e06240b7830b06022b645538ac7159a09dc03d4013800e2b045648001150e04c42098407005a09741288257158e0c2c0108013141e0614440882101ea0c82009c45908aa0f841f2801280432b1c56280071582104c20a8aa70506)) (q (ReplayFast.packedGroup 6 0x8bc12185cd0b2200f402480c3005101760f68442809331140e68be88053055c019837516d62fbc5de8b4717622f1c2928028807b16c4007803502ae143c28a832d00671a3c1ba837117cd00a60b481ee803b00746378c59041e2fea00ec01d00ce0824604401d9922084c5fe401399be084c6024007800e0124014400b80e211ea003c00b000e004c014848d007a05d45ec85d7006632bc02e83cb003901760ab837700ba32a201ec0330bae00f404f83d102a5012e1cf89ba8017004c00385c1195632bc01480330a2a022c6548371091a055c095800a806705ec1db402980520662017c169170500a60098caf000e012c0198cad0bae1b241ea85a7195203fc1128029005e31ec0ba80cb01762e0c5ff84790316082c64e8325194d00be01484b5030e087c5ec8bff06ee01c401784fd0d0d03fe076847501fe195210fcd690182316c0bb8b828067012c01984e9099e03a2025c04b043d00ce09881350065087e01985350719047e098885907f61d3c08f41f5802e004403641eb86ee2f1a0d2c5ef0df9004e00381a50025075e17f8106834b075c0aa80ed09b206920ebc4750caa14cc200838c81ff055426c81310c6a03fc05b819701d507160e2816502e2311a0e2cc1902fa31aa077c2b501dd004e0098158834b00f404f846a814f1bec3154013800e00d40098473014e0edc0ba845f05ca002c00ec5350b1e124c1d180cf003a16ac0d240a788e602a4053824309ee071423588b909261254463858e819f097412b83308027033c0ba83b7006a001c00985d703d60f3c29a858f0876075a0f5c007006a033c00985d702ea0edc2c885a703d60f440ab80c5112e14d42c784930746069c0fa820107560c741cf888f04362442100c00d063a085a0faccd3180612dc6334013825613a40ba8535076e04c43a783b70262143c0ba85350b8204ac42c84e90962004c12b82b3023f092c2ef40138c4e102c09c8012819f001c0bd80cf023e175a0f8c60d05361cea0ebc1d7092d054e0a9846a83af09645d241c785360cc2095c39b0fd21f94332812a830f075c27b417b8066027c27b4167802e06820a4c14917fa07c45fd414983ea059a009c8710a6a17c439c4007800e012400941078f5e007e3f786710fbd004e0cc8007803e174c2e88107000e0f2c01b800b8a1214540058012800f007c00385d30ba20d346548caf02922f640aa837702af0f9411b4149823e1742037c00b00dd041e00f85d1006a047c0aa40298052220401488870ce62212074c03509ae039e1b587e90f5619ac3f0408b87ee1502003c007003e022c050815502b1024e2fc81988117001c1ea85d280df055401a85090027133c009847302620fdc2a0839305c20d94090885909621d3c12885de802711cc22d82b30726010407b832e801702a40ab4007803e01bc003800b0ba2055400982570469004e26e8013011608d2009c01302f60c4420a89a70995002e003806f003e05542e884dd046a095c01f800a81170974198405d87ee1892003c007009b0664024c48d02b1001e00380d50ba500361cf896e800f003400f806f09ba08d412b80f70c4a061c10f8006801b007c2e983d70b4e0ebc21184cf00de1374098808b0a12135c0f58107000e095c30e80c5001a0c241d58577054207dc02483e5044e0fa4240404997ce335c5c88cd51806071c0b7804c801b085c11b82bf044e120407480e700ba0fa45f38cd51806071c321804900e215243dc87b50019001e5f082011716331466184cb197a009404984bf0d421a1400341078b4e13ec1888217046e0c4415f810701ca0524440896f030a150a0a4c149073d08de4bf89810cc625e2083c227020e0702113cc1517660ddc60941eb887211bc11b408b803e01bc0458257044d022e2e983d7003e133c28e84ef0b4e01bc113808b03d60974188818501da21ec07b82c9090108d6093815881172e2c5f08201198a132c631802501161a6c0494227824e00d210fc311030a220a0fbcc7118ce0fa460641eb968e2e5c5b68b8b172205b4188837710f507065a38b9706ee2e420c3cb47172e2e2c5c8831106ee25ea0bac1eb02e905ee0098311082a2f846618375197d0556076825d024d01be063806e827717d442c862b081613e2037c01f02aa00f404f846b117213642e880ed013e090c26e80cf06b201bc10e813b043d01be441899d101625c4030806e82ab007c08fc09f02ad03760c4816f18d501d62058622805300a4452867b116101765c88477173601bc1f4898e807f00fc5ca8185198100fe0c48187171500a633a8681114d009e12981f703ea302200fc075076e02840138cb1006630c400f8b8302d2316c0c18cad15da13bc3498bff195e0edc02e81a7019e0f7c655402780ea0edc050805d023e00cc00f80df0236009c0bd80dd09de069c0aa8bf918920edc0678c45005200fc621411b82362d7c0c48c46823705f40bd8b9481bf17dc0bd816516d9007e00f811b170601d606383b680cb027c121405d89c6090a025c4010069009e5af81c1172d007e00f802700ca0dbc6188caf196232ac2cb85250096069c5758aed006601741db406580ea2a4c01983b7003e02a4032824280eb0edc00f80a904860704590803300cb037402ec07f08e60aba013c3b7003e0e0c013836f186232bc65885250b2a012c0d38aeb15da) (q (ReplayFast.packedGroup 6 0x1c612b818f0596090c45c842f07f208740f682bf030a0184100403d8016022c003801d007a01c401c80dd020a064401c84d5026211ac0478553014e01b4056885881bb13542af846a80e300f4005807100ce00c601880dd18b501c600e808b000e0b2c2af824a807b002c01e8105017a00f40458067000e01c400e81e3001605b412b861d0ced047e6548373195501c60458007003a1354165822a807b022c0058007003a135409885910aba152c2af85c70a120b2c121826f040e23c431b811f0c4205b4122821b02a632aa005c01d000e077c243803d02b217242e588b9031e00641ac80710016094c006403d800e007404582230079092e26a822b88d617e40208676845311c41ab80828447172421184d50262152c29e85f910b2092c311840b09f223c431b80888117022c0cc42139962166c65642098b4616d467140dd80620372100c1ad16f1037606e8b6c830b2ecc5f383e917e1054e0a9822b0db615bc11181ad045105b60b68b6d18c6061462d408b8402022c00e41538412054c0d682a08117001c01a855f04861354165846b0382010401c808b04b219da045c16d0116084c0d68c5a854331640fe8c90853325bc1d88982852f0a5c2d085b919610a5e65585a319bd00f601e8186850715442b18cf710b201d603a84f8817f000405f8a4084c717b4131421f988e2fac0d98c8c816f310464381b317c9007605b8067003a018c05b8105016a00ba0c8c04f020b05240c340b7803a04140c8821f0e7e02dc0a4421f803a04140c88423000e15742a5855f0aae090c1128149017617540d4821b8382091428a888110f60ef443c4105803a00bc08280190292082405a821b0e3d0416003801d01be171c264854b020a0524103821f01de071623a81c48413316c63d8209196109160e0847505320716284814b0e8106be655838118d1037e0e28c5b1a9632b2017c02f01be316a082c55f0486041405a802f035e306200ec0c3003908de2fa8740803b0074113c227030f1d141e48186844f089400385c901d1019e03382270d0619bc4544227914619c44574027804e0e8201fc03f195a32740c58b828237046c6188b83030632b210acb8317fe32746548cad0c3209120f5c21503d500960bf82770049059e249849502ce057a10bc261092620720b9c08f014d05c66458d4d17d105260a48478806300c40b8816f172905b60b9816f02da2e2a0b9cb8302e63272017c0df005e30c2109cbc717c205cc5a341ef844e2f1a0f5c65b1245073622582a8830f2434336890482ab27444bd8671138d03a6069802c819f1134468408b98b232140b98b7880df26044bc866912f9019e44188810cda2222026c43b04721c5c19c404588e60db2003c0070099002e6348c8b0412337a003c007008a0554005806700de0f4c01a847301160e4c22e80cf024101be033815508e60e4422e812104ba095c198803480cf04c4239845f099e01bc285851501d1001e003800b008a0f5402e8473072208bc161404b84a60732006c04b00190116050800a8067335c6338213180500a61958329001e124c0af4013802631a2012c18719c6301c10a8cc88047094c0f7400b842e001c01481eb0b86171411b8025004635a4022803319b6020466e8be9180a002c668403386b200cc033828303df334c0e6c3491721019e1ac803304a60a0a012c007045e0092019c03319aa00cc0f7404582620c5426d80450b4e18941c2843701ee0cea012c237042e001c01481eb0b86171445c81cd0a6a0e8c25980d30b22019c6688cd317ce319c5c880710049073645c824303d6170c2e281cd01a6019e033818e846b094c445406786b2019c11a828392d626ac33d89ae846b094c11a8cda84a70d0c1a28b94846f03340034235810205dc6344217800e00a40f5821700ba08d40c784f3004614d42e185c502fe0bbc0af832504ea005c2c6837f1a32163a11ac007005207ac0c7821703d6170c2e283e302ae08d45c6822702d60dd4624423599c20dd45f54227977a05ac5f54025804a0c0210bc1eb0b8600d40c7821700460bbc14d817e842f07ac0c785c3019200b20f5c0ed042e1004066805d045e305a014c007005203b40f582178b660552105c215041632420f5c029000e08bc0f5417f82fe311c5af818b187505fe10b817f03022e52112c85f10ce19c4431421f8f2a1e343388788842f33040c18b8a8423338c646820f180d080601e80ee83d711d420080cd03ce01720dacc87188206d466541c184220a5a0aecbef179a083c5d8415b82ba056c249800f08d5054e5f78bc704122f32014c007045e00a2033c071038207ac636403d81860072014c0670052001c45c815702a617340198cdd007a2fb20f7c37317d907b61d58216839b33545f381bb1911070603881c102ee33841bb8bea80cf00a400383e700cd00a60148006830f027c0c18b99169e08545c7409f98962fe410a8c40805b027c016417b839a2f92014c02902a703642e740ff82b6057400b82ea813f027c0b5817716bd012e1cf804b0cca26f2068cb791732083c5a740198032194448e86711251027e6238b9502d231aa038ccd3172205dc633406781a2173a024c201063a0eaa014c5cd045e090c066805d025e00a45908cdd17da00d4287851502ae0dcc66a8329065a11bc00882ae807b0dcc66a4029819a) (ReplayFast.packedGroup 6 0x2c099800709aa11ac01c803f0382063c0ca854b01b901b603d8243001e041c18b800b0266001c27784c90b8e036c029826f0056018c038827b0a6201b401a85710a2a354c089406d899214c4258806d099214c41ff873b029607d412385e480f7003c0838317001604cc003855f0ac200d40c7815707e61cec006808f007e18ac1f686ed0872012403d8ca8811f001c007855f006a041c18b800b02660fcc39d800d0ac2055c0c784ef0b8e044406d81a516d601240478cbd02f20fb4621402f89de171c21a400f801e041c18b800b000e029c0cc815900ce08c40c381d503be159c2a9802f042202240c180d105361a9a017c29f04ea00ba053c00f020e0c5c00580070332056403384410462061c0ea81df0aa610a40538211030202260448c4a814f04cc277851b087602ca04fc2110852062c0c080d1042e10fc044cbf9041e309a01eca95054e2b2a007c007020e061c01380330a620c5c005813303320564033800f007a13bc264829f0ae618dc13a8088801f05640cc81070016001c3ab8441062e04cc277851b087602cc2a985311a3a003a01ec03d02361a9c13b809f01be2ffc0be8c0680f7334c0be8c42805f04cc27784c90dde029c2b6400f80c6090c23588b9001e00e403d803d007e00ba083c00b000e13cc08385bf0b7a10d2095ccd71806083c64441078016001c29586d0820b0a641de83b312d903a62b88441006900be10a8027005e03a40828619062208b4083411f92ee19a44b941078972141427f834709be2e62074c0e917cd04166628be103263212074ccd70326322206fc0df196207ac65340df840607fc66640a790b217d40534077826614ac2798077027a12c206ec5f5066103061dd89b7138e0ec44ec40b589e20d52059c5f5029d012e33687bc80630c1c385401599b62e4c1a38cd080170054033804b001600c400a80df000e0b2c0ac85f902760cc2053c6370bbe33d2027c3b90769002e0258031002a002c003815901d213540ef82cb0e8e22e42fc80d90451012e003826b001500c600a8198805f32340d68bea802b001c00585bb005e00542af8035025600c402780a7000e002c00a855f0b7616fc06040318abe16ec2df8104802b00bc003800b0b7e0a8c00a803109aa0982018c0b500c5005600580070b7616fc018818f0016001c2958107048600bc151804b09aa04c406e800f0022005423a80b3046d041e003800b0b7e16ec01881c0809716fc2dd80310b7a14ac0318c810352063c0e0855d009a11a40258879112619c444740ad88e60a52047c11f17b100be003800b0b7e00bc047855f03b202b2047c007005e135400585bf0a56023c00c83a30291023e003802f011e00e406e408f800e00bc00585bd0b7e0b2c06d408b8cc61eda041c4390bde188a017c00b000e16ec2df80df031e157c017824301be063c023808e805f001c00585bb0b7e037c0a48224802714c404582aa801700bc0a9803d0026001c0058531026a06640ac810701060564003806701be00c40ec80390d59054e00981590016001c0ea8013005e0664131815301d303a40334153826a14c44e2831701062d6412c828281071104041413b84b2095c33b40c780de0f1433586711391004e003800b002600ce0ec84d50a7d004e0198013005e0f542ea4033800e004c2ae802f01d2063a009c013005e00cc060c0df031d00ce003800b0a62004c0ea857109a627142e5802f02ae063c0e9801907c607bc1b98032811f01c413d8531033e18e423a81150c7d004e01780130baa001c2af8243001614c41e88087008e09ec0388327033d020e09d83308027001c2e58207001614c409a8557005e020c42c846d138a157c16186a90556089c1d48017002218e400983230066030404786230c9a17d427c8411082e045a060c02d06b208d2041c0e9038100be003800b005e132400381d90a7d00be01780c102b2001c063856716d6002c0ea81db00ce1bd404180d5052e06bc1b98154818f03040ac80c7005e001c264800b0a6215b40a9850d08e207d45d785e48183031c01780070016171c2e48207018206bc0b2816d03b615845b581570dea0dcc041416d82ca001c29884c90ae214242e382070a6204d426484b102da10e42f7835c82db171c6ad813f0d51044e239811282cb001c29881350992171c10381c4818f001c0cc80350abe090c2e480e7005e002c0e086e3018e01c4036408397b22f1c0b28bbc80db15742648475017a020c043831f0abe14c409a81a30e16005c0088635066e01b2041cb7f02061472038ca9315d606fc520402f80e2020c017806682a7056429881350ada098c0eb8cf680e3020c0178071000e002c2e382070183145400385c7099214c409a818f0aba11b4122887b04361a9443f8b6510f1020e03880070992002c29881350b9207544e286dd0ad60c5c13184b10a1a0364003800b0a6207542b5847103a6079c16186a904be020c008832e811718e408b4071800e06642e4802f038100f61048212801700f40058158803b00e40b9400b803a01c401c803d0016022c056804f0182175428a806c814f00e426a813108d6023c1f980a680e300f40ac803d001601c4082c031031d02b60a4801880e300f4005808b000e00742e38515031e00340b682570c3a1884038856102ae169c21783f903da01240fb816f1721)))) (q (q (ReplayFast.packedGroup 6 0x5be0d382aa82db069c2fe4165834e07e20b1c1a7054505860d38d3a81eb03d4121415f83be090a0aec1e10485056e0ea824282ab069c2354153834e08c20a7c1a70339052e2a782428293069c2b84147834e0682084c565048502be0d382ae803f18d4325801e813f02bc146409d888217e40918688801727c40ac8811132605244af884d0e0619ac4f683f713c210ac35a86e7116e03e416e8147048617e4005848f0c0e0a2c13881090466039404e400b932619ac4f6829b13262134408866b13da17e41fb89e101f2051c12187dd0bb6027c08988a3138e03944db82930015007e2b2801e813b027413241499326199404989ee828f264c0a389ef057a001a0a3c0931326257c15b80068127024c3a440a98152090a0a2c53501d10256317863312c5007e00f8094804b007c0124143803e35da09ec01f069d04ee00f830a81f7007c07d4137803e2162099c01f11e102be00f80ae8257007c3304129803e17ea075c01f01d5048e00f86368237007c5c44117803e233a089c01f0a25044600f874e8217007c2fa4099803e0262083c01f1a11040e00f8d0a81eb007c67a40e9803e12c2073c1ab16b5005e24984950346005c0b140df8396073c5dd400f801e187c42540dd95322a6c23040d18b96017201dc1350262178c01d40bd8c720b32055c44b071500de0e48c2c803f039c25384ab095e128424c803701560bfc00f40ab828600de06f80dd01a202f41898197015600dc3d5876f0f4a0bc41fa83bd0d620d8a06fc0bd0f7d037605e876681a302f43ae87a2817b1d7405e82910f8902f605e876b017a19c43b440bd8626065c05584230aea034416d86710ee20d8c01b86b30d721f34283876501ba197405e86650fca1d4c0f485e105362eaa06ec62f0c661f94333879c81a30c4c0cb80ab0fd21dd401b82d906c61f4c5c083f5077a0b5a065c343174103061878006817b1e6c30387e8817702ec418890105ba23f205dc0bb05b2083205dc84305b62102054c0a9060902ce19086f30bd61df2058c1771769029e0db8c7c810b02141ad402b81fa00aa01bc3150efe00da04fc267013b03b40f18676812b154c67a88590d7d00f6034803c811f00440a2809d03c9022e1d3804f06bd02263908d0503d101ce18d805f00e5021e09b8d0e810b03541aa40838a2a1b2203dc663127d01de04587bc80db0554336898080b724fc334893a80b309041404053892a051c2ad841a805f08bc0174029876200a2027c04f0181011605080448093182c683403f877a048a01ec75f04f900e642580f5134500c627985d4801f0b44007402f87aa193a014c31d08ce00a2015c28f00c20b54355810c80431a943128021025100a619a8378801f0ba41738832801701840854007801e030c00780bd0016003c00380590b621a2c01a818f053600fa003c00b001e01642d88d69000e00a4165811b00ce02ec2ea40298016003c3fd84a100b216c4003802900c6046c070855f00cd00a609d8007007e019c2af8038804700740ab401580460052013c4930055009622088590e750076024800c801f003c0668007001e0b2c00e8025008e009c01485d50196046c1124029804a003c0038047004e03bc0058007099200940078047004e00740cb81330032152c0e24025803a001c00782cb001613cc2dd881d02360704003800f003a16f400584f3103a16ec0af82cb023614ac0cb81331a0602c40c785f506c100760078007008e002c1a98077004e061a007c107001e0074117802f0486001c2e4800b005200d400c818f006203fc354802503e207d2018c21f02ba022404f81b303062ff4068820b0d4e09dc05b4029820e003c00e822f005e090c00385cb0b92002c2ae8031007a087c227802901de0704063815d01120dcc0c1812b01a20884004403d8a4603fc354863904ee09d404282b08053041c18b8007001e152c00581330aae216423680310aba0074117802f0486172c2e4844f017e10fc01e806d04ee09e405b805b0cb6102c21d86a30052034c0118053004a244a036c1610d4e0b1c11c802900460254036815d06e604aa036c9110766243a029c225046a04aa018c007001e041c00e822f005e172401881c101a605fa018c007001e152c2ae8107003a08bc01782430b96172418b800b026611b41b480dd066218ac39d81030c9a192c47684070812045c22780d302fe008c445402f800e002c0ad83950486172401780350032063c14d809e805f001c005813b072a090c2e4853d01de027c0e0401d801e041c003800b005e17541ea801d048600c4031807104f614c40b382ab05860c9c2b84031862e002c003803302b600e4013829b01dd00ae24e8570803b00c40078107062e002c003855f006a063c01585d5003a035408d401d800e002c0838317001e00c42af8035005604cc1f9806d00a60072036c00b000e003c2b08107062e157c01a8157005617541eb85a704ae063c03d8259001a00d45d2843903da0124036407b800e15842d382570abe00340058133006a0fcc0ab818f0222020c0f6804904b201b62bc8cd303122e42015c13307e613bc2e3861d0a2a044406d80530056354c13a82b30bbd00c60078107062e001c03d806d0baa0f5401c80630a6203a41ea83d10072018c043824304f601c401881c101aa00fa018c0070662193432580308073) (q (ReplayFast.packedGroup 6 0x10c2025c44b08a2115c31d814e807f18e401a401f829604e2002c005107a007c338883e803f20ec002c005126e001400f8b71007d007e002801f007f25243358944803f001c00581e312590016002801f007e19c45b8892e807f00144958b71003f06cc02d4005803e0a74002810f001619c402d879908da24d432c8117100624cc21d80f9007e24c200fc93f036624fc00381e30015005e24d81d4801706640ac800b0346002c24685f916e2158c00b81df02de021a00bc44508e207bc33b8155033e021a005c0070096013c005866f002e0adc0498964802f0144025804f001619bc00b815908ea10ec3f3801e80a3013c0bb800a809f013c02586710d06005c0ac8007089618e40cc87ed12ce10ec15b801e809f066417e81588097013c0ac8475002e0664036843b08ca012c028848d0bf2347408980970d12019c1fe80b3024607cc3aa83c1024a0ebc02f80570cda1abc0d2405788ca1abc4074051809e012c00b81990876056423a801e8097012c3d6404f802e066421d87a902b211d4027848d0bf2044c04b86890166048c0f987550109013e21d87a9003f17e400f401782b206645b88016809303040ca8c9e802f013c0ac8017033217e4344863506c2019401d86770256019c02481f3038e0cc417b800504ae023423f8075028a0354438808a809305640cc804f002e019401d80670bf219dc0788475091a042407a86890c6a04ac22280a508ae0d8400180eb09da13bc061809f00922d641ce862105360144275805701b5012627780030332023412b8251083e01242ee82f7000a02fc0c340c387b203141d640bf835e31cc0fe8cee809f056423a8017033217e422280a5091a05740ad815f0cee03c402783c701b2030c0698857097a019c0c382f9001e128c04f8b4d189a05a4639404f83320564246801702b617e41b081f3038e036406182f7000a061c1d3858b009e33bc605820f1929005e0cc8159000e024c24685f902da025c344812310ae019c26a81c702a6048c05f80e70476005c64040e7887a005c073818303120bdc0028c32817f07d40c980b785ee00140d5409381260562059cd150c3a14340918652815f02cc1af409983ae1a7202cc059013102a66a4816502f5021e05b85f907ee028403180a9010e099c08980f306c2036421840a9814202dc054829b015e0454124869c816f06642ae80a100b9000600080bf036e06c2057c2f3000a02da012c25d023a018c29884d103ae0524239817d00e209ec01d8185015e004401a847304b603dc01283d50da9075e12e811d00c609ec32680710025003e0f3800e8357351c0d581d683b7045402380d6813f027c02741bf81221bc20dcc2bf07c20f3203dc3db00f505d60b780b6827306fc0ba40e9827203a20b8c17103c2073c0dc8bd08167034c05940eb899203aa0d3c0cb034e2e7a040c0cb0102069e674834719d9032e0658b9d069233aa065c3450195029e0d380a703b501fe03f836683772df40dd8b48831701fc057401f81da007c32941778b22066205bc18b016d05160a28176832306445ee41ef88e609fa0f5c4750caa03b412e85b30565064e31c819283cf0c0c00341e582220cc208fc11f12dd05160a28c7502d22e820a2c183028905ae0c1816b16e905fe0bf862a838710ec11c841d0be605fe12d862282ef313c60d817716c105ee0bf817b039e072c5df417b82f631020decc2118aa05dc5b4403980722662038c1bd00e2070c0e48a8a83c70adc24241bf8a6a17420d8c1b11459062e0c58c29039206fa0dec1bd00e1062e05b81b7037d029e0c580a683b7069c0c58bda83ab12a40a441bf816e2f3c0d88bbe837b28dc0de8a2c832332ac0e48c3481cf06fc0de80e716b9062e0e181ab179d06060c581810362076a0c5c1d5036e06440c58b4483ab076c0c58b5a832306445f0417f98a22fcc0e48cca81bf037c167818103162d140bf81cf16d106d60ea81b483c32fd40db8c9883bf1354020815483b307645e981cf193507660dc81b717ed037e06f8446806f087c01b81b703b1076e6128bcb039232120ecc1b117850346068806281bf037c5f181c9187d06465e581b11775053e0c281910d96053a01bc03717a5075e0de8c2883ab07540dc81b118a1075661481cb192d04ce24e84a50265074e1eb872e832b0c34003408f80d6023a03ac60b00e900ae219802a8277021c09d411b810e046a02ac13500a902762fc80ed032a021c04e41c58d4a189446983b68383135426785ce826704cc0918654837f09b45ae414582d62dba0a0c1410a82028a018c4ef006102ee5be81b116c50156274814480a3354c028805480f724f403d8936801f003c05d41b38ce21a044a6402191a60082014c39900521c34321844880d3109403483a4835f32dc62f820518fd06b629a858e835313540aa840c834f329c5f281ad190d069640b880b0ce2002a07ac6090c16048c07a8656803f007c1214017834e005a047c08f0485009e0d3802680a7014c1214021834e0082017c02f0485059e0d381668027069c009412d834e04b207fc1a701fd068e2ed82428343069c354419f834e07ea0cec1a703cd025e0d38096814b029412140e1834e03820cbc1a704c104ae09582428327069c3634191834e100a0c2c1a70585028e051824282fb069c11f41798922090a0b9c1a70c7d) (ReplayFast.packedGroup 6 0x31c0878068802b000c0058005000e004423a87010f6204cc07d833d00020f4417182f9001e0584053812d035500460028007056e010a004c99913061814319803c800b002c00183c301da0004032812704ba0eda001c01d0032001c005800100060c0c060800900f6001432289f7031e00540a682ef05f63172002c0030372002403d80fd006607b4005802d005e055c23381950182001c1818001003a00141f789f701ca0af415c806512ca0acc17d80490d2e093c65c4009801600b4001802f032a03040198001006a07c414d81c500463282002c47d006607b4005802d000600bc0ab8467006a06e421581950182001c1818001003a005c134860701fa00542ba80050cba025400481c500460bec65a4009800210ec28a808307820404295801100122e92002c46708560f743af87610a0e22dc20281e907d6043419980730009005601a81b90016000400c81d3000a00ac0c74003805a002c000801d002e006401a8007132e26643208645004e01ec30382ed0006007c32e85750baa00542e9401f804e01ec0dc801d133200643b086e705aa063a00ac509002a0a7c22a811105ea31da001c00b00021254252802900ca052c00f800302f100a60058001000e0aec4aa81150c7a035c0cd8160804f002c016802f02ae00744cb803303da000400b8035000e07c407180050052010415d8955022a08f401b84950b02009c2e94041800201042c0814b0ba5010614d860d0002050c205840f05c600dc17c8053011e016201bc60d0536050c11e85dd006207942878010805b002c1eb800507aa055c1e88001006a001c1fb81ed038a008c01483030182065465a8287194100a600e8019132e26644c1857d0051007601a800b003a00b4002843b0a2a000404181d307ae0f04295804d005e04dc31180098a5610ec1fb8111001202d2016c00b005a0ebc1de8157005f0004050802f0082018c1db80a3027e0682016c1b9005a063a019c3f7006900b6030802d00f60d0401b84830e4e1c140228035082600ca022c035082607b4216834102ae008c044834b0bc213ec0e340338032002c000814101420f540178032806f00d4231841303d900ce10c8190805b00d41bd846307ee07b200ec0770ce2109a00bc7e30f5219943f3401589921424008c111026e03a2001c0550ba50006035800105f2003c06680a90b7e17242e581750382012a000c00300d604540008011019a0174098872d006a034c06c80150a1e142408380d680230334000806b030a149c0018285002200d42878515031e001c0ab81b9003a0014194806101a62d240e78ba68023004406c806b030a000c2e7853502c6074424984d90b1e05440f98034802301ac0018035031e034c01680df053603fa000c06b0b9600440d08001008e00cc0018016800311cc000807e80230454035801103be0b2c15980d68023004417d85c9000601ac0668007006e063c01a80d305360602008c06b000e17240018d3f055a033401b8d41031e034c12681808007011408a8401000618e401980d68007011431c811501ae011420085cb0b9216fc3a48639017a0454035803f08ea061402380110d3a034c245800706b200140018baf04b60c9c0278051147a0724504834915390146082806e809f292c0e480dc808b11d403582f9033a003c02281eb03690116007806b05f217242e58557009605d406482210b0a02e4022404b8e5a065c040804e808b069c002403f8aba00041ea80ab170900561ac80150009005e00b85cb0b9216fc03580d30096011426981490a5a14c401f811501ad011602280068097172c2e4806b00a214c40a48167015e063a022c359000a01140258037068602ea022c359000a14c4008814909a200d40e382fb0032055c03d80cb05a6041200bc49b095200ec00b806b0ad1009e0138017029214c408140418002028a017c02f07aa002a017c0a1005e02b41c780410352002a017c05b00ae0114005817900d600bc0ee81ac80af015c02dc0010015015e206800a8097113c1a480368087010c18c8960808719ac03c4015802a05c40ec8343069206ec5d3401b8b060952008c531028e0384008801b05190006396804b008600042298459089a062c08a82f9001e06d2025c04300020f54067404380020e243968115007f003c17c817480030f5401f80010e6e00d2000c0a10e5a00fc0008042805b0b3c016804b039605aa025c02d059e06f40e780b11689010e13d83b700e20242000c03f0e5a00040c28135014211cc29381210912134c2a685c9026e05fa000c0a1000201741be8091070e172424484190c46015c090403f8142073401f855d006a02840e685c909a60acc1fb80d30086070c197403f8e5a028403181cd02de012c01f405785be145424583d3023a0fc4021811900ae06fc012841701a608e202bc12f02e60172028c0d1089d013e1ac8004801b042c329400580a22114481811f000a013c4a84005801a25dc08f88050cda25c407c87a10eb61ad41cf86e7013a04a4144887904e60012028c00d0d0219c4005800700a20e7c4df81e312b9014600686810ce2013c4df400d801a256c028896e801b26f44b7805712de001c00581e30019015e33589b880a326f433589b9009f2dc4006404b87aa0d441db8537026a156409b845b05660094021804b027a14245d284210876))) (q (ReplayFast.packedGroup 3 0x3400780990e91003e00084750786004c00782f9014d003623a855d0aae152c1e18001013600343698155078617e43298635016e0a6c09d400d88ea102420380010c721d2408a80bd001a01f430d801b07a200c2008c005091a000a004cb71000b000c005800508ea0cfc20087490c72000401281db0d39001600280030016004415284750e02088400a87a9026603ec000803f108e12b4004858307a217540ce80ef05f2142c0c68021077e324a004c003000a0044152800b04420b1401f80c7002a211c0878995001203ba00ac011002a19a401c4015800a00441528015130a268c319800b00060884162803f1092) (q (ReplayFast.packedGroup 1 0x34002800b0006046c00786d30aae0f0c0008007053604b405b400f801a002c0008005000600ec08b400d801600040028003000e101c20480110786) (ReplayFast.packedGroup 0 0xc00480050006123400280030bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20968 : (runProg 6 (evenMask 217) (s20968,get4 s20968 0) p20968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h80 h84 h87 h90 h94 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4965 u76 76) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1157,Z5903,Z1157,Z1157⟩,⟨(R u43 Z2223 43),(R Z7128 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5377 u84 84) u96 96) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,Z6216,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7573,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5541 u87 87) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1627,(R Z6500 u94 94),Z1627,Z1627⟩,Z2651,Z3639⟩,⟨⟨Z1004,(R (R Z5767 u96 96) u127 127),Z1004,Z1004⟩,⟨Z1982,Z6815,Z1982,Z1982⟩,Z2816,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5198 u79 79) u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1219,Z6012,Z1219,Z1219⟩,⟨(R u107 Z2241 107),Z7407,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3098⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z5405 u84 84),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1468,Z6336,Z1468,Z1468⟩,⟨(R u113 Z2513 113),Z7645,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3380⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z5582 u87 87),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1755,(R Z6586 u94 94),Z1755,Z1755⟩,(R Z2680 u84 84),Z3756⟩,⟨⟨(R Z1091 u87 87),(R Z5786 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,Z6858,Z2022,Z2022⟩,(R u64 Z2848 64),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5258 u79 79) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1284 90),(R Z6066 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2311 45),(R Z7453 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3162 64)⟩,⟨⟨(R u72 Z386 72),(R Z5459 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1541 u26 26),Z6402,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u49 Z2529 49),(R Z7736 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3493⟩,⟨⟨(R Z907 u26 26),Z5685,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,Z6692,Z1837,Z1837⟩,Z2755,Z3818⟩,⟨⟨Z1108,(R Z5816 u127 127),Z1108,Z1108⟩,⟨Z2063,Z6940,Z2063,Z2063⟩,Z2872,Z4592⟩⟩,⟨⟨⟨Z161,(R (R Z5333 u84 84) u87 87),Z161,Z161⟩,⟨(R (R u90 Z1355 90) u94 94),Z6128,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 Z2328 109),Z7507,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u65 Z434 65),(R Z5494 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1584,Z6440,Z1584,Z1584⟩,⟨(R u49 Z2577 49),(R Z7787 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3557⟩,⟨⟨(R Z986 u84 84),(R Z5744 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1892 45),Z6785,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2776,Z3883⟩,⟨⟨Z1137,(R Z5853 u112 112),Z1137,Z1137⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6992 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946,(R Z4700 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,Z5970,Z1161,Z1161⟩,⟨(R u107 Z2227 107),(R Z7142 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z244,(R (R (R Z5381 u84 84) u96 96) u127 127),Z244,Z244⟩,⟨Z1413,Z6300,Z1413,Z1413⟩,⟨(R u49 Z2492 49),(R Z7598 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3320⟩,⟨⟨(R Z588 u16 16),(R (R Z5548 u87 87) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u64 Z1634 64),Z6524,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2659,Z3672⟩,⟨⟨Z1008,(R (R Z5773 u96 96) u127 127),Z1008,Z1008⟩,⟨Z1988,Z6833,Z1988,Z1988⟩,(R Z2836 u87 87),(R (R Z4382 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5211 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1225 u8 8),Z6032,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u43 Z2245 43),Z7415,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3102⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5411 u84 84) u112 112) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1506,Z6352,Z1506,Z1506⟩,⟨(R u113 Z2517 113),(R Z7653 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5586 u87 87) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z6604,Z1778,Z1778⟩,(R u49 Z2694 49),Z3761⟩,⟨⟨Z1096,Z5790,Z1096,Z1096⟩,⟨Z2046,Z6869,Z2046,Z2046⟩,Z2852,(R (R Z4570 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5274 u79 79) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1306,Z6076,Z1306,Z1306⟩,⟨(R u109 Z2315 109),(R Z7457 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3176⟩,⟨⟨(R u72 Z391 72),(R Z5467 u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1572,(R Z6414 u94 94),Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R Z7771 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3500⟩,⟨⟨(R Z932 u84 84),(R (R Z5701 u112 112) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,Z6724,Z1856,Z1856⟩,Z2760,Z3842⟩,⟨⟨Z1112,(R Z5829 u112 112),Z1112,Z1112⟩,⟨(R Z2075 u8 8),Z6959,(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2879,Z4624⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5353 u84 84) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1360,Z6144,Z1360,Z1360⟩,⟨(R u45 Z2337 45),(R Z7533 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z474,(R Z5501 u112 112),Z474,Z474⟩,⟨Z1588,Z6456,Z1588,Z1588⟩,⟨(R u113 Z2602 113),Z7797,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3581⟩,⟨⟨Z992,(R Z5751 u127 127),Z992,Z992⟩,⟨(R u109 Z1930 109),Z6789,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2781,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1144,(R Z5861 u127 127),Z1144,Z1144⟩,⟨Z2175,(R Z7003 u94 94),Z2175,Z2175⟩,(R Z2971 u26 26),(R (R Z4708 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5047 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1166,Z5980,Z1166,Z1166⟩,⟨(R u107 Z2232 107),(R Z7257 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z272 u14 14),(R Z5387 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1423,Z6312,Z1423,Z1423⟩,⟨(R u49 Z2499 49),(R Z7602 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3326⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5554 u87 87) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u64 Z1643 64),Z6548,(R u64 Z1643 64),(R u64 Z1643 64)⟩,Z2666,Z3684⟩,⟨⟨Z1064,(R (R Z5778 u96 96) u127 127),Z1064,Z1064⟩,⟨Z1993,(R Z6849 u94 94),Z1993,Z1993⟩,Z2840,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5224 u79 79) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z6048,(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2249 43),(R Z7425 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u72 Z333 72),(R Z5415 u84 84),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1515 u94 94),(R Z6368 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7657 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5663 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z6620,Z1782,Z1782⟩,(R u113 Z2714 113),Z3799⟩,⟨⟨Z1100,(R Z5795 u127 127),Z1100,Z1100⟩,⟨Z2050,(R Z6892 u94 94),Z2050,Z2050⟩,Z2856,(R Z4578 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5317 u84 84) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1341 90),Z6088,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2320 109),Z7464,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u72 Z395 72),(R Z5471 u96 96),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1576,Z6422,Z1576,Z1576⟩,⟨(R u113 Z2553 113),(R Z7776 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3517⟩,⟨⟨Z958,(R Z5708 u96 96),Z958,Z958⟩,⟨Z1879,Z6740,Z1879,Z1879⟩,Z2768,Z3848⟩,⟨⟨Z1122,(R Z5834 u127 127),Z1122,Z1122⟩,⟨(R u72 Z2085 72),Z6965,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2888 u128 128),Z4644⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5365 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z6160,Z1383,Z1383⟩,⟨(R u109 Z2363 109),(R Z7537 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5507 u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1592,Z6466,Z1592,Z1592⟩,(R u113 Z2613 113),Z3601⟩,⟨⟨Z996,(R Z5757 u96 96),Z996,Z996⟩,⟨Z1955,Z6800,Z1955,Z1955⟩,Z2785,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1149,(R (R Z5865 u112 112) u127 127),Z1149,Z1149⟩,⟨Z2201,(R Z7007 u94 94),Z2201,Z2201⟩,(R u90 Z2976 90),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5056 u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,(R Z5996 u94 94),Z1202,Z1202⟩,⟨(R u107 Z2236 107),(R Z7402 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z282 78),(R (R Z5398 u84 84) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1435 u26 26),Z6326,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2509 113),Z7619,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5577 u87 87) u112 112),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6564,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2676 u84 84),Z3718⟩,⟨⟨Z1077,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1077,Z1077⟩,⟨Z2017,(R Z6853 u94 94),Z2017,Z2017⟩,Z2844,(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5247 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1278 u26 26),Z6056,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2271 107),Z7430,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u72 Z382 72),(R Z5423 u87 87),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1523,Z6384,Z1523,Z1523⟩,⟨(R u49 Z2525 49),Z7665,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3467⟩,⟨⟨Z883,(R Z5668 u96 96),Z883,Z883⟩,⟨(R u107 Z1818 107),Z6660,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),Z3813⟩,⟨⟨Z1104,(R Z5808 u112 112),Z1104,Z1104⟩,⟨Z2055,Z6934,Z2055,Z2055⟩,(R u64 Z2860 64),(R Z4583 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5326 u84 84) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1348 90),Z6116,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2324 109),(R Z7492 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z5481,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1580,Z6430,Z1580,Z1580⟩,⟨(R u113 Z2557 113),(R Z7780 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩,⟨⟨Z982,(R (R Z5716 u96 96) u127 127),Z982,Z982⟩,⟨Z1886,Z6779,Z1886,Z1886⟩,Z2772,Z3868⟩,⟨⟨Z1128,(R Z5843 u112 112),Z1128,Z1128⟩,⟨(R Z2096 u112 112),(R Z6973 u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2893,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5373 u84 84) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z6188,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7552,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u43 Z519 43),(R Z5530 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),Z6480,(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127)⟩,Z2626,Z3620⟩,⟨⟨Z1000,(R (R Z5763 u96 96) u112 112),Z1000,Z1000⟩,⟨Z1964,(R Z6809 u94 94),Z1964,Z1964⟩,Z2796,(R (R Z4310 u84 84) u127 127)⟩,⟨⟨Z1153,Z5869,Z1153,Z1153⟩,⟨Z2205,(R Z7073 u94 94),Z2205,Z2205⟩,(R u90 Z2985 90),(R (R Z4950 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4992 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1158,Z5956,Z1158,Z1158⟩,⟨(R u43 Z2224 43),(R Z7138 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u65 Z232 65),(R (R Z5378 u84 84) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z6220,Z1410,Z1410⟩,⟨(R Z2457 u16 16),Z7574,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5542 u87 87) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u64 Z1629 64),Z6504,(R u64 Z1629 64),(R u64 Z1629 64)⟩,Z2652,Z3653⟩,⟨⟨Z1005,(R (R Z5769 u96 96) u112 112),Z1005,Z1005⟩,⟨Z1984,(R Z6820 u94 94),Z1984,Z1984⟩,Z2819,(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5203 u79 79) u84 84) u112 112),Z35,Z35⟩,⟨(R Z1222 u8 8),Z6016,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2242,Z7411,Z2242,Z2242⟩,(R Z3099 u128 128)⟩,⟨⟨(R u72 Z289 72),(R (R Z5408 u84 84) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1471,Z6340,Z1471,Z1471⟩,⟨(R u113 Z2514 113),Z7646,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3412⟩,⟨⟨(R Z747 u16 16),(R (R Z5583 u87 87) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1756,(R Z6588 u94 94),Z1756,Z1756⟩,Z2681,Z3758⟩,⟨⟨Z1093,(R (R Z5787 u96 96) u127 127),Z1093,Z1093⟩,⟨Z2032,Z6860,Z2032,Z2032⟩,(R u64 Z2849 64),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5267 u79 79) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1286 90),(R Z6068 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2312 45),(R Z7454 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5463 u127 127),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R (R Z1542 u14 14) u26 26),Z6404,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u49 Z2530 49),(R Z7737 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩,⟨⟨(R Z908 u26 26),(R Z5698 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1849,Z6696,Z1849,Z1849⟩,Z2756,Z3823⟩,⟨⟨Z1109,(R Z5818 u112 112),Z1109,Z1109⟩,⟨Z2066,Z6941,Z2066,Z2066⟩,Z2873,Z4596⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6132,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2330 45),(R Z7522 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z455,(R Z5498 u127 127),Z455,Z455⟩,⟨Z1585,Z6442,Z1585,Z1585⟩,⟨(R u49 Z2578 49),(R Z7788 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3560⟩,⟨⟨(R Z988 u87 87),(R Z5745 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),Z6786,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2777,Z3884⟩,⟨⟨Z1140,(R Z5854 u112 112),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6997,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2958,(R Z4702 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5017 u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1162,Z5972,Z1162,Z1162⟩,⟨(R u107 Z2228 107),Z7146,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z247,(R Z5382 u84 84),Z247,Z247⟩,⟨Z1419,Z6302,Z1419,Z1419⟩,⟨(R u49 Z2494 49),(R Z7599 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3321⟩,⟨⟨Z589,(R (R Z5549 u87 87) u96 96),Z589,Z589⟩,⟨Z1636,(R Z6536 u94 94),Z1636,Z1636⟩,Z2660,Z3680⟩,⟨⟨Z1009,(R (R Z5774 u96 96) u112 112),Z1009,Z1009⟩,⟨Z1990,(R Z6839 u94 94),Z1990,Z1990⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4384 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5217 u79 79) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1226 u8 8),Z6036,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u43 Z2246 43),Z7417,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3103 u128 128)⟩,⟨⟨Z300,(R Z5412 u84 84),Z300,Z300⟩,⟨Z1507,Z6356,Z1507,Z1507⟩,⟨(R u113 Z2518 113),(R Z7654 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z6608,Z1779,Z1779⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨Z1097,(R Z5791 u112 112),Z1097,Z1097⟩,⟨Z2047,Z6870,Z2047,Z2047⟩,Z2853,(R (R Z4572 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5276 u79 79) u96 96) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1335 90),Z6078,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 Z2316 109),(R Z7458 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3189⟩,⟨⟨(R u72 Z392 72),(R (R Z5468 u96 96) u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1573,(R Z6416 u94 94),Z1573,Z1573⟩,⟨(R u113 Z2550 113),(R Z7772 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3501⟩,⟨⟨Z936,(R Z5704 u127 127),Z936,Z936⟩,⟨Z1863,Z6725,Z1863,Z1863⟩,Z2762,Z3843⟩,⟨⟨Z1113,(R Z5830 u112 112),Z1113,Z1113⟩,⟨Z2078,Z6961,Z2078,Z2078⟩,Z2882,Z4628⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5361 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1361,Z6148,Z1361,Z1361⟩,⟨(R u109 Z2360 109),(R Z7534 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5502 u112 112) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1589,(R Z6458 u94 94),Z1589,Z1589⟩,⟨(R u113 Z2603 113),Z7798,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3585⟩,⟨⟨Z993,(R Z5753 u96 96),Z993,Z993⟩,⟨(R u109 Z1931 109),Z6794,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2782,(R (R Z4120 u76 76) u127 127)⟩,⟨⟨(R Z1145 u94 94),(R Z5862 u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2176,(R Z7004 u94 94),Z2176,Z2176⟩,(R Z2972 u26 26),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5049 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5984,Z1167,Z1167⟩,⟨(R u107 Z2233 107),(R Z7258 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3052⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5389 u84 84) u127 127),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1430,(R Z6314 u94 94),Z1430,Z1430⟩,⟨(R u113 Z2506 113),Z7605,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5558 u87 87) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6552,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2668,Z3691⟩,⟨⟨Z1065,(R (R Z5779 u96 96) u112 112),Z1065,Z1065⟩,⟨Z1994,(R Z6850 u94 94),Z1994,Z1994⟩,Z2841,(R Z4416 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z6050,Z1254,Z1254⟩,⟨(R u43 Z2251 43),Z7426,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5416 u84 84) u127 127),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1516 u94 94),Z6372,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2522,(R Z7658 u94 94),Z2522,Z2522⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5664 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z6624,Z1784,Z1784⟩,(R u113 Z2718 113),Z3800⟩,⟨⟨Z1101,(R Z5797 u112 112),Z1101,Z1101⟩,⟨Z2051,(R Z6908 u94 94),Z2051,Z2051⟩,(R u64 Z2857 64),(R Z4580 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5319 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1342 90),Z6092,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2321 109),Z7474,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5472 u96 96) u127 127),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1577,Z6424,Z1577,Z1577⟩,⟨(R u113 Z2554 113),(R Z7777 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3519⟩,⟨⟨Z959,(R Z5711 u96 96),Z959,Z959⟩,⟨Z1882,Z6742,Z1882,Z1882⟩,Z2769,Z3854⟩,⟨⟨Z1124,Z5835,Z1124,Z1124⟩,⟨Z2087,Z6966,Z2087,Z2087⟩,(R Z2890 u128 128),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5366 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1385,Z6180,Z1385,Z1385⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7540,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5508 u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6468,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R u113 Z2614 113),Z3602⟩,⟨⟨Z997,(R Z5758 u96 96),Z997,Z997⟩,⟨Z1956,Z6801,Z1956,Z1956⟩,Z2786,(R Z4240 u79 79)⟩,⟨⟨Z1150,(R Z5866 u112 112),Z1150,Z1150⟩,⟨Z2202,Z7012,Z2202,Z2202⟩,(R u90 Z2979 90),(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5194 u79 79) u84 84) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1206,Z6000,Z1206,Z1206⟩,⟨(R u107 Z2237 107),Z7403,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3092⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z5399 u84 84),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u90 Z1443 90),Z6328,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2510 113),Z7623,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5578 u87 87) u112 112),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1731,(R Z6572 u94 94),Z1731,Z1731⟩,(R Z2677 u84 84),Z3719⟩,⟨⟨Z1088,(R Z5783 u96 96),Z1088,Z1088⟩,⟨Z2018,(R Z6854 u94 94),Z2018,Z2018⟩,(R u64 Z2845 64),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5248 u79 79) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1279 u26 26),Z6060,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2276 107),(R Z7444 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u72 Z383 72),(R Z5444 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1528,Z6388,Z1528,Z1528⟩,⟨(R u49 Z2526 49),Z7673,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩,⟨⟨(R Z904 u26 26),(R Z5669 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1819 107),Z6664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2731,Z3814⟩,⟨⟨Z1105,(R Z5809 u112 112),Z1105,Z1105⟩,⟨Z2057,Z6936,Z2057,Z2057⟩,Z2867,(R Z4584 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5328 u84 84) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1349 90),Z6118,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2325 109),(R Z7503 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u72 Z402 72),Z5482,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1581,Z6432,Z1581,Z1581⟩,⟨(R u113 Z2558 113),(R Z7782 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5720 u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1887,Z6780,Z1887,Z1887⟩,Z2773,Z3875⟩,⟨⟨Z1131,(R (R Z5846 u112 112) u127 127),Z1131,Z1131⟩,⟨Z2102,Z6974,Z2102,Z2102⟩,(R u49 Z2902 49),Z4680⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5374 u84 84) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1397,Z6196,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7569 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u43 Z521 43),(R (R Z5531 u87 87) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),Z6484,(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127)⟩,Z2628,Z3632⟩,⟨⟨Z1001,(R Z5764 u96 96),Z1001,Z1001⟩,⟨Z1967,Z6810,Z1967,Z1967⟩,Z2797,(R Z4330 u96 96)⟩,⟨⟨Z1154,(R Z5870 u127 127),Z1154,Z1154⟩,⟨Z2206,(R Z7086 u94 94),Z2206,Z2206⟩,(R u90 Z2987 90),(R (R Z4956 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5012 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1159,Z5960,Z1159,Z1159⟩,⟨(R u43 Z2225 43),(R Z7139 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z237 65),(R (R Z5379 u84 84) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1411,Z6296,Z1411,Z1411⟩,⟨(R u49 Z2490 49),(R Z7588 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z5546 u87 87) u96 96) u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1630,Z6508,Z1630,Z1630⟩,Z2653,Z3654⟩,⟨⟨Z1006,(R Z5771 u96 96),Z1006,Z1006⟩,⟨Z1985,Z6823,Z1985,Z1985⟩,(R Z2834 u127 127),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5206 u79 79) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1223,Z6020,Z1223,Z1223⟩,⟨(R u43 Z2243 43),Z7413,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u78 Z290 78),(R (R Z5409 u84 84) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1475,Z6344,Z1475,Z1475⟩,⟨(R u113 Z2515 113),Z7648,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3415⟩,⟨⟨(R Z748 u16 16),(R Z5584 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R Z6592 u94 94),Z1771,Z1771⟩,(R u49 Z2682 49),Z3759⟩,⟨⟨(R Z1094 u87 87),(R (R Z5788 u96 96) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2043,Z6863,Z2043,Z2043⟩,Z2850,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5268 u79 79) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1287 90),Z6070,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 Z2313 109),(R Z7455 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5464 u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1544 u14 14) u26 26),Z6406,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2531 49),(R Z7738 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3496⟩,⟨⟨(R u90 Z926 90),(R Z5699 u112 112),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1850,Z6716,Z1850,Z1850⟩,Z2757,Z3825⟩,⟨⟨Z1110,Z5819,Z1110,Z1110⟩,⟨(R Z2072 u8 8),Z6942,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2876,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5338 u84 84) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6136 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2331 45),Z7525,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3268 64)⟩,⟨⟨Z459,(R Z5499 u112 112),Z459,Z459⟩,⟨Z1586,Z6444,Z1586,Z1586⟩,⟨(R u49 Z2579 49),(R Z7791 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩,⟨⟨Z990,(R (R Z5746 u112 112) u127 127),Z990,Z990⟩,⟨(R u109 Z1924 109),Z6787,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2778,Z3886⟩,⟨⟨(R Z1142 u94 94),(R Z5855 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7001 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2968 u26 26),(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5019 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,Z5976,Z1163,Z1163⟩,⟨(R u107 Z2229 107),(R Z7206 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5383 u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1420,Z6304,Z1420,Z1420⟩,⟨(R u49 Z2495 49),(R Z7600 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3322⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5550 u87 87) u96 96) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u64 Z1638 64),Z6540,(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2662,Z3682⟩,⟨⟨Z1044,(R Z5776 u96 96),Z1044,Z1044⟩,⟨Z1991,Z6842,Z1991,Z1991⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4402 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5221 u79 79) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1227 u8 8),Z6042,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2247 43),Z7418,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3104 u128 128)⟩,⟨⟨Z320,(R Z5413 u84 84),Z320,Z320⟩,⟨(R Z1513 u94 94),Z6360,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2519 113),(R Z7655 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5658 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z6612,Z1780,Z1780⟩,(R u113 Z2712 113),Z3794⟩,⟨⟨Z1098,Z5792,Z1098,Z1098⟩,⟨Z2048,Z6871,Z2048,Z2048⟩,(R u64 Z2854 64),(R Z4574 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5303 u79 79) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1336 90),Z6080,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 Z2317 109),Z7462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3201⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5469 u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1574,Z6418,Z1574,Z1574⟩,⟨(R u113 Z2551 113),(R Z7773 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩,⟨⟨Z941,(R Z5706 u127 127),Z941,Z941⟩,⟨Z1875,Z6735,Z1875,Z1875⟩,Z2763,Z3845⟩,⟨⟨Z1114,(R (R Z5831 u112 112) u127 127),Z1114,Z1114⟩,⟨(R u72 Z2079 72),(R Z6962 u94 94),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2885,(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5362 u84 84) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1362,Z6152,Z1362,Z1362⟩,⟨(R u109 Z2361 109),(R Z7535 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z483 u26 26),Z5504,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1590,(R Z6460 u94 94),Z1590,Z1590⟩,⟨(R u113 Z2604 113),Z7803,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3598⟩,⟨⟨Z994,(R Z5754 u96 96),Z994,Z994⟩,⟨Z1939,(R Z6797 u94 94),Z1939,Z1939⟩,Z2783,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R Z1146 u94 94),(R Z5863 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2177,(R Z7005 u94 94),Z2177,Z2177⟩,Z2973,(R Z4718 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5050 u76 76) u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1168,Z5988,Z1168,Z1168⟩,⟨(R u107 Z2234 107),(R Z7261 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z5395 u84 84),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1433,(R Z6316 u94 94),Z1433,Z1433⟩,⟨(R u113 Z2507 113),Z7606,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5570 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6556,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2671,Z3694⟩,⟨⟨Z1067,(R (R Z5780 u96 96) u112 112),Z1067,Z1067⟩,⟨Z1995,(R Z6851 u94 94),Z1995,Z1995⟩,(R u64 Z2842 64),(R (R Z4418 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5233 u79 79) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1275 u26 26),Z6052,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2252 43),Z7428,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u72 Z380 72),(R (R Z5417 u84 84) u127 127),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1517 u94 94),Z6376,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2523 49),Z7660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5666 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z6640,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),Z3810⟩,⟨⟨Z1102,Z5798,Z1102,Z1102⟩,⟨Z2052,Z6932,Z2052,Z2052⟩,(R u64 Z2858 64),(R Z4581 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5322 u84 84) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1343 90),Z6096,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2322 109),Z7479,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5476 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1578,Z6426,Z1578,Z1578⟩,⟨(R u113 Z2555 113),(R Z7778 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3521⟩,⟨⟨Z960,(R (R Z5712 u96 96) u112 112),Z960,Z960⟩,⟨Z1884,Z6745,Z1884,Z1884⟩,Z2770,Z3861⟩,⟨⟨Z1125,(R Z5836 u127 127),Z1125,Z1125⟩,⟨(R u72 Z2091 72),Z6967,(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R Z2891 u128 128),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5368 u84 84) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7541,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u78 Z503 78),(R Z5521 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z6472,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R u113 Z2616 113),Z3604⟩,⟨⟨Z998,(R Z5759 u96 96),Z998,Z998⟩,⟨Z1959,Z6802,Z1959,Z1959⟩,Z2787,(R (R Z4252 u79 79) u127 127)⟩,⟨⟨Z1151,(R (R Z5867 u112 112) u127 127),Z1151,Z1151⟩,⟨Z2203,Z7023,Z2203,Z2203⟩,Z2983,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5196 u79 79) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1212,Z6006,Z1212,Z1212⟩,⟨(R u107 Z2238 107),Z7405,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3093⟩,⟨⟨(R u72 Z285 72),(R (R Z5402 u84 84) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1466,Z6330,Z1466,Z1466⟩,⟨(R u113 Z2511 113),(R Z7643 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3376⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5579 u87 87) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1742,(R Z6576 u94 94),Z1742,Z1742⟩,(R Z2678 u84 84),Z3733⟩,⟨⟨(R Z1089 u87 87),(R Z5784 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2020,Z6856,Z2020,Z2020⟩,Z2846,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5253 u79 79) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1281 90),Z6062,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 Z2299 45),Z7447,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5449 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1534,Z6392,Z1534,Z1534⟩,⟨(R u49 Z2527 49),(R Z7734 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩,⟨⟨(R Z905 u26 26),(R Z5670 u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1827 107),Z6676,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2734,Z3816⟩,⟨⟨Z1106,(R (R Z5810 u112 112) u127 127),Z1106,Z1106⟩,⟨Z2060,(R Z6937 u94 94),Z2060,Z2060⟩,Z2869,(R (R Z4586 u96 96) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5329 u84 84) u87 87),Z139,Z139⟩,⟨(R u90 Z1353 90),Z6120,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2326 109),Z7504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩,⟨⟨Z406,Z5486,Z406,Z406⟩,⟨Z1582,Z6434,Z1582,Z1582⟩,⟨Z2575,(R Z7783 u94 94),Z2575,Z2575⟩,Z3553⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5724 u127 127),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1888,Z6781,Z1888,Z1888⟩,Z2774,Z3881⟩,⟨⟨Z1133,Z5848,Z1133,Z1133⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6976,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113),(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5375 u84 84) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1407,Z6204,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7570,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5532 u87 87) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z6488,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,Z2648,Z3635⟩,⟨⟨Z1002,(R Z5765 u96 96),Z1002,Z1002⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,Z2807,(R Z4332 u96 96)⟩,⟨⟨Z1155,(R Z5871 u127 127),Z1155,Z1155⟩,⟨(R u43 Z2212 43),(R Z7098 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u90 Z2988 90),(R Z4960 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5015 u76 76) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,Z5964,Z1160,Z1160⟩,⟨(R u107 Z2226 107),(R Z7140 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z239 65),(R (R Z5380 u84 84) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z6298,Z1412,Z1412⟩,⟨(R u49 Z2491 49),(R Z7597 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3318⟩,⟨⟨Z579,(R (R Z5547 u87 87) u96 96),Z579,Z579⟩,⟨(R u64 Z1632 64),Z6516,(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2654,Z3671⟩,⟨⟨Z1007,(R Z5772 u96 96),Z1007,Z1007⟩,⟨Z1986,Z6824,Z1986,Z1986⟩,(R (R Z2835 u87 87) u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5207 u79 79) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1224 u8 8),Z6024,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u43 Z2244 43),(R Z7414 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u78 Z291 78),(R (R Z5410 u84 84) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1503,Z6350,Z1503,Z1503⟩,⟨(R u113 Z2516 113),(R Z7652 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3417⟩,⟨⟨(R Z749 u16 16),(R (R Z5585 u87 87) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R Z6596 u94 94),Z1772,Z1772⟩,(R u49 Z2688 49),Z3760⟩,⟨⟨Z1095,Z5789,Z1095,Z1095⟩,⟨Z2044,Z6865,Z2044,Z2044⟩,(R u64 Z2851 64),(R Z4564 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5272 u79 79) u96 96) u112 112),Z88,Z88⟩,⟨Z1293,Z6072,Z1293,Z1293⟩,⟨(R u109 Z2314 109),(R Z7456 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5465 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1545 u14 14) u26 26),Z6410,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u49 Z2532 49),(R Z7769 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩,⟨⟨(R u90 Z927 90),(R Z5700 u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1853,(R Z6722 u94 94),Z1853,Z1853⟩,Z2759,Z3830⟩,⟨⟨Z1111,(R Z5828 u112 112),Z1111,Z1111⟩,⟨(R Z2074 u8 8),(R Z6950 u94 94),(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2878,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5339 u84 84) u87 87) u127 127),Z165,Z165⟩,⟨(R (R u90 Z1359 90) u94 94),Z6140,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 Z2334 45),(R Z7532 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3269 64)⟩,⟨⟨Z463,(R Z5500 u112 112),Z463,Z463⟩,⟨Z1587,Z6452,Z1587,Z1587⟩,⟨(R u49 Z2588 49),(R Z7792 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩,⟨⟨Z991,(R Z5749 u127 127),Z991,Z991⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2780,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R Z1143 u94 94),(R (R Z5856 u112 112) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2155,(R Z7002 u94 94),Z2155,Z2155⟩,(R Z2970 u26 26),(R (R Z4706 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5020 u76 76) u96 96) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,Z5978,Z1164,Z1164⟩,⟨(R u107 Z2230 107),(R Z7229 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5385 u84 84) u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1421,Z6308,Z1421,Z1421⟩,⟨(R u49 Z2496 49),(R Z7601 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3324⟩,⟨⟨(R u45 Z634 45),(R Z5552 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u64 Z1640 64),Z6544,(R u64 Z1640 64),(R u64 Z1640 64)⟩,Z2665,Z3683⟩,⟨⟨Z1063,(R Z5777 u96 96),Z1063,Z1063⟩,⟨Z1992,(R Z6848 u94 94),Z1992,Z1992⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4404 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5223 u79 79) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1243 72),Z6044,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u43 Z2248 43),Z7419,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u72 Z330 72),(R (R Z5414 u84 84) u127 127),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1514 u94 94),Z6364,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2520 113),(R Z7656 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5662 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z6616,Z1781,Z1781⟩,(R u113 Z2713 113),Z3795⟩,⟨⟨Z1099,Z5794,Z1099,Z1099⟩,⟨Z2049,Z6872,Z2049,Z2049⟩,(R u64 Z2855 64),(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5313 u84 84) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1337 90),Z6084,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 Z2319 109),Z7463,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5470 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1575,Z6420,Z1575,Z1575⟩,⟨(R u113 Z2552 113),(R Z7774 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨Z957,(R Z5707 u127 127),Z957,Z957⟩,⟨Z1876,(R Z6739 u94 94),Z1876,Z1876⟩,Z2764,Z3847⟩,⟨⟨Z1115,Z5833,Z1115,Z1115⟩,⟨Z2081,Z6963,Z2081,Z2081⟩,(R Z2887 u128 128),Z4636⟩⟩,⟨⟨⟨Z194,(R (R Z5363 u84 84) u96 96),Z194,Z194⟩,⟨Z1365,Z6156,Z1365,Z1365⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7536 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5505 u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1591,Z6464,Z1591,Z1591⟩,⟨(R u113 Z2605 113),Z7805,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3599⟩,⟨⟨Z995,(R (R Z5756 u96 96) u112 112),Z995,Z995⟩,⟨Z1943,Z6798,Z1943,Z1943⟩,Z2784,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨(R Z1147 u94 94),(R Z5864 u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2178,(R Z7006 u94 94),Z2178,Z2178⟩,Z2975,(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5053 u76 76) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z5992,Z1201,Z1201⟩,⟨(R u107 Z2235 107),Z7399,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3067⟩,⟨⟨(R u72 Z276 72),(R (R Z5396 u84 84) u127 127),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1434 u26 26),Z6320,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2508 113),Z7608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩,⟨⟨(R u109 Z664 109),(R Z5575 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6560,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2675,Z3708⟩,⟨⟨Z1076,(R (R Z5781 u96 96) u112 112),Z1076,Z1076⟩,⟨Z2006,(R Z6852 u94 94),Z2006,Z2006⟩,Z2843,(R (R Z4420 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5234 u79 79) u87 87) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1276 u26 26),Z6054,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2270 107),Z7429,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5421 u87 87) u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1521,Z6380,Z1521,Z1521⟩,⟨(R u49 Z2524 49),Z7661,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5667 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z6648,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2725 113),Z3811⟩,⟨⟨Z1103,(R Z5807 u112 112),Z1103,Z1103⟩,⟨Z2054,Z6933,Z2054,Z2054⟩,Z2859,(R Z4582 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5323 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1347 90),Z6112,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2323 109),Z7489,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u72 Z398 72),(R Z5480 u127 127),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1579,Z6428,Z1579,Z1579⟩,⟨(R u113 Z2556 113),(R Z7779 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩,⟨⟨Z962,(R Z5714 u96 96),Z962,Z962⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,Z2771,Z3866⟩,⟨⟨Z1127,(R Z5837 u127 127),Z1127,Z1127⟩,⟨(R u72 Z2094 72),Z6972,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z2892 u128 128),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5372 u84 84) u127 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1391,Z6184,Z1391,Z1391⟩,⟨Z2382,Z7544,Z2382,Z2382⟩,(R u64 Z3278 64)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5522 u87 87) u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R Z1621 u79 79) u96 96) u127 127),Z6476,(R (R (R Z1621 u79 79) u96 96) u127 127),(R (R (R Z1621 u79 79) u96 96) u127 127)⟩,(R u113 Z2617 113),Z3613⟩,⟨⟨Z999,(R (R Z5760 u96 96) u127 127),Z999,Z999⟩,⟨Z1962,Z6806,Z1962,Z1962⟩,Z2795,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨Z1152,(R (R Z5868 u112 112) u127 127),Z1152,Z1152⟩,⟨Z2204,Z7027,Z2204,Z2204⟩,Z2984,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5197 u79 79) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1216,Z6008,Z1216,Z1216⟩,⟨(R u107 Z2240 107),Z7406,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3094⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5404 u84 84),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1467,Z6332,Z1467,Z1467⟩,⟨(R u113 Z2512 113),Z7644,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3378⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z5580 u87 87) u112 112) u127 127),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1754,(R Z6584 u94 94),Z1754,Z1754⟩,(R Z2679 u84 84),Z3735⟩,⟨⟨(R Z1090 u87 87),(R (R Z5785 u96 96) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2021,Z6857,Z2021,Z2021⟩,Z2847,Z4544⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5257 u79 79) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1283 90),Z6064,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2310 45),Z7449,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨(R u72 Z385 72),(R Z5453 u127 127),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6396,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2528 49),(R Z7735 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩,⟨⟨Z906,(R (R Z5671 u96 96) u127 127),Z906,Z906⟩,⟨(R u107 Z1828 107),Z6684,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2748,Z3817⟩,⟨⟨Z1107,(R Z5815 u127 127),Z1107,Z1107⟩,⟨Z2061,Z6938,Z2061,Z2061⟩,Z2870,(R (R Z4588 u96 96) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5330 u84 84) u87 87) u96 96),Z141,Z141⟩,⟨(R (R u90 Z1354 90) u94 94),Z6124,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 Z2327 109),Z7506,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u1 Z414 1),(R Z5487 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1583,Z6438,Z1583,Z1583⟩,⟨(R u49 Z2576 49),(R Z7784 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3555⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5743 u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1889,(R Z6784 u94 94),Z1889,Z1889⟩,Z2775,Z3882⟩,⟨⟨Z1134,(R Z5852 u127 127),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6978,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5376 u84 84) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z6208,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7572,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5537 u87 87) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1626,Z6496,Z1626,Z1626⟩,Z2650,Z3637⟩,⟨⟨Z1003,(R Z5766 u96 96),Z1003,Z1003⟩,⟨Z1981,Z6812,Z1981,Z1981⟩,Z2810,Z4338⟩,⟨⟨Z1156,(R Z5872 u127 127),Z1156,Z1156⟩,⟨(R u43 Z2216 43),(R Z7109 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2989,(R (R Z4961 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20968 ok20968)
