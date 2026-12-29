import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28653 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 211285) (lf 5637) (lf 5637)) (node (lf 10280713976038404) (lf 6414433812757528) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5840188786643076100) (lf 8951010109725742) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124647) (lf 12938356202504) (lf 124647) (lf 124647))) (node (node (lf 27022144137) (lf 11222520970264) (lf 27022144137) (lf 27022144137)) (node (lf 10492233332311050) (lf 17475181279256) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5984585725245949964) (lf 17066890424374) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248619) (lf 12942115361804) (lf 62248619) (lf 62248619))) (node (node (lf 9575653213215752) (lf 13425310200886) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16378903745702) (lf 7893277768440862) (lf 16378903745702) (lf 16378903745702)) (node (lf 108227) (lf 34146942036) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 16789874468902) (lf 64874167) (lf 64874167))) (node (node (lf 9857679021583368) (lf 12388846811152) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5588619561984091174) (lf 8738116363905064) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42571) (lf 58554528) (lf 42571) (lf 42571)) (node (lf 210195) (lf 16377544473638) (lf 210195) (lf 210195)))) (node (node (node (lf 99987) (lf 221531) (lf 99987) (lf 99987)) (node (lf 24607806119) (lf 8948395816800280) (lf 24607806119) (lf 24607806119)) (node (lf 60658375) (lf 12531136490548) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 6203875186985992) (lf 30722597) (lf 30722597))) (node (node (lf 44898955) (lf 26221245468) (lf 44898955) (lf 44898955)) (node (lf 62218917) (lf 14179586563100) (lf 62218917) (lf 62218917)) (node (lf 14919441995) (lf 33334816826) (lf 14919441995) (lf 14919441995)) (node (lf 17074789935) (lf 16789064443918) (lf 17074789935) (lf 17074789935))) (node (node (lf 28097979017) (lf 48842298) (lf 28097979017) (lf 28097979017)) (node (lf 91699) (lf 24469072926) (lf 91699) (lf 91699)) (node (lf 45651) (lf 15347295998984) (lf 45651) (lf 45651)) (node (lf 33484826856) (lf 16386415975528) (lf 33484826856) (lf 33484826856))) (node (node (lf 15481371) (lf 7189176125509648) (lf 15481371) (lf 15481371)) (node (lf 16255315497) (lf 12804403786792) (lf 16255315497) (lf 16255315497)) (node (lf 128715) (lf 29979923498) (lf 128715) (lf 128715)) (node (lf 218399) (lf 25279623218) (lf 218399) (lf 218399)))) (node (node (node (lf 51714693) (lf 209263) (lf 51714693) (lf 51714693)) (node (lf 7663276583) (lf 7893826718952472) (lf 7663276583) (lf 7663276583)) (node (lf 31327621831) (lf 8951423231895604) (lf 31327621831) (lf 31327621831)) (node (lf 29150759) (lf 18269892616) (lf 29150759) (lf 29150759))) (node (node (lf 10611335695) (lf 42810398) (lf 10611335695) (lf 10611335695)) (node (lf 8468586027) (lf 24997032988) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252630158) (lf 52492360) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349875) (lf 16239310198804) (lf 64349875) (lf 64349875))) (node (node (lf 28635900563) (lf 55617571) (lf 28635900563) (lf 28635900563)) (node (lf 7664330277) (lf 27690310686) (lf 7664330277) (lf 7664330277)) (node (lf 108183) (lf 15346760174604) (lf 108183) (lf 108183)) (node (lf 32828013) (lf 12254093272100) (lf 32828013) (lf 32828013))) (node (node (lf 10069198377858070) (lf 24465402896) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 12944407090330) (lf 8951421621282856) (lf 12944407090330) (lf 12944407090330)) (node (lf 59095757) (lf 23912545330) (lf 59095757) (lf 59095757)) (node (lf 201009) (lf 31972686904) (lf 201009) (lf 201009)))) (node (node (node (lf 52252295) (lf 215423) (lf 52252295) (lf 52252295)) (node (lf 23800925861) (lf 27688737816) (lf 23800925861) (lf 23800925861)) (node (lf 20748875) (lf 27428165686) (lf 20748875) (lf 20748875)) (node (lf 31333388969) (lf 8599298724896776) (lf 31333388969) (lf 31333388969))) (node (node (lf 7259959083474570) (lf 15419380908078) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914706983) (lf 63516) (lf 14914706983) (lf 14914706983)) (node (lf 30253883081) (lf 8953900354302028) (lf 30253883081) (lf 30253883081)) (node (lf 33484548789) (lf 25271758868) (lf 33484548789) (lf 33484548789))) (node (node (lf 41759383) (lf 83580) (lf 41759383) (lf 41759383)) (node (lf 32930883237) (lf 17475986585630) (lf 32930883237) (lf 32930883237)) (node (lf 31765065) (lf 28369296398) (lf 31765065) (lf 31765065)) (node (lf 32830049) (lf 8177090014781476) (lf 32830049) (lf 32830049))) (node (node (lf 42283665) (lf 8740312165951504) (lf 42283665) (lf 42283665)) (node (lf 17062194735) (lf 6556823522405422) (lf 17062194735) (lf 17062194735)) (node (lf 7931769028452512) (lf 32002333758) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 222127) (lf 16799277049964) (lf 222127) (lf 222127))))) (node (node (node (node (lf 71301) (lf 218453) (lf 71301) (lf 71301)) (node (lf 44386949) (lf 21246262296) (lf 44386949) (lf 44386949)) (node (lf 30791799493) (lf 14591915501614) (lf 30791799493) (lf 30791799493)) (node (lf 120515) (lf 21510516744) (lf 120515) (lf 120515))) (node (node (lf 7048439726935172) (lf 13425302336536) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 49108619) (lf 41434140) (lf 49108619) (lf 49108619)) (node (lf 31863445189) (lf 27429214266) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 13487825776652) (lf 65918635) (lf 65918635))) (node (node (lf 23794622093) (lf 15417633194038) (lf 23794622093) (lf 23794622093)) (node (lf 6589010449) (lf 8948808938970142) (lf 6589010449) (lf 6589010449)) (node (lf 15725791765) (lf 34150087776) (lf 15725791765) (lf 15725791765)) (node (lf 8953906156129462) (lf 25279676466) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 21649238665) (lf 37763088) (lf 21649238665) (lf 21649238665)) (node (lf 5588619561848556566) (lf 7190141419416616) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 6237280849675981850) (lf 29973576740) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 214297) (lf 25277529130) (lf 214297) (lf 214297)))) (node (node (node (lf 9703941) (lf 215393) (lf 9703941) (lf 9703941)) (node (lf 31052357287) (lf 23393754136) (lf 31052357287) (lf 31052357287)) (node (lf 8106588688450694) (lf 26890768436) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196997) (lf 11425703021576) (lf 61196997) (lf 61196997))) (node (node (lf 72205) (lf 28505319452) (lf 72205) (lf 72205)) (node (lf 49629837) (lf 17478134029340) (lf 49629837) (lf 49629837)) (node (lf 6020685853485732934) (lf 8953897938382906) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293551) (lf 12942921195534) (lf 34288293551) (lf 34288293551))) (node (node (lf 13380115) (lf 17480968371258) (lf 13380115) (lf 13380115)) (node (lf 25146780339) (lf 7471889933956126) (lf 25146780339) (lf 25146780339)) (node (lf 45591) (lf 29966233608) (lf 45591) (lf 45591)) (node (lf 33484296408) (lf 6274247689784356) (lf 33484296408) (lf 33484296408))) (node (node (lf 49102491) (lf 22586347536) (lf 49102491) (lf 49102491)) (node (lf 16255314457) (lf 8739490753450024) (lf 16255314457) (lf 16255314457)) (node (lf 113245) (lf 15972893773866) (lf 113245) (lf 113245)) (node (lf 202021) (lf 25279626290) (lf 202021) (lf 202021)))) (node (node (node (lf 6907426824589445) (lf 213369) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14107824679) (lf 7894101596861464) (lf 14107824679) (lf 14107824679)) (node (lf 31329718981) (lf 8952247865622580) (lf 31329718981) (lf 31329718981)) (node (lf 61197991) (lf 16785836371976) (lf 61197991) (lf 61197991))) (node (node (lf 27821153931) (lf 17480961031198) (lf 27821153931) (lf 27821153931)) (node (lf 6589009423) (lf 53516316) (lf 6589009423) (lf 6589009423)) (node (lf 13040393805) (lf 17481623730248) (lf 13040393805) (lf 13040393805)) (node (lf 125557) (lf 11289873106964) (lf 125557) (lf 125557))) (node (node (lf 12389946041476) (lf 28505339988) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717393957) (lf 7895889108576286) (lf 15717393957) (lf 15717393957)) (node (lf 126663) (lf 18812271628) (lf 126663) (lf 126663)) (node (lf 33353279) (lf 8597240898675748) (lf 33353279) (lf 33353279))) (node (node (lf 21650812559) (lf 7190413076100112) (lf 21650812559) (lf 21650812559)) (node (lf 8809037429298330) (lf 8952246255009832) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 48719) (lf 29985120312) (lf 48719) (lf 48719)) (node (lf 214325) (lf 31187849278) (lf 214325) (lf 214325)))) (node (node (node (lf 3359904261) (lf 13420736819216) (lf 3359904261) (lf 3359904261)) (node (lf 31319216807) (lf 28494047256) (lf 31319216807) (lf 31319216807)) (node (lf 54367883) (lf 7895892329801782) (lf 54367883) (lf 54367883)) (node (lf 33481396905) (lf 7328538688497676) (lf 33481396905) (lf 33481396905))) (node (node (lf 2285640201) (lf 26218133550) (lf 2285640201) (lf 2285640201)) (node (lf 5444222897855679502) (lf 6344753068134430) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 30253882001) (lf 14596210468942) (lf 30253882001) (lf 30253882001)) (node (lf 17075377121460) (lf 16792824113172) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 48049811) (lf 33328789624) (lf 48049811) (lf 48049811)) (node (lf 32932981397) (lf 7259960408300584) (lf 32932981397) (lf 32932981397)) (node (lf 56994505) (lf 15352397864974) (lf 56994505) (lf 56994505)) (node (lf 206083) (lf 7330466323521574) (lf 206083) (lf 206083))) (node (node (lf 15414813339792) (lf 37812240) (lf 15414813339792) (lf 15414813339792)) (node (lf 49373344) (lf 12530331184174) (lf 49373344) (lf 49373344)) (node (lf 52837) (lf 16798749354088) (lf 52837) (lf 52837)) (lf 209221)))) (node (node (node (node (lf 71303) (lf 214359) (lf 71303) (lf 71303)) (node (lf 60115589) (lf 6344752262828056) (lf 60115589) (lf 60115589)) (node (lf 8036632798268098) (lf 8952247060316206) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117349) (lf 5851894024521736) (lf 117349) (lf 117349))) (node (node (lf 3938827) (lf 15415080173592) (lf 3938827) (lf 3938827)) (node (lf 49636011) (lf 11979749609500) (lf 49636011) (lf 49636011)) (node (lf 31863442061) (lf 27697650746) (lf 31863442061) (lf 31863442061)) (node (lf 25028547102796) (lf 14318920835084) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 28089589385) (lf 47744566) (lf 28089589385) (lf 28089589385)) (node (lf 40815054864) (lf 7893690085304350) (lf 40815054864) (lf 40815054864)) (node (lf 6128983214008076308) (lf 65075320) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 31779433) (lf 32791128120) (lf 31779433) (lf 31779433))) (node (node (lf 14864921996436) (lf 6414432739015696) (lf 14864921996436) (lf 14864921996436)) (node (lf 33065624726) (lf 8738253802859560) (lf 33065624726) (lf 33065624726)) (node (lf 128733) (lf 29979921446) (lf 128733) (lf 128733)) (node (lf 215325) (lf 16380513016874) (lf 215325) (lf 215325)))) (node (node (node (lf 9710085) (lf 209257) (lf 9710085) (lf 9710085)) (node (lf 8104385361822854) (lf 7190001832978456) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 10890807817) (lf 27427641396) (lf 10890807817) (lf 10890807817)) (node (lf 62245541) (lf 7330049980126216) (lf 62245541) (lf 62245541))) (node (node (lf 9434636550935556) (lf 99868) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 12942928595084) (lf 17478939338780) (lf 12942928595084) (lf 12942928595084)) (node (lf 32132931275) (lf 7895482428857416) (lf 32132931275) (lf 32132931275)) (node (lf 17486886587598) (lf 14318921359374) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 47000211) (lf 14595952257100) (lf 47000211) (lf 47000211)) (node (lf 32664022707) (lf 12803061609502) (lf 32664022707) (lf 32664022707)) (node (lf 60951) (lf 15352396292104) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 7329778860313636) (lf 33355323) (lf 33355323))) (node (node (lf 19520230533132) (lf 6415532250651664) (lf 19520230533132) (lf 19520230533132)) (node (lf 8471209515) (lf 8950871865464872) (lf 8471209515) (lf 8471209515)) (node (lf 25475613) (lf 12255710962736) (lf 25475613) (lf 25475613)) (node (lf 200999) (lf 16791473519666) (lf 200999) (lf 200999)))) (node (node (node (lf 10231303) (lf 211325) (lf 10231303) (lf 10231303)) (node (lf 14105727525) (lf 8949632767390744) (lf 14105727525) (lf 14105727525)) (node (lf 31327621769) (lf 17066621988916) (lf 31327621769) (lf 31327621769)) (node (lf 64868007) (lf 16243065149448) (lf 64868007) (lf 64868007))) (node (node (lf 23529856651) (lf 15419379335208) (lf 23529856651) (lf 23529856651)) (node (lf 14911036943) (lf 54041628) (lf 14911036943) (lf 14911036943)) (node (lf 13040393745) (lf 8740320219015244) (lf 13040393745) (lf 13040393745)) (node (lf 16807938613) (lf 8596688995374100) (lf 16807938613) (lf 16807938613))) (node (node (lf 14592728181380) (lf 17072526508067) (lf 14592728181380) (lf 14592728181380)) (node (lf 15718443541) (lf 30106239006) (lf 15718443541) (lf 15718443541)) (node (lf 111193) (lf 15972885909516) (lf 111193) (lf 111193)) (node (lf 17557085609182) (lf 16789594468388) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 15277240429710) (lf 7472850127589392) (lf 15277240429710) (lf 15277240429710)) (node (lf 96949) (lf 17065011376168) (lf 96949) (lf 96949)) (node (lf 114383) (lf 28371417156) (lf 114383) (lf 114383)) (node (lf 214327) (lf 14320007159876) (lf 214327) (lf 214327)))) (node (node (node (lf 9808654857) (lf 13425300239376) (lf 9808654857) (lf 9808654857)) (node (lf 31319216777) (lf 8741137873420312) (lf 31319216777) (lf 31319216777)) (node (lf 14649955909) (lf 8951423500331062) (lf 14649955909) (lf 14649955909)) (node (lf 17073763356840) (lf 13490529011724) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 10876100105) (lf 14594748753972) (lf 10876100105) (lf 10876100105)) (node (lf 23802498703) (lf 7259546749259806) (lf 23802498703) (lf 23802498703)) (node (lf 14390073069712) (lf 34145369166) (lf 14390073069712) (lf 14390073069712)) (node (lf 33354359) (lf 8600949602963476) (lf 33354359) (lf 33354359))) (node (node (lf 6414433838244998) (lf 7188076613873680) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16792832795796) (lf 11979770059816) (lf 16792832795796) (lf 16792832795796)) (node (lf 65389273) (lf 15347299144724) (lf 65389273) (lf 65389273)) (node (lf 206089) (lf 22296424486) (lf 206089) (lf 206089))) (node (node (lf 26147) (lf 17474107537424) (lf 26147) (lf 26147)) (node (lf 90272) (lf 8738529486074926) (lf 90272) (lf 90272)) (node (lf 58983) (lf 5779876012365832) (lf 58983) (lf 58983)) (lf 211277)))) (node (node (node (node (lf 75403) (lf 210267) (lf 75403) (lf 75403)) (node (lf 5298136284355380230) (lf 7470652178059288) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632797480068) (lf 17065816682542) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30726757) (lf 12941309003784) (lf 30726757) (lf 30726757))) (node (node (lf 11286027) (lf 26212366360) (lf 11286027) (lf 11286027)) (node (lf 44911245) (lf 44060700) (lf 44911245) (lf 44911245)) (node (lf 8318658068976780) (lf 30113579066) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 31871060172) (lf 8599299261767692) (lf 31871060172) (lf 31871060172))) (node (node (lf 28089588361) (lf 13770116599866) (lf 28089588361) (lf 28089588361)) (node (lf 90793) (lf 8949221255833630) (lf 90793) (lf 90793)) (node (lf 7755433910044820) (lf 15343269451784) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6777679273082794040) (lf 31993184366) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 79387) (lf 8947707548285968) (lf 79387) (lf 79387)) (node (lf 7664855593) (lf 7471891276133416) (lf 7664855593) (lf 7664855593)) (node (lf 114331) (lf 15972892725286) (lf 114331) (lf 114331)) (node (lf 210207) (lf 14317294481456) (lf 210207) (lf 210207)))) (node (node (node (lf 43324037) (lf 209261) (lf 43324037) (lf 43324037)) (node (lf 6587436581) (lf 8738114216421400) (lf 6587436581) (lf 6587436581)) (node (lf 5912387393181747208) (lf 27696077876) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 118375) (lf 8174887233413128) (lf 118375) (lf 118375))) (node (node (lf 53813901) (lf 13770109259806) (lf 53813901) (lf 53813901)) (node (lf 16243074091148) (lf 17066889341980) (lf 16243074091148) (lf 16243074091148)) (node (lf 32132402831) (lf 8740319682144328) (lf 32132402831) (lf 32132402831)) (node (lf 17486885526702) (lf 16374323248142) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 11416121877) (lf 27431598156) (lf 11416121877) (lf 11416121877)) (node (lf 8527149196461202) (lf 27421874206) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126681) (lf 15343538936844) (lf 126681) (lf 126681)) (node (lf 65922747) (lf 12116654317604) (lf 65922747) (lf 65922747))) (node (node (lf 9998687764228108) (lf 8948807059921936) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11056284544029722) (lf 8951009304419368) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 32815693) (lf 29976722480) (lf 32815693) (lf 32815693)) (node (lf 203051) (lf 31187849272) (lf 203051) (lf 203051)))) (node (node (node (lf 39657095) (lf 221565) (lf 39657095) (lf 39657095)) (node (lf 7663276553) (lf 27420301336) (lf 7663276553) (lf 7663276553)) (node (lf 8177644761352328) (lf 25012237366) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408839208) (lf 7331836686534664) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27829026447) (lf 26216560680) (lf 27829026447) (lf 27829026447)) (node (lf 8468059663) (lf 17070915889180) (lf 8468059663) (lf 8468059663)) (node (lf 13040390673) (lf 33339535436) (lf 13040390673) (lf 13040390673)) (node (lf 33484564149) (lf 12251945788436) (lf 33484564149) (lf 33484564149))) (node (node (lf 6565383) (lf 30107564128) (lf 6565383) (lf 6565383)) (node (lf 25414690469) (lf 33327476766) (lf 25414690469) (lf 25414690469)) (node (lf 23374361) (lf 15346760698894) (lf 23374361) (lf 23374361)) (node (lf 17557085609182) (lf 16243072489508) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 30241275545) (lf 8950868644239376) (lf 30241275545) (lf 30241275545)) (node (lf 8471207455) (lf 24204830766) (lf 8471207455) (lf 8471207455)) (node (lf 12391577405141072) (lf 31733938284) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 212283) (lf 16795518953552) (lf 212283) (lf 212283)))) (node (node (node (lf 20573393541) (lf 51191824) (lf 20573393541) (lf 20573393541)) (node (lf 15966585309320) (lf 39909400) (lf 15966585309320) (lf 15966585309320)) (node (lf 14651005453) (lf 8952248134058038) (lf 14651005453) (lf 14651005453)) (node (lf 28628523) (lf 16789063919628) (lf 28628523) (lf 28628523))) (node (node (lf 10884489737) (lf 17066632212532) (lf 10884489737) (lf 10884489737)) (node (lf 32123999911) (lf 8737290388000798) (lf 32123999911) (lf 32123999911)) (node (lf 43603) (lf 8741145926484052) (lf 43603) (lf 43603)) (node (lf 66974455) (lf 22322114598) (lf 66974455) (lf 66974455))) (node (node (lf 9855475836790792) (lf 10464720334864) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7664854567) (lf 7190003980462120) (lf 7664854567) (lf 7664854567)) (node (lf 65385113) (lf 29975199786) (lf 65385113) (lf 65385113)) (node (lf 211217) (lf 14318927650854) (lf 211217) (lf 211217))) (node (node (lf 91811) (lf 20433614872) (lf 91811) (lf 91811)) (node (lf 102083) (lf 14042159683630) (lf 102083) (lf 102083)) (node (lf 124645) (lf 9638996613128) (lf 124645) (lf 124645)) (lf 213327))))) (node (node (node (node (node (lf 5639) (lf 212309) (lf 5639) (lf 5639)) (node (lf 5263726380768838660) (lf 7188490004479000) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5840189336398889988) (lf 7895891256059950) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118467) (lf 7328125834763272) (lf 118467) (lf 118467))) (node (node (lf 5921439234722948) (lf 13421544225816) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 10492234942923786) (lf 11566088993820) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5984586550283113484) (lf 17479207811126) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65920747) (lf 12942920671244) (lf 65920747) (lf 65920747))) (node (node (lf 9575653213214728) (lf 14044993460278) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 16378903745678) (lf 23395327006) (lf 16378903745678) (lf 16378903745678)) (node (lf 124627) (lf 17070916956244) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 22858985514) (lf 66973415) (lf 66973415))) (node (node (lf 9857679021582344) (lf 12526286288912) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5588619561984091158) (lf 12392086923304) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42523) (lf 31197053032) (lf 42523) (lf 42523)) (node (lf 198933) (lf 8177090283216934) (lf 198933) (lf 198933)))) (node (node (node (lf 6836920372497540) (lf 207763) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23532490375) (lf 6415533324393496) (lf 23532490375) (lf 23532490375)) (node (lf 52792967) (lf 25011713076) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 6274243931687944) (lf 26511909) (lf 26511909))) (node (node (lf 40705675) (lf 27423184924) (lf 40705675) (lf 40705675)) (node (lf 49635981) (lf 45636636) (lf 49635981) (lf 49635981)) (node (lf 10892383759) (lf 48822330) (lf 10892383759) (lf 10892383759)) (node (lf 12886153764588590) (lf 12941310576654) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 6203464102779016) (lf 51213370) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 7933291059) (lf 8738252460682270) (lf 7933291059) (lf 7933291059)) (node (lf 48729) (lf 15348101308424) (lf 48729) (lf 48729)) (node (lf 33484826840) (lf 16799269709932) (lf 33484826840) (lf 33484826840))) (node (node (lf 15482395) (lf 7259544870211600) (lf 15482395) (lf 15482395)) (node (lf 16255315481) (lf 8949634914874408) (lf 16255315481) (lf 16255315481)) (node (lf 104091) (lf 29975149610) (lf 104091) (lf 104091)) (node (lf 220447) (lf 23907037234) (lf 220447) (lf 220447)))) (node (node (node (lf 43330181) (lf 218023) (lf 43330181) (lf 43330181)) (node (lf 6587436553) (lf 24467500056) (lf 6587436553) (lf 6587436553)) (node (lf 31325523593) (lf 30112006196) (lf 31325523593) (lf 31325523593)) (node (lf 62771943) (lf 14311925772296) (lf 62771943) (lf 62771943))) (node (node (lf 10615529999) (lf 51199006) (lf 10615529999) (lf 10615529999)) (node (lf 6589011471) (lf 52465692) (lf 6589011471) (lf 6589011471)) (node (lf 8389164117101710) (lf 34143796296) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64874163) (lf 16789066016788) (lf 64874163) (lf 64874163))) (node (node (lf 28628560517) (lf 55658068) (lf 28628560517) (lf 28628560517)) (node (lf 7664330261) (lf 8739901728136222) (lf 7664330261) (lf 7664330261)) (node (lf 114375) (lf 29967282188) (lf 114375) (lf 114375)) (node (lf 13378667733375068) (lf 12943195399204) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 10069198377858062) (lf 8738250581634064) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17205151229098) (lf 30108860456) (lf 17205151229098) (lf 17205151229098)) (node (lf 58043085) (lf 29977246770) (lf 58043085) (lf 58043085)) (node (lf 203057) (lf 15970863194168) (lf 203057) (lf 203057)))) (node (node (node (lf 6977933276680327) (lf 217471) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 22726658697) (lf 8739900922829848) (lf 22726658697) (lf 22726658697)) (node (lf 20747787) (lf 14043233425462) (lf 20747787) (lf 20747787)) (node (lf 33481411273) (lf 11014211902476) (lf 33481411273) (lf 33481411273))) (node (node (lf 7259959083474566) (lf 45696558) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14910508559) (lf 66649116) (lf 14910508559) (lf 14910508559)) (node (lf 28105872017) (lf 17482160601164) (lf 28105872017) (lf 28105872017)) (node (lf 32943483573) (lf 14313536385044) (lf 32943483573) (lf 32943483573))) (node (node (lf 40185479) (lf 99964) (lf 40185479) (lf 40185479)) (node (lf 32930883221) (lf 6345166727175208) (lf 32930883221) (lf 32930883221)) (node (lf 23368217) (lf 29979909134) (lf 23368217) (lf 23368217)) (node (lf 199555) (lf 12942122177574) (lf 199555) (lf 199555))) (node (node (lf 30241272465) (lf 30102568976) (lf 30241272465) (lf 30241272465)) (node (lf 17062194719) (lf 7260510969424942) (lf 17062194719) (lf 17062194719)) (node (lf 15491736383648) (lf 16247778498628) (lf 15491736383648) (lf 15491736383648)) (node (lf 198981) (lf 16381571008574) (lf 198981) (lf 198981))))) (node (node (node (node (lf 75397) (lf 221525) (lf 75397) (lf 75397)) (node (lf 60117669) (lf 8736602387921944) (lf 60117669) (lf 60117669)) (node (lf 28641168005) (lf 30110433326) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 25274945544) (lf 124611) (lf 124611))) (node (node (lf 7048439728771718) (lf 13770107686936) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 61699755) (lf 17063668104220) (lf 61699755) (lf 61699755)) (node (lf 28105345677) (lf 8739768047278138) (lf 28105345677) (lf 28105345677)) (node (lf 8812479994762410) (lf 14312462643212) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28089589389) (lf 15419383005238) (lf 28089589389) (lf 28089589389)) (node (lf 20897309675536) (lf 6415946446563358) (lf 20897309675536) (lf 20897309675536)) (node (lf 6128983214411523140) (lf 17072527568992) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 127609) (lf 23932730418) (lf 127609) (lf 127609))) (node (node (lf 29167530633) (lf 17061789054992) (lf 29167530633) (lf 29167530633)) (node (lf 24608853655) (lf 7260510164118568) (lf 24608853655) (lf 24608853655)) (node (lf 114397) (lf 15347303863334) (lf 114397) (lf 114397)) (node (lf 217369) (lf 14318928699434) (lf 217369) (lf 217369)))) (node (node (node (lf 5511685) (lf 220075) (lf 5511685) (lf 5511685)) (node (lf 31052353159) (lf 8737701899557912) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 8739492364062772) (lf 102985) (lf 102985)) (node (lf 61196965) (lf 7329775102217224) (lf 61196965) (lf 61196965))) (node (node (lf 3896777227) (lf 30107549724) (lf 3896777227) (lf 3896777227)) (node (lf 62225061) (lf 47212572) (lf 62225061) (lf 62225061)) (node (lf 6020121941324106766) (lf 17479744682042) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288291535) (lf 12113703100430) (lf 34288291535) (lf 34288291535))) (node (node (lf 4938833749578622995) (lf 14595423774792) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 24609384083) (lf 7894102402167838) (lf 24609384083) (lf 24609384083)) (node (lf 42567) (lf 28369293320) (lf 42567) (lf 42567)) (node (lf 128635) (lf 11429459545124) (lf 128635) (lf 128635))) (node (node (lf 49100435) (lf 8737288508952592) (lf 49100435) (lf 49100435)) (node (lf 16255308313) (lf 27424495656) (lf 16255308313) (lf 16255308313)) (node (lf 25475669) (lf 16247771682858) (lf 25475669) (lf 25475669)) (node (lf 207141) (lf 16243076159538) (lf 207141) (lf 207141)))) (node (node (node (lf 69127) (lf 215971) (lf 69127) (lf 69127)) (node (lf 14103629321) (lf 25004373016) (lf 14103629321) (lf 14103629321)) (node (lf 31325522569) (lf 33333243956) (lf 31325522569) (lf 31325522569)) (node (lf 64872167) (lf 25268616200) (lf 64872167) (lf 64872167))) (node (node (lf 23529857679) (lf 11979780283432) (lf 23529857679) (lf 23529857679)) (node (lf 14911036967) (lf 17069842143260) (lf 14911036967) (lf 14911036967)) (node (lf 10892384785) (lf 27702369356) (lf 10892384785) (lf 10892384785)) (node (lf 16808995413) (lf 12941312149524) (lf 16808995413) (lf 16808995413))) (node (node (lf 14588969297028) (lf 17483252431956) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717393941) (lf 28495620126) (lf 15717393941) (lf 15717393941)) (node (lf 102039) (lf 28356672524) (lf 102039) (lf 102039)) (node (lf 33349183) (lf 25275953188) (lf 33349183) (lf 33349183))) (node (node (lf 7821947101064334) (lf 25002275856) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 49641141) (lf 33330098216) (lf 49641141) (lf 49641141)) (node (lf 65119) (lf 31197024312) (lf 65119) (lf 65119)) (node (lf 219445) (lf 31724722238) (lf 219445) (lf 219445)))) (node (node (node (lf 5509489161) (lf 26210220048) (lf 5509489161) (lf 5509489161)) (node (lf 31317118601) (lf 8740313239693336) (lf 31317118601) (lf 31317118601)) (node (lf 8247326714725514) (lf 28501911606) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17073763371208) (lf 8313701114325004) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6581132813) (lf 13425309676596) (lf 6581132813) (lf 6581132813)) (node (lf 23802500775) (lf 6415121812836382) (lf 23802500775) (lf 23802500775)) (node (lf 30253879953) (lf 30118821966) (lf 30253879953) (lf 30253879953)) (node (lf 16868812368052) (lf 16787446987796) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 41758343) (lf 33337178232) (lf 41758343) (lf 41758343)) (node (lf 32930876053) (lf 7471066642406440) (lf 32930876053) (lf 32930876053)) (node (lf 65385173) (lf 15972886433806) (lf 65385173) (lf 65385173)) (node (lf 207763) (lf 8174891259944998) (lf 207763) (lf 207763))) (node (node (lf 18979) (lf 34129116176) (lf 18979) (lf 18979)) (node (lf 96432) (lf 7260785847333934) (lf 96432) (lf 96432)) (node (lf 54885) (lf 16799286225004) (lf 54885) (lf 54885)) (lf 211273)))) (node (node (node (node (lf 75399) (lf 217431) (lf 75399) (lf 75399)) (node (lf 8034428933981316) (lf 6415121007530008) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 7473132551373956) (lf 33331671086) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28627557) (lf 6203737748031496) (lf 28627557) (lf 28627557))) (node (node (lf 11278859) (lf 15419375140888) (lf 11278859) (lf 11278859)) (node (lf 46487181) (lf 12392068042780) (lf 46487181) (lf 46487181)) (node (lf 8318658068976836) (lf 14181209250874) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12815647313021004) (lf 15968188289036) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 28093784719) (lf 51211318) (lf 28093784719) (lf 28093784719)) (node (lf 90799) (lf 24200636446) (lf 90799) (lf 90799)) (node (lf 29181184661) (lf 34156379256) (lf 29181184661) (lf 29181184661)) (node (lf 31779385) (lf 49365054) (lf 31779385) (lf 31779385))) (node (node (lf 14863981684872) (lf 21244165136) (lf 14863981684872) (lf 14863981684872)) (node (lf 16929599868054) (lf 12529525877800) (lf 16929599868054) (lf 16929599868054)) (node (lf 113307) (lf 29974101030) (lf 113307) (lf 113307)) (node (lf 217373) (lf 16792829880362) (lf 217373) (lf 217373)))) (node (node (node (lf 18106885) (lf 199021) (lf 18106885) (lf 18106885)) (node (lf 8104935117636742) (lf 7260370577680408) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112033289) (lf 8739767241971764) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 12112896221192) (lf 64342725) (lf 64342725))) (node (node (lf 9434638161548292) (lf 51181596) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 16243075667108) (lf 12806265531420) (lf 16243075667108) (lf 16243075667108)) (node (lf 32132931271) (lf 27701320776) (lf 32132931271) (lf 32132931271)) (node (lf 17486886587566) (lf 15968188813326) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 7400970914441363) (lf 14595960645708) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32664020627) (lf 8949633572697118) (lf 32664020627) (lf 32664020627)) (node (lf 6165082517612825622) (lf 15972884860936) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975475) (lf 8174203796737060) (lf 66975475) (lf 66975475))) (node (node (lf 9998687764228108) (lf 6556269740055568) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11052161375425562) (lf 7895478133890088) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 24422989) (lf 29976719408) (lf 24422989) (lf 24422989)) (node (lf 202023) (lf 49314872) (lf 202023) (lf 202023)))) (node (node (node (lf 37556871) (lf 212349) (lf 37556871) (lf 37556871)) (node (lf 7661177353) (lf 7472851201331224) (lf 7661177353) (lf 7661177353)) (node (lf 8177645701663940) (lf 8953897133076532) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 60657319) (lf 16380504103944) (lf 60657319) (lf 60657319))) (node (node (lf 27824823947) (lf 44123688) (lf 27824823947) (lf 27824823947)) (node (lf 8468059687) (lf 27681397788) (lf 8468059687) (lf 8468059687)) (node (lf 13040392777) (lf 14595942033484) (lf 13040392777) (lf 13040392777)) (node (lf 16807930421) (lf 6274932737073172) (lf 16807930421) (lf 16807930421))) (node (node (lf 77335) (lf 17072537792608) (lf 77335) (lf 77335)) (node (lf 15717386773) (lf 8741138678726686) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 16385202773004) (lf 25473621) (lf 25473621)) (node (lf 34291182814) (lf 25275956260) (lf 34291182814) (lf 34291182814))) (node (node (lf 15277104901262) (lf 26881331216) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471211567) (lf 8953895522463784) (lf 8471211567) (lf 8471211567)) (node (lf 130783) (lf 29982029892) (lf 130783) (lf 130783)) (node (lf 219447) (lf 16244152522820) (lf 219447) (lf 219447)))) (node (node (node (lf 4758337232222555140) (lf 13770105589776) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 12117354301576) (lf 15413596438552) (lf 12117354301576) (lf 12117354301576)) (node (lf 14649955853) (lf 30112530486) (lf 14649955853) (lf 14649955853)) (node (lf 17073762832552) (lf 14315162738700) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 10884489743) (lf 15419382480948) (lf 10884489743) (lf 10884489743)) (node (lf 32124526247) (lf 7470652983365662) (lf 32124526247) (lf 32124526247)) (node (lf 15421268400272) (lf 17070111649870) (lf 15421268400272) (lf 15421268400272)) (node (lf 31780407) (lf 25276006436) (lf 31780407) (lf 31780407))) (node (node (lf 78361) (lf 7469551592681488) (lf 78361) (lf 78361)) (node (lf 16792832788628) (lf 8948810281147432) (lf 16792832788628) (lf 16792832788628)) (node (lf 59093657) (lf 15972888006676) (lf 59093657) (lf 59093657)) (node (lf 198925) (lf 14315952304166) (lf 198925) (lf 198925))) (node (node (lf 84643) (lf 14039194286104) (lf 84643) (lf 84643)) (node (lf 49373344) (lf 12805209093166) (lf 49373344) (lf 49373344)) (node (lf 6381115388755739682) (lf 6202088480577544) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 212301)))) (node (node (node (node (lf 83595) (lf 212315) (lf 83595) (lf 83595)) (node (lf 5299825684777029154) (lf 7892864646271000) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101959) (lf 17478134069294) (lf 101959) (lf 101959)) (node (lf 28625477) (lf 11288264067080) (lf 28625477) (lf 28625477))) (node (node (lf 19682827) (lf 26213891100) (lf 19682827) (lf 19682827)) (node (lf 62215821) (lf 17065010286620) (lf 62215821) (lf 62215821)) (node (lf 8318657665534092) (lf 8741142436823098) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122479) (lf 12939163084814) (lf 122479) (lf 122479))) (node (node (lf 23798817421) (lf 14044994508858) (lf 23798817421) (lf 23798817421)) (node (lf 46486161) (lf 7190140077239326) (lf 46486161) (lf 46486161)) (node (lf 8600134121530516) (lf 15343537888264) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33485089513) (lf 31985818686) (lf 33485089513) (lf 33485089513))) (node (node (lf 8141339) (lf 6133644954980368) (lf 8141339) (lf 8141339)) (node (lf 7664855577) (lf 7894103744345128) (lf 7664855577) (lf 7664855577)) (node (lf 108235) (lf 16247770634278) (lf 108235) (lf 108235)) (node (lf 213279) (lf 15966568214576) (lf 213279) (lf 213279)))) (node (node (node (lf 51712645) (lf 197999) (lf 51712645) (lf 51712645)) (node (lf 7661178405) (lf 12389939439640) (lf 7661178405) (lf 7661178405)) (node (lf 5912387943877872648) (lf 8739904680926260) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29151847) (lf 12943188059144) (lf 29151847) (lf 29151847))) (node (node (lf 14038137640068) (lf 14044987168798) (lf 14038137640068) (lf 14038137640068)) (node (lf 16243075664012) (lf 24460160028) (lf 16243075664012) (lf 16243075664012)) (node (lf 8389164252632262) (lf 14595405162568) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953285932850350) (lf 12253580518420) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 11422413333) (lf 54101582) (lf 11422413333) (lf 11422413333)) (node (lf 8527424074368146) (lf 8739764289181726) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 111255) (lf 15344344246284) (lf 111255) (lf 111255)) (node (lf 65918651) (lf 12942926962724) (lf 65918651) (lf 65918651))) (node (node (lf 19528687036428) (lf 24196966416) (lf 19528687036428) (lf 19528687036428)) (node (lf 25416263339) (lf 7895890450753576) (lf 25416263339) (lf 25416263339)) (node (lf 24418845) (lf 15972895346736) (lf 24418845) (lf 24418845)) (node (lf 208171) (lf 31724722232) (lf 208171) (lf 208171)))) (node (node (node (lf 43851399) (lf 210303) (lf 43851399) (lf 43851399)) (node (lf 14107828777) (lf 8739763483875352) (lf 14107828777) (lf 14107828777)) (node (lf 8177645701663880) (lf 12806282834998) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12673603213496360) (lf 8177086256685064) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 6132957785691270) (lf 12530341407790) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914706987) (lf 58769436) (lf 14914706987) (lf 14914706987)) (node (lf 28105874121) (lf 53540940) (lf 28105874121) (lf 28105874121)) (node (lf 32947153589) (lf 12251947361300) (lf 32947153589) (lf 32947153589))) (node (node (lf 14430743) (lf 30115952736) (lf 14430743) (lf 14430743)) (node (lf 25414690453) (lf 41482270) (lf 25414690453) (lf 25414690453)) (node (lf 25473609) (lf 15347297571854) (lf 25473609) (lf 25473609)) (node (lf 33356409) (lf 16380511444004) (lf 33356409) (lf 33356409))) (node (node (lf 42286737) (lf 27686640656) (lf 42286737) (lf 42286737)) (node (lf 17062196783) (lf 8738117169211438) (lf 17062196783) (lf 17062196783)) (node (lf 30257029793) (lf 32002373742) (lf 30257029793) (lf 30257029793)) (node (lf 215355) (lf 16248984361064) (lf 215355) (lf 215355)))) (node (node (node (lf 27022135941) (lf 21915301904) (lf 27022135941) (lf 27022135941)) (node (lf 87595) (lf 34131213336) (lf 87595) (lf 87595)) (node (lf 14649952781) (lf 33333768246) (lf 14649952781) (lf 14649952781)) (node (lf 29152811) (lf 12941310052364) (lf 29152811) (lf 29152811))) (node (node (lf 9573450028423176) (lf 17068649934900) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 32123999887) (lf 11566111019038) (lf 32123999887) (lf 32123999887)) (node (lf 58963) (lf 15421649502292) (lf 58963) (lf 58963)) (node (lf 65400551) (lf 25276530726) (lf 65400551) (lf 65400551))) (node (node (lf 9857674860046344) (lf 8947295231422480) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8470687271) (lf 7471478959269928) (lf 8470687271) (lf 8470687271)) (node (lf 47691) (lf 29976772656) (lf 47691) (lf 47691)) (node (lf 213265) (lf 15968195104806) (lf 213265) (lf 213265))) (node (node (lf 84517) (lf 17475181230104) (lf 84517) (lf 84517)) (node (lf 104131) (lf 27694505006) (lf 104131) (lf 104131)) (node (lf 117443) (lf 7327988395808776) (lf 117443) (lf 117443)) (lf 215375))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214357) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10280715586651140) (lf 7469964983286808) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 5840189336935760900) (lf 28499814446) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118435) (lf 10188750858248) (lf 118435) (lf 118435))) (node (node (lf 7047339141565572) (lf 12528862129176) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5372024291182003210) (lf 14589757504540) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5984586550283110412) (lf 26892341306) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 6908387804603404) (lf 62772939) (lf 62772939))) (node (node (lf 19499129481) (lf 14592999467062) (lf 19499129481) (lf 19499129481)) (node (lf 16378903743630) (lf 8737702704864286) (lf 16378903743630) (lf 16378903743630)) (node (lf 108179) (lf 33344778336) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 25277579306) (lf 66973367) (lf 66973367))) (node (node (lf 21649239701) (lf 12801165244432) (lf 21649239701) (lf 21649239701)) (node (lf 5588619149531696150) (lf 8949222598010920) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 38427) (lf 32791128159) (lf 38427) (lf 38427)) (node (lf 211225) (lf 12117461196842) (lf 211225) (lf 211225)))) (node (node (node (lf 68101) (lf 211297) (lf 68101) (lf 68101)) (node (lf 24606232199) (lf 6556270813797400) (lf 24606232199) (lf 24606232199)) (node (lf 60661447) (lf 8738530291381300) (lf 60661447) (lf 60661447)) (node (lf 62247653) (lf 11425701448712) (lf 62247653) (lf 62247653))) (node (node (lf 44899979) (lf 27431573532) (lf 44899979) (lf 44899979)) (node (lf 62225073) (lf 17065815596060) (lf 62225073) (lf 62225073)) (node (lf 14918915655) (lf 34140126266) (lf 14918915655) (lf 14918915655)) (node (lf 12886153764576302) (lf 12941579013134) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 7330463521249416) (lf 25007290426) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5516420955310679586) (lf 12528183700510) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 45639) (lf 18275397640) (lf 45639) (lf 45639)) (node (lf 17144231350488) (lf 16799538145390) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41760403) (lf 7470651104317456) (lf 41760403) (lf 41760403)) (node (lf 7664325145) (lf 7472853348814888) (lf 7664325145) (lf 7664325145)) (node (lf 128667) (lf 15350794586154) (lf 128667) (lf 128667)) (node (lf 198949) (lf 14317562916914) (lf 198949) (lf 198949)))) (node (node (node (lf 51718789) (lf 199029) (lf 51718789) (lf 51718789)) (node (lf 14105727527) (lf 8738251655375896) (lf 14105727527) (lf 14105727527)) (node (lf 31327621829) (lf 8741141631516724) (lf 31327621829) (lf 31327621829)) (node (lf 64869095) (lf 15961199505416) (lf 64869095) (lf 64869095))) (node (node (lf 10615537167) (lf 21918971934) (lf 10615537167) (lf 10615537167)) (node (lf 14911036971) (lf 17069305270300) (lf 14911036971) (lf 14911036971)) (node (lf 107089) (lf 17069306343496) (lf 107089) (lf 107089)) (node (lf 65922739) (lf 6203739358644244) (lf 65922739) (lf 65922739))) (node (node (lf 28635902613) (lf 55674452) (lf 28635902613) (lf 28635902613)) (node (lf 15718443571) (lf 14177451154462) (lf 15718443571) (lf 15718443571)) (node (lf 126687) (lf 28369295372) (lf 126687) (lf 126687)) (node (lf 130687) (lf 12254094844964) (lf 130687) (lf 130687))) (node (node (lf 10069198377856014) (lf 12526304652304) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17205151229082) (lf 8741140020903976) (lf 17205151229082) (lf 17205151229082)) (node (lf 114271) (lf 58554424) (lf 114271) (lf 114271)) (node (lf 202035) (lf 16795500060728) (lf 202035) (lf 202035)))) (node (node (node (lf 70153) (lf 219519) (lf 70153) (lf 70153)) (node (lf 31317118629) (lf 14176645848088) (lf 31317118629) (lf 31317118629)) (node (lf 54368971) (lf 27696602166) (lf 54368971) (lf 54368971)) (node (lf 33481411241) (lf 12938357251084) (lf 33481411241) (lf 33481411241))) (node (node (lf 7259959083209862) (lf 51207214) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14914706959) (lf 33318563868) (lf 14914706959) (lf 14914706959)) (node (lf 30253883025) (lf 28508203086) (lf 30253883025) (lf 30253883025)) (node (lf 17075377129684) (lf 16787446984724) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 48050839) (lf 66668158) (lf 48050839) (lf 48050839)) (node (lf 25414683285) (lf 6415535471877160) (lf 25414683285) (lf 25414683285)) (node (lf 31765017) (lf 28357196814) (lf 31765017) (lf 31765017)) (node (lf 201607) (lf 12116922753062) (lf 201607) (lf 201607))) (node (node (lf 59064985) (lf 8741136799678480) (lf 59064985) (lf 59064985)) (node (lf 17062190623) (lf 7893829671742510) (lf 17062190623) (lf 17062190623)) (node (lf 15491736379552) (lf 15972903735376) (lf 15491736379552) (lf 15491736379552)) (lf 202053)))) (node (node (node (node (lf 83589) (lf 210263) (lf 83589) (lf 83589)) (node (lf 47532677) (lf 10878110940184) (lf 47532677) (lf 47532677)) (node (lf 30791801541) (lf 8741140826210350) (lf 30791801541) (lf 30791801541)) (node (lf 124579) (lf 21510519816) (lf 124579) (lf 124579))) (node (node (lf 7048439728771716) (lf 14044985595928) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8245948290253962) (lf 21238922268) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31864494733) (lf 14043770296378) (lf 31864494733) (lf 31864494733)) (node (lf 121453) (lf 25269664780) (lf 121453) (lf 121453))) (node (node (lf 21647138441) (lf 47737891) (lf 21647138441) (lf 21647138441)) (node (lf 40815057960) (lf 7190002638284830) (lf 40815057960) (lf 40815057960)) (node (lf 6128138514200037396) (lf 8953903038656608) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31780457) (lf 49365048) (lf 31780457) (lf 31780457))) (node (node (lf 11015690987656) (lf 19359873040) (lf 11015690987656) (lf 11015690987656)) (node (lf 24608590998) (lf 7893828866436136) (lf 24608590998) (lf 24608590998)) (node (lf 113363) (lf 15348109172774) (lf 113363) (lf 113363)) (node (lf 211229) (lf 15968196153386) (lf 211229) (lf 211229)))) (node (node (node (lf 9705989) (lf 221537) (lf 9705989) (lf 9705989)) (node (lf 6415535501558918) (lf 11977622576152) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 10890808901) (lf 13768087081012) (lf 10890808901) (lf 10890808901)) (node (lf 64346853) (lf 8174200038640648) (lf 64346853) (lf 64346853))) (node (node (lf 3896777221) (lf 30115938332) (lf 3896777221) (lf 3896777221)) (node (lf 62212749) (lf 17066620905500) (lf 62212749) (lf 62212749)) (node (lf 6020685853485732878) (lf 27432884296) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291503) (lf 25270185998) (lf 34288291503) (lf 34288291503))) (node (node (lf 39660179) (lf 52528712) (lf 39660179) (lf 39660179)) (node (lf 32662973107) (lf 25005945886) (lf 32662973107) (lf 32662973107)) (node (lf 42519) (lf 29979906056) (lf 42519) (lf 42519)) (node (lf 33356411) (lf 12941584780324) (lf 33356411) (lf 33356411))) (node (node (lf 49100427) (lf 11564231970832) (lf 49100427) (lf 49100427)) (node (lf 10985778093516840) (lf 8739765631359016) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 25475661) (lf 16385210637354) (lf 25475661) (lf 25475661)) (node (lf 208165) (lf 16792831977522) (lf 208165) (lf 208165)))) (node (node (node (lf 3936775) (lf 199555) (lf 3936775) (lf 3936775)) (node (lf 7663276581) (lf 8738526533284888) (lf 7663276581) (lf 7663276581)) (node (lf 31329723081) (lf 47249460) (lf 31329723081) (lf 31329723081)) (node (lf 62770887) (lf 14318919786504) (lf 62770887) (lf 62770887))) (node (node (lf 27824824975) (lf 13425306530856) (lf 27824824975) (lf 27824824975)) (node (lf 8468585999) (lf 27412961308) (lf 8468585999) (lf 8468585999)) (node (lf 13040393801) (lf 8951014136257612) (lf 13040393801) (lf 13040393801)) (node (lf 16808995381) (lf 7329639273875476) (lf 16808995381) (lf 16808995381))) (node (node (lf 14592728181394) (lf 58803808) (lf 14592728181394) (lf 14592728181394)) (node (lf 7664323093) (lf 8740314044999710) (lf 7664323093) (lf 7664323093)) (node (lf 126615) (lf 29967285260) (lf 126615) (lf 126615)) (node (lf 6885977045520137278) (lf 14315683868708) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 15277240431766) (lf 8738525459543056) (lf 15277240431766) (lf 15277240431766)) (node (lf 96955) (lf 44103720) (lf 96955) (lf 96955)) (node (lf 48671) (lf 31733897272) (lf 48671) (lf 48671)) (node (lf 210231) (lf 31993158718) (lf 210231) (lf 210231)))) (node (node (node (lf 9804456457) (lf 13421542128656) (lf 9804456457) (lf 9804456457)) (node (lf 31319216805) (lf 14588962711576) (lf 31319216805) (lf 31319216805)) (node (lf 105037) (lf 8740317266225206) (lf 105037) (lf 105037)) (node (lf 17073763371176) (lf 25274947596) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 10876100109) (lf 13770115026996) (lf 10876100109) (lf 10876100109)) (node (lf 23802500751) (lf 6555859302240286) (lf 23802500751) (lf 23802500751)) (node (lf 15421268400328) (lf 33340059726) (lf 15421268400328) (lf 15421268400328)) (node (lf 17075373451444) (lf 8598475701782548) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 48053911) (lf 34142485628) (lf 48053911) (lf 48053911)) (node (lf 12943601780884) (lf 7893279110618152) (lf 12943601780884) (lf 12943601780884)) (node (lf 56994457) (lf 16247764342798) (lf 56994457) (lf 56994457)) (node (lf 208131) (lf 12254361707558) (lf 208131) (lf 208131))) (node (node (lf 20003) (lf 17061790150672) (lf 20003) (lf 20003)) (node (lf 96416) (lf 7894104549651502) (lf 96416) (lf 96416)) (node (lf 58981) (lf 5005819820644360) (lf 58981) (lf 58981)) (lf 213321)))) (node (node (node (node (lf 83591) (lf 218455) (lf 83591) (lf 83591)) (node (lf 85543) (lf 6555858496933912) (lf 85543) (lf 85543)) (node (lf 8036082504795268) (lf 45676590) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30724709) (lf 6274106492733448) (lf 30724709) (lf 30724709))) (node (node (lf 19667467) (lf 42807320) (lf 19667467) (lf 19667467)) (node (lf 62218923) (lf 12804386476060) (lf 62218923) (lf 62218923)) (node (lf 7754883078391948) (lf 28502960186) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62248653) (lf 16243066198028) (lf 62248653) (lf 62248653))) (node (node (lf 28097979023) (lf 24470419510) (lf 28097979023) (lf 28097979023)) (node (lf 46489257) (lf 8738115021727774) (lf 46489257) (lf 46489257)) (node (lf 32939281045) (lf 66649212) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 27966652496) (lf 16271069753) (lf 16271069753))) (node (node (lf 14864921996424) (lf 8736601314180112) (lf 14864921996424) (lf 14864921996424)) (node (lf 33065618582) (lf 8949360036965416) (lf 33065618582) (lf 33065618582)) (node (lf 114379) (lf 15352404156454) (lf 114379) (lf 114379)) (node (lf 218397) (lf 16378081344554) (lf 218397) (lf 218397)))) (node (node (node (lf 37032581) (lf 203117) (lf 37032581) (lf 37032581)) (node (lf 8104935922943110) (lf 7893689279997976) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 5912387943877872708) (lf 14042964990004) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342693) (lf 12942919622664) (lf 64342693) (lf 64342693))) (node (node (lf 53811851) (lf 11979107884062) (lf 53811851) (lf 53811851)) (node (lf 16241463478412) (lf 15417615608860) (lf 16241463478412) (lf 16241463478412)) (node (lf 28105870991) (lf 8739907365280840) (lf 28105870991) (lf 28105870991)) (node (lf 16455422287022) (lf 16243066722318) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 76309) (lf 53560908) (lf 76309) (lf 76309)) (node (lf 6556824359486610) (lf 26885001246) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 114393) (lf 16247762769928) (lf 114393) (lf 114393)) (node (lf 66975467) (lf 12942121653284) (lf 66975467) (lf 66975467))) (node (node (lf 19528687039508) (lf 23391656976) (lf 19528687039508) (lf 19528687039508)) (node (lf 11056284949046298) (lf 27692932136) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 32815701) (lf 29979926576) (lf 32815701) (lf 32815701)) (node (lf 197931) (lf 26355992632) (lf 197931) (lf 197931)))) (node (node (node (lf 43848327) (lf 213919) (lf 43848327) (lf 43848327)) (node (lf 14107824677) (lf 7895063669542936) (lf 14107824677) (lf 14107824677)) (node (lf 7614145052117128) (lf 17478939375668) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 119401) (lf 16792820967432) (lf 119401) (lf 119401))) (node (node (lf 23529856647) (lf 51204136) (lf 23529856647) (lf 23529856647)) (node (lf 6319525391) (lf 15421642156060) (lf 6319525391) (lf 6319525391)) (node (lf 10891858449) (lf 30118297676) (lf 10891858449) (lf 10891858449)) (node (lf 6705586425683814452) (lf 12114506833940) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 6565395) (lf 17072526508099) (lf 6565395) (lf 6565395)) (node (lf 10840642020722708) (lf 15414401744926) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 23374409) (lf 16797519636492) (lf 23374409) (lf 23374409)) (node (lf 34291178718) (lf 14318927126564) (lf 34291178718) (lf 34291178718))) (node (node (lf 21650813585) (lf 27418204176) (lf 21650813585) (lf 21650813585)) (node (lf 8471211551) (lf 17477328762920) (lf 8471211551) (lf 8471211551)) (node (lf 114335) (lf 29985175632) (lf 114335) (lf 114335)) (node (lf 201017) (lf 16793908340804) (lf 201017) (lf 201017)))) (node (node (node (lf 20573393543) (lf 14044983498768) (lf 20573393543) (lf 20573393543)) (node (lf 15966585310372) (lf 8952244107526168) (lf 15966585310372) (lf 15966585310372)) (node (lf 14651005509) (lf 8741141899952182) (lf 14651005509) (lf 14651005509)) (node (lf 120427) (lf 16239308101644) (lf 120427) (lf 120427))) (node (node (lf 6581131785) (lf 47269428) (lf 6581131785) (lf 6581131785)) (node (lf 32124526223) (lf 7892865451577374) (lf 32124526223) (lf 32124526223)) (node (lf 15421268398224) (lf 8953900622737486) (lf 15421268398224) (lf 15421268398224)) (node (lf 33353271) (lf 22053682212) (lf 33353271) (lf 33353271))) (node (node (lf 7656975881) (lf 20438855696) (lf 7656975881) (lf 7656975881)) (node (lf 93751) (lf 6415947788740648) (lf 93751) (lf 93751)) (node (lf 65385161) (lf 16247765915668) (lf 65385161) (lf 65385161)) (node (lf 203021) (lf 15965226037286) (lf 203021) (lf 203021))) (node (node (lf 85667) (lf 39860248) (lf 85667) (lf 85667)) (node (lf 35395) (lf 8949635720180782) (lf 35395) (lf 35395)) (node (lf 118501) (lf 9638995040264) (lf 118501) (lf 118501)) (lf 216397)))) (node (node (node (node (lf 99979) (lf 215387) (lf 99979) (lf 99979)) (node (lf 5299825134215644166) (lf 22588444696) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 20746823) (lf 24474840116) (lf 20746823) (lf 20746823)) (node (lf 28625445) (lf 7329637663262728) (lf 28625445) (lf 28625445))) (node (node (lf 37558923) (lf 24470383644) (lf 37558923) (lf 37558923)) (node (lf 49636005) (lf 22581104668) (lf 49636005) (lf 49636005)) (node (lf 8318658068973708) (lf 15418159841338) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17074804303) (lf 8595176361568270) (lf 17074804303) (lf 17074804303))) (node (node (lf 28093784717) (lf 14594750326842) (lf 28093784717) (lf 28093784717)) (node (lf 90769) (lf 7471615056047134) (lf 90769) (lf 90769)) (node (lf 8599858840176788) (lf 15344343197704) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484559065) (lf 32791128126) (lf 33484559065) (lf 33484559065))) (node (node (lf 7616019) (lf 6344751189086224) (lf 7616019) (lf 7616019)) (node (lf 16255315509) (lf 25008567336) (lf 16255315509) (lf 16255315509)) (node (lf 128723) (lf 15348110221354) (lf 128723) (lf 128723)) (node (lf 215327) (lf 15968197726256) (lf 215327) (lf 215327)))) (node (node (node (lf 39131781) (lf 201071) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 8949220450527256) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877871624) (lf 28501387316) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 7330599735944200) (lf 27577895) (lf 27577895))) (node (node (lf 73231) (lf 14594742986782) (lf 73231) (lf 73231)) (node (lf 89647) (lf 17479207775260) (lf 89647) (lf 89647)) (node (lf 7825252091006094) (lf 30117249096) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 30729779) (lf 25274951700) (lf 30729779) (lf 30729779))) (node (node (lf 11422415381) (lf 27691645006) (lf 11422415381) (lf 11422415381)) (node (lf 8527424342803602) (lf 14040012199966) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108231) (lf 21511579148) (lf 108231) (lf 108231)) (node (lf 17488499299514) (lf 7330466055086116) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 81439) (lf 8738113142679568) (lf 81439) (lf 81439)) (node (lf 25416263323) (lf 28498241576) (lf 25416263323) (lf 25416263323)) (node (lf 32815645) (lf 16385212210224) (lf 32815645) (lf 32815645)) (node (lf 216367) (lf 31993158712) (lf 216367) (lf 216367)))) (node (node (node (lf 52240007) (lf 211867) (lf 52240007) (lf 52240007)) (node (lf 14105727497) (lf 14039206893592) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701662856) (lf 26891292726) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481412297) (lf 8317823746088968) (lf 33481412297) (lf 33481412297))) (node (node (lf 7258857692533894) (lf 14594747181102) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14910510607) (lf 17072526508060) (lf 14910510607) (lf 14910510607)) (node (lf 30253883085) (lf 34144844876) (lf 30253883085) (lf 30253883085)) (node (lf 33484557013) (lf 7330601346556948) (lf 33484557013) (lf 33484557013))) (node (node (lf 14433815) (lf 17484863044704) (lf 14433815) (lf 14433815)) (node (lf 32932981427) (lf 34132786206) (lf 32932981427) (lf 32932981427)) (node (lf 31769177) (lf 15348102881294) (lf 31769177) (lf 31769177)) (node (lf 33356385) (lf 16792828307492) (lf 33356385) (lf 33356385))) (node (node (lf 30241275537) (lf 14175572106256) (lf 30241275537) (lf 30241275537)) (node (lf 17062196767) (lf 12392892229678) (lf 17062196767) (lf 17062196767)) (node (lf 30255981217) (lf 31703737918) (lf 30255981217) (lf 30255981217)) (node (lf 219451) (lf 16386423315560) (lf 219451) (lf 219451)))) (node (node (node (lf 22722978441) (lf 26210269200) (lf 22722978441) (lf 22722978441)) (node (lf 10488934797427722) (lf 17062863892504) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 5984586550283113540) (lf 47773750) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 12941578488844) (lf 62773995) (lf 62773995))) (node (node (lf 9575649051678728) (lf 26219706420) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32123997839) (lf 8948396622106654) (lf 32123997839) (lf 32123997839)) (node (lf 42515) (lf 33341632596) (lf 42515) (lf 42515)) (node (lf 65400503) (lf 22322117670) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021583380) (lf 10877012555792) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8470160935) (lf 7893691427481640) (lf 8470160935) (lf 8470160935)) (node (lf 63069) (lf 41985592) (lf 63069) (lf 63069)) (node (lf 216337) (lf 16243073013798) (lf 216337) (lf 216337))) (node (node (lf 10277415441155076) (lf 5921852599843864) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 100933) (lf 8739903875619886) (lf 100933) (lf 100933)) (node (lf 117411) (lf 8383519566338056) (lf 117411) (lf 117411)) (lf 216399))))) (node (node (node (node (node (lf 69253) (lf 217429) (lf 69253) (lf 69253)) (node (lf 47534757) (lf 7892177451498520) (lf 47534757) (lf 47534757)) (node (lf 28642218693) (lf 8740316192483374) (lf 28642218693) (lf 28642218693)) (node (lf 124651) (lf 7328538151626760) (lf 124651) (lf 124651))) (node (node (lf 7048438653193348) (lf 13424765463576) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 49110699) (lf 15414394371100) (lf 49110699) (lf 49110699)) (node (lf 28105348749) (lf 13768892387386) (lf 28105348749) (lf 28105348749)) (node (lf 62772907) (lf 25269661708) (lf 62772907) (lf 62772907))) (node (node (lf 21647138445) (lf 14594749278262) (lf 21647138445) (lf 21647138445)) (node (lf 90673) (lf 11978427882526) (lf 90673) (lf 90673)) (node (lf 109141) (lf 58783840) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 23932727346) (lf 64868023) (lf 64868023))) (node (node (lf 21649239689) (lf 14175560022032) (lf 21649239689) (lf 21649239689)) (node (lf 5588619561984085014) (lf 6556822717099048) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63003) (lf 29979920420) (lf 63003) (lf 63003)) (node (lf 213273) (lf 25277526058) (lf 213273) (lf 213273)))) (node (node (node (lf 3412485) (lf 213345) (lf 3412485) (lf 3412485)) (node (lf 24607805063) (lf 7893276963134488) (lf 24607805063) (lf 24607805063)) (node (lf 54365831) (lf 12806014399540) (lf 54365831) (lf 54365831)) (node (lf 64344805) (lf 12941577440264) (lf 64344805) (lf 64344805))) (node (node (lf 7118946179815563) (lf 28496930844) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62218893) (lf 23386414108) (lf 62218893) (lf 62218893)) (node (lf 14918915599) (lf 17067427295290) (lf 14918915599) (lf 14918915599)) (node (lf 34288293583) (lf 12942115886094) (lf 34288293583) (lf 34288293583))) (node (node (lf 7330465535301768) (lf 26221279290) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5516420680164066322) (lf 7190414955148318) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 61017) (lf 28355620872) (lf 61017) (lf 61017)) (node (lf 33484820696) (lf 6203878945082404) (lf 33484820696) (lf 33484820696))) (node (node (lf 41760395) (lf 7892863572529168) (lf 41760395) (lf 41760395)) (node (lf 16255314473) (lf 26887622696) (lf 16255314473) (lf 16255314473)) (node (lf 8811378329097370) (lf 15352405205034) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199973) (lf 16791473516594) (lf 199973) (lf 199973)))) (node (node (node (lf 51726981) (lf 203659) (lf 51726981) (lf 51726981)) (node (lf 7661178377) (lf 12527378394136) (lf 7661178377) (lf 7661178377)) (node (lf 28104297097) (lf 15417354534964) (lf 28104297097) (lf 28104297097)) (node (lf 61198023) (lf 16373517938696) (lf 61198023) (lf 61198023))) (node (node (lf 21378702987) (lf 26213939230) (lf 21378702987) (lf 21378702987)) (node (lf 8468586023) (lf 26876088348) (lf 8468586023) (lf 8468586023)) (node (lf 10892384841) (lf 8953899817431112) (lf 10892384841) (lf 10892384841)) (node (lf 8813030826419378) (lf 6274108103346196) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28635900549) (lf 28496951380) (lf 28635900549) (lf 28635900549)) (node (lf 7126927893) (lf 8951007962242078) (lf 7126927893) (lf 7126927893)) (node (lf 114327) (lf 29979908108) (lf 114327) (lf 114327)) (node (lf 33353327) (lf 7330603494040612) (lf 33353327) (lf 33353327))) (node (node (lf 5155429569463331854) (lf 8949356815739920) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205151224986) (lf 15415743922216) (lf 17205151224986) (lf 17205151224986)) (node (lf 49759) (lf 58489912) (lf 49759) (lf 49759)) (node (lf 212277) (lf 27966611518) (lf 212277) (lf 212277)))) (node (node (node (lf 3359904263) (lf 221567) (lf 3359904263) (lf 3359904263)) (node (lf 23800925833) (lf 7895888303269912) (lf 23800925833) (lf 23800925833)) (node (lf 61709003) (lf 14180672379958) (lf 61709003) (lf 61709003)) (node (lf 31332864681) (lf 11015017211916) (lf 31332864681) (lf 31332864681))) (node (node (lf 74257) (lf 23396677678) (lf 74257) (lf 74257)) (node (lf 5444222897855681550) (lf 6133646834028574) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 30253882057) (lf 8740320487450702) (lf 30253882057) (lf 30253882057)) (node (lf 17075377129652) (lf 16243068295188) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 41758355) (lf 66684542) (lf 41758355) (lf 41758355)) (node (lf 32932981413) (lf 6556272961281064) (lf 32932981413) (lf 32932981413)) (node (lf 59093717) (lf 29967809550) (lf 59093717) (lf 59093717)) (node (lf 203659) (lf 12116924325926) (lf 203659) (lf 203659))) (node (node (lf 59064977) (lf 33323806736) (lf 59064977) (lf 59064977)) (node (lf 49636001) (lf 24473267246) (lf 49636001) (lf 49636001)) (node (lf 15491735330976) (lf 16248993536104) (lf 15491735330976) (lf 15491735330976)) (lf 206149)))) (node (node (node (node (lf 99973) (lf 213335) (lf 99973) (lf 99973)) (node (lf 60123813) (lf 6133646028722200) (lf 60123813) (lf 60123813)) (node (lf 30791797381) (lf 15416549228590) (lf 30791797381) (lf 30791797381)) (node (lf 8530729332999330) (lf 15964429144072) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 71179) (lf 14594741413912) (lf 71179) (lf 71179)) (node (lf 46487205) (lf 17475986537500) (lf 46487205) (lf 46487205)) (node (lf 31867640517) (lf 8950874281383994) (lf 31867640517) (lf 31867640517)) (node (lf 16805841485) (lf 13494287108108) (lf 16805841485) (lf 16805841485))) (node (node (lf 23794622089) (lf 47793718) (lf 23794622089) (lf 23794622089)) (node (lf 20897309675536) (lf 7471477617092638) (lf 20897309675536) (lf 20897309675536)) (node (lf 6128983214411523092) (lf 17484844955744) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271594041) (lf 41974840) (lf 16271594041) (lf 16271594041))) (node (node (lf 7610840062175368) (lf 5921851526102032) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 33065624742) (lf 24471694376) (lf 33065624742) (lf 33065624742)) (node (lf 113355) (lf 28369308710) (lf 113355) (lf 113355)) (node (lf 212253) (lf 16243074062378) (lf 212253) (lf 212253)))) (node (node (node (lf 18094597) (lf 209251) (lf 18094597) (lf 18094597)) (node (lf 8104935923207842) (lf 6415945641256984) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 9816541705) (lf 8950598598168628) (lf 9816541705) (lf 9816541705)) (node (lf 62245573) (lf 12942114313224) (lf 62245573) (lf 62245573))) (node (node (lf 10342375949) (lf 83484) (lf 10342375949) (lf 10342375949)) (node (lf 62225037) (lf 24191723548) (lf 62225037) (lf 62225037)) (node (lf 6020685853485730830) (lf 8950876160432200) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288279215) (lf 25270189070) (lf 34288279215) (lf 34288279215))) (node (node (lf 40708755) (lf 26894727240) (lf 40708755) (lf 40708755)) (node (lf 25146779283) (lf 8738527338591262) (lf 25146779283) (lf 25146779283)) (node (lf 36375) (lf 14527762571272) (lf 36375) (lf 36375)) (node (lf 32831035) (lf 11429461117988) (lf 32831035) (lf 32831035))) (node (node (lf 12803069781130) (lf 8948394743058448) (lf 12803069781130) (lf 12803069781130)) (node (lf 95803) (lf 14041354377256) (lf 95803) (lf 95803)) (node (lf 32817757) (lf 16797527500842) (lf 32817757) (lf 32817757)) (node (lf 197927) (lf 16379155086386) (lf 197927) (lf 197927)))) (node (node (node (lf 10228231) (lf 201607) (lf 10228231) (lf 10228231)) (node (lf 6587435529) (lf 12802256303128) (lf 6587435529) (lf 6587435529)) (node (lf 29180138121) (lf 34138553396) (lf 29180138121) (lf 29180138121)) (node (lf 62770855) (lf 15968187240456) (lf 62770855) (lf 62770855))) (node (node (lf 27829019279) (lf 15415754145832) (lf 27829019279) (lf 27829019279)) (node (lf 14914708015) (lf 17482160576540) (lf 14914708015) (lf 14914708015)) (node (lf 10892382737) (lf 28507678796) (lf 10892382737) (lf 10892382737)) (node (lf 16271059509) (lf 8596276678510612) (lf 16271059509) (lf 16271059509))) (node (node (lf 14592727393412) (lf 58820192) (lf 14592727393412) (lf 14592727393412)) (node (lf 15718443557) (lf 14589768017950) (lf 15718443557) (lf 15718443557)) (node (lf 8670640303869078) (lf 15350786721804) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34291445487) (lf 15964957601828) (lf 34291445487) (lf 34291445487))) (node (node (lf 15277240431758) (lf 12801182561296) (lf 15277240431758) (lf 15277240431758)) (node (lf 49641141) (lf 34135407656) (lf 49641141) (lf 49641141)) (node (lf 115423) (lf 58554430) (lf 115423) (lf 115423)) (node (lf 213303) (lf 32798468158) (lf 213303) (lf 213303)))) (node (node (node (lf 9808650761) (lf 12528860032016) (lf 9808650761) (lf 9808650761)) (node (lf 31317117577) (lf 30104666136) (lf 31317117577) (lf 31317117577)) (node (lf 10891859469) (lf 14592989243446) (lf 10891859469) (lf 10891859469)) (node (lf 16042568028328) (lf 21511568396) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6581132809) (lf 14044992935988) (lf 6581132809) (lf 6581132809)) (node (lf 32124526251) (lf 7189178004557854) (lf 32124526251) (lf 32124526251)) (node (lf 7895689420968080) (lf 54065230) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 126583) (lf 8599300335509524) (lf 126583) (lf 126583))) (node (node (lf 48049799) (lf 6343651677450256) (lf 48049799) (lf 48049799)) (node (lf 16792832795812) (lf 23397948456) (lf 16792832795812) (lf 16792832795812)) (node (lf 59093705) (lf 16385203297294) (lf 59093705) (lf 59093705)) (node (lf 209815) (lf 25276477478) (lf 209815) (lf 209815))) (node (node (lf 22051) (lf 8953892301238288) (lf 22051) (lf 22051)) (node (lf 49373344) (lf 25010140206) (lf 49373344) (lf 49373344)) (node (lf 54887) (lf 5216926054750216) (lf 54887) (lf 54887)) (lf 214345)))) (node (node (node (node (lf 99975) (lf 221527) (lf 99975) (lf 99975)) (node (lf 7394316839) (lf 7189177199251480) (lf 7394316839) (lf 7394316839)) (node (lf 8036632260609156) (lf 34136980526) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576869) (lf 11288262494216) (lf 27576869) (lf 27576869))) (node (node (lf 11279883) (lf 51195928) (lf 11279883) (lf 11279883)) (node (lf 49632933) (lf 15415736553500) (lf 49632933) (lf 49632933)) (node (lf 8317833031813260) (lf 8740317803096122) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62245581) (lf 16792822016012) (lf 62245581) (lf 62245581))) (node (node (lf 23794621065) (lf 26220230710) (lf 23794621065) (lf 23794621065)) (node (lf 46489233) (lf 12390744746014) (lf 46489233) (lf 46489233)) (node (lf 8600134121530564) (lf 17488066181240) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31773241) (lf 31724748908) (lf 31773241) (lf 31773241))) (node (node (lf 14864921995400) (lf 10877037198352) (lf 14864921995400) (lf 14864921995400)) (node (lf 16929599868054) (lf 7260785042027560) (lf 16929599868054) (lf 16929599868054)) (node (lf 128735) (lf 15965226051110) (lf 128735) (lf 128735)) (node (lf 220445) (lf 12255703884848) (lf 220445) (lf 220445)))) (node (node (node (lf 39129733) (lf 207213) (lf 39129733) (lf 39129733)) (node (lf 86569) (lf 24199063576) (lf 86569) (lf 86569)) (node (lf 5911824443228325896) (lf 8950873476077620) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 60132005) (lf 7330462296989704) (lf 60132005) (lf 60132005))) (node (node (lf 38083205) (lf 12528863702046) (lf 38083205) (lf 38083205)) (node (lf 16243075667084) (lf 47737884) (lf 16243075667084) (lf 16243075667084)) (node (lf 32132931215) (lf 28506630216) (lf 32132931215) (lf 32132931215)) (node (lf 17486886575278) (lf 16792822540302) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 7121154581) (lf 53577292) (lf 7121154581) (lf 7121154581)) (node (lf 8527424343074466) (lf 8739489411272734) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 111303) (lf 16797518587912) (lf 111303) (lf 111303)) (node (lf 66975419) (lf 6274934884556836) (lf 66975419) (lf 66975419))) (node (node (lf 19528687039500) (lf 11976548834320) (lf 19528687039500) (lf 19528687039500)) (node (lf 11056284949042202) (lf 14178793331752) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 24422941) (lf 28366109744) (lf 24422941) (lf 24422941)) (node (lf 199979) (lf 27966611512) (lf 199979) (lf 199979)))) (node (node (node (lf 52236935) (lf 215421) (lf 52236935) (lf 52236935)) (node (lf 14103628297) (lf 26883428376) (lf 14103628297) (lf 14103628297)) (node (lf 8177095005538440) (lf 7190418176373814) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 14311925775368) (lf 16267907625) (lf 16267907625))) (node (node (lf 27824823943) (lf 22591371304) (lf 27824823943) (lf 27824823943)) (node (lf 14910510631) (lf 55617564) (lf 14910510631) (lf 14910510631)) (node (lf 13040392721) (lf 15420575760460) (lf 13040392721) (lf 13040392721)) (node (lf 33484564181) (lf 8597101312237588) (lf 33484564181) (lf 33484564181))) (node (node (lf 8139287) (lf 17072546181216) (lf 8139287) (lf 8139287)) (node (lf 10844765592773652) (lf 8952244912832542) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 31765077) (lf 29972569102) (lf 31765077) (lf 31765077)) (node (lf 34290130142) (lf 15968194580516) (lf 34290130142) (lf 34290130142))) (node (node (lf 42286745) (lf 14038133151760) (lf 42286745) (lf 42286745)) (node (lf 17062196791) (lf 6415948594047022) (lf 17062196791) (lf 17062196791)) (node (lf 115297) (lf 31730792556) (lf 115297) (lf 115297)) (node (lf 210235) (lf 16245763135568) (lf 210235) (lf 210235)))) (node (node (node (lf 22722974343) (lf 15419373043728) (lf 22722974343) (lf 22722974343)) (node (lf 15966585310344) (lf 33325903896) (lf 15966585310344) (lf 15966585310344)) (node (lf 10891856397) (lf 15417622970422) (lf 10891856397) (lf 10891856397)) (node (lf 29153899) (lf 16376747056140) (lf 29153899) (lf 29153899))) (node (node (lf 10876099081) (lf 51210292) (lf 10876099081) (lf 10876099081)) (node (lf 23533014671) (lf 22590017566) (lf 23533014671) (lf 23533014671)) (node (lf 15421267873936) (lf 30120394836) (lf 15421267873936) (lf 15421267873936)) (node (lf 65400563) (lf 15964972306468) (lf 65400563) (lf 65400563))) (node (node (lf 7656974857) (lf 8736188997316624) (lf 7656974857) (lf 7656974857)) (node (lf 8470687283) (lf 7049266491058216) (lf 8470687283) (lf 8470687283)) (node (lf 56988313) (lf 29974151206) (lf 56988313) (lf 56988313)) (node (lf 206093) (lf 25276480550) (lf 206093) (lf 206093))) (node (node (lf 87715) (lf 17062862796824) (lf 87715) (lf 87715)) (node (lf 101059) (lf 13767281774638) (lf 101059) (lf 101059)) (node (lf 120549) (lf 12938087766024) (lf 120549) (lf 120549)) (lf 210255)))) (node (node (node (node (lf 83603) (lf 218459) (lf 83603) (lf 83603)) (node (lf 5299825684776764422) (lf 8737289582694424) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 54366919) (lf 8738255413472308) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 8174062599686152) (lf 30722629) (lf 30722629))) (node (node (lf 40704651) (lf 26220194844) (lf 40704651) (lf 40704651)) (node (lf 46484109) (lf 12805191785500) (lf 46484109) (lf 46484109)) (node (lf 106063) (lf 8952248670928954) (lf 106063) (lf 106063)) (node (lf 17074802255) (lf 21512092686) (lf 17074802255) (lf 17074802255))) (node (node (lf 28097979021) (lf 15419384053818) (lf 28097979021) (lf 28097979021)) (node (lf 46486161) (lf 7893827524258846) (lf 46486161) (lf 46486161)) (node (lf 8600133718083732) (lf 15346759126024) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17144231350488) (lf 16793901000772) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7616011) (lf 6415119933788176) (lf 7616011) (lf 7616011)) (node (lf 7664849433) (lf 8738528680768552) (lf 7664849433) (lf 7664849433)) (node (lf 108187) (lf 29975146538) (lf 108187) (lf 108187)) (node (lf 217375) (lf 16378886650928) (lf 217375) (lf 217375)))) (node (node (node (lf 43326085) (lf 203119) (lf 43326085) (lf 43326085)) (node (lf 14103629349) (lf 7471614250740760) (lf 14103629349) (lf 14103629349)) (node (lf 31325523653) (lf 14592720807988) (lf 31325523653) (lf 31325523653)) (node (lf 29150791) (lf 25268613128) (lf 29150791) (lf 29150791))) (node (node (lf 6316368399) (lf 15419376713758) (lf 6316368399) (lf 6316368399)) (node (lf 6589011495) (lf 48788508) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252632206) (lf 33338486856) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64875251) (lf 21513665556) (lf 64875251) (lf 64875251))) (node (node (lf 4974933052512019460) (lf 15421668114516) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 92725) (lf 8950870523287582) (lf 92725) (lf 92725)) (node (lf 126675) (lf 29972568076) (lf 126675) (lf 126675)) (node (lf 32831085) (lf 8174890991509540) (lf 32831085) (lf 32831085))) (node (node (lf 10069194215795726) (lf 12388865697808) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33738290867) (lf 14591110195240) (lf 33738290867) (lf 33738290867)) (node (lf 59095765) (lf 29979927602) (lf 59095765) (lf 59095765)) (node (lf 198961) (lf 32798468152) (lf 198961) (lf 198961)))) (node (node (node (lf 43855495) (lf 213375) (lf 43855495) (lf 43855495)) (node (lf 14107824649) (lf 8950869717981208) (lf 14107824649) (lf 14107824649)) (node (lf 104011) (lf 13768355516470) (lf 104011) (lf 104011)) (node (lf 33481412265) (lf 8388192490790920) (lf 33481412265) (lf 33481412265))) (node (node (lf 7259957204161670) (lf 15416559452206) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468057615) (lf 65073180) (lf 8468057615) (lf 8468057615)) (node (lf 28105874065) (lf 17069843214412) (lf 28105874065) (lf 28105874065)) (node (lf 33484556981) (lf 8597238751192084) (lf 33484556981) (lf 33484556981))) (node (node (lf 40185491) (lf 65111672) (lf 40185491) (lf 40185491)) (node (lf 24340417173) (lf 17063669198878) (lf 24340417173) (lf 24340417173)) (node (lf 25473561) (lf 29967806478) (lf 25473561) (lf 25473561)) (node (lf 33354337) (lf 16377276038180) (lf 33354337) (lf 33354337))) (node (node (lf 59064991) (lf 28491950096) (lf 59064991) (lf 59064991)) (node (lf 8470158879) (lf 8949223403317294) (lf 8470158879) (lf 8470158879)) (node (lf 15491736383696) (lf 31733897278) (lf 15491736383696) (lf 15491736383696)) (node (lf 209815) (lf 16386960186476) (lf 209815) (lf 209815)))) (node (node (node (lf 27022140041) (lf 26212317208) (lf 27022140041) (lf 27022140041)) (node (lf 10492234943714850) (lf 8953893374980120) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5984022775292528652) (lf 34139077686) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 6907563170876428) (lf 65919723) (lf 65919723))) (node (node (lf 9575653213215756) (lf 17480966798388) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 12118160657550) (lf 6556271619103774) (lf 12118160657550) (lf 12118160657550)) (node (lf 109267) (lf 55638100) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 15965240741926) (lf 66973427) (lf 66973427))) (node (node (lf 5047131659050690568) (lf 11976528377872) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5586648824694721558) (lf 24203257896) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 47643) (lf 58540088) (lf 47643) (lf 47643)) (node (lf 220433) (lf 16380511968294) (lf 220433) (lf 220433))) (node (node (lf 10280715587439138) (lf 6344065068055576) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 11428729413) (lf 14179598638126) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 9776433994760) (lf 120551) (lf 120551)) (lf 221519))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7ceca7189c063d785b272b4f5f72684373b284367184e533b2a0627184bd302885aa0f58f5e10e8bd22f783fe3948fc93d7c3d63d78f62426909e3d28f6e0ff8bd63f2606372b85a672684370159c3a0f5854a1519cba10d9bf5422cc86359507309886c68194fcf0f58c2e38b83fe1d68f4e4278fa93f2c12e16a85013f1ce2a1d64eef2df8a353b3cdfa2ba8cd23924ecb1489c99394c93a3d24e434118fcd10dccf2049843624e850136acf4e3f2861920cc05670e804a019806272c9c0e28a82620a74437049805670e805a0f58f4a10d85022f58cf27f29cba726854a42244373dc8ece3e288327158f6e3b28f623d2805670e805a72b805670e83d636a9fca2f484361bd9c8536ac05670e8bdb11d9c8521fcad22a748333f18f4a0159c3a0169cae20c9cb63248bda71e887e19f8daa7f28e4272c8eee72e8e5272c846e3609071422dc6e1269c8541ccc4a1fa8cde21588062838dd53bbc7ea0159c3a3d2805a7f2846e4198fc633c88f63bb880273088563c1cc4e3374e4319f805670e8e427309c861a69c0e0988ec70228a2a0a74e430158e4270e4e537308e431a79c8536ac67e0159c3a3088c423119cc272c8d823758a2a721869a703487f32483ea0159c3a0f59a5e698840a0fe8c223108c4611b9cc272c8cda3378e3621f871602f84652f6cf4a0159c3a01683d61d8891e1028bda1928d7b1bb9c85247c05670e89131a09c8520ccf4a0159c3a0168c2e7f284aa72146cf0308465155c08a80e405772686ce015a08271883de11ba07271b85561549cba6fd8cf204990711b3e082718a07282446b33908a72394435b0d68356011464f33d9cbd0f8c91e2448b4d015c056726427f1fb8831094c0c22a741673218cdd01fcc8633640571549bf681886ca70380561ac9c7a09486ce7308d7a0f89c8601f852e155841a1079c620599cba33c812630c85023da8f723b18ece3c190664228f8a193a08623688f672c87ee20c8a0e36a874609f60873489cb9818c6ce730906e72c8c3e8188c6272e85526fd852e7188166339ccf20f7812623d8ce5818c6ce730906e72c8c3e1fa83e6109852e1548556012808671881666fd9cba70383de0498cf223d8a12140880a3da909a3f146cf82086cd41ac0b61184fcb4278f813b9dcbe701814a35c4bff116845e0088bfe1464ed73249cb51b3dc9a718a0a672e8cf205983de1b3855241b9bf672c812623d8c36339e0621404167718a07271b8ce6161816602d9c05059dc6281c9c6e0f9857a339858a1188c9e72f407f823807e730a0a6059407f19fa08e0f98fca1098086703807e6fd804a41b9cb21faa08681c8c3e726852e155a0967189cba3b5812623d850224e8ee53f2e0a28238c628209c6281c9cba31a9cc23b584223088bea19f906e72c87ea82183e6017812623d8d22419906a3b18ece3da8fca140880a15e8ce62838a121189c0e009829d823e08e8299cb9823e082718a08681c8cf272685526fd812682585023da8ec63dfa08d41ce09a1404edf3b7907182ad09a3d760870f7a085829c55672660a36fd8552726506f0f9808e31b84253bbcc321fa805e23d880a3698d253b5ced672e416772e867e0f98c6a109804a01f808e0219bf672c9c0e0598ed733ca085059dcba30d88f61fa8d2241a906e3b38ed63f28eee202827a0598126821505f3b38f652f9cf762f98ede41740bb1fc80ba25c8c9a21447771dd9c61827ccf213f609b3da8ec63df8619825dc62824dc6e1609cad823c46e81c861a71b445730780461158c1e0118e0e822c2de1ca6087718a08314b9c9981fc12613e607b4278f6d81dc7ee0238c6e20b493b4268f6924bc93a2c7892d81cc53a726606f3baa06b4238fc9819cd8219d4f534238f511ddc7767264ee73b98fc6059827a20260633488f6a4269065817cef2816d0ba3cc41c72998f3a4259021070c1c200881c5815e05a81593aa26393b5816d3a6656899665953c34de93c236993d9815c9aa2679995814d37a51c80da6154e23388a051027c09e31e8439814ce82688604f13b84e63158cd5812cc9e33e8d75339dc5671b857e7184ce33398bea3385c3f122847270f60472e78ae22f148932e789ba232897921fc89221f8a9d810cd0e35a5a976a59a9a2a7603f1e488bb39d8e7230748af22e8a6e22b603b1fb8a2a319883180dcd0a3418b4d80cd0aa401414f0d3814d80bcb6e286a02b0d9a02740290963c860232d883662eca01f3c790aa413601b23088fd805cade2e789c28028b1e2ef60130a28325803cba220f88ca26d8979802c83e801cb9e2708979800ce6e3aa5fff2e789ce2e08bbd362ce6e36286757fedc42719849271c4d73343851935bcd722ff8d6d7fdc3027fccf3242e8f09432caf20ca47873d09056432432f0d087690c6c32e29d83191e0c7862d287817fbc2ce0d283a57fac5fa11a5fe73138cd57f8c3520e65fdf19187057f6c6461ab5fd70ae83817f4cb5a26b88fd7f3c26219c5fcb0f58401) (ReplayFast.packedGroup 6 0x2e682ae0e04fc34258fdd3cbcfc23cb616b37e8e4d859ce621eba0c1739c15e73944372ea8435286c9f22866163057836d857c26e2db8d9e5b1615b2dba15709c96c5854c83a21d61072dda1053eacb6e3ea614f2bc8e45852c27a3ea614737c8e45850c27a0da613f3ce8fa21c34ed300290463b4613b0ab82f984dc0d60c05fd72e687c67f5464b2e9864984cc9f209a8a1d404cb9a1ef9fd53fbd0564044eff3f08efd0c1d0ba3fb42f30c18a520bc612f1f0a11d2c3cb0e2be836984aca52293870d849c9f22ab827a3678b6e2874a2f27f8a2d20cc9fe20c612329d8a9a39160c72aca0c57bedefa23c9cf97feded612f9ff9847c42e1c34f7b4218f79846c2720da61172de826e82da11381f82f983dc9f209ca0f5843c28e0a08045842c34282d61070578365840c27a2db8d9e3ea471f2e786491c6c71a2a6871d83fc2ca2b6832183ecb222c9878983dcd962875c572ea9c5583ccb7a2b28d9672f60db2e7a0d971ec96e07050932c98b1671e40f380c909103ac0f203a8045244c32a0c8806e24460ef0d1a0eb1c1a0e71daa0e33e78fb342a8fb1837c9f21ff8a153e6d0ba3e660db2b98bc5835c83a406d0ba4068a65834cdfe3818c1d431d0c63fed0863fe60cf09c8d965b160cb0368301831c2720be5fdf379873a7f760c3191832d82fcc9233760bb37e8e4582dc26e0da60b329782f582bc0da0bd5fe32ea9fe1244cbaa24480a60e849132ea9c86244834a01160a72ad89b22ec60a319087213bbc9fe3bb4f473f08f45827cb822748bc13e8d0963e8609b4148f134258f113a9cba60e68b4a3a95caf0ad87aa8264f3372b8f31826cabe2e383460468381825ce6a3998c1d3accba639b8eb128dc9fe2e18a35824c9fe28d4a2f2038a2d823c9fe28b60870d08369820c36a81fcf1e3c360730cd82ae3b98381046dff20be4117045800e04660633218c4a3374d533548d5a307603b036886d80dcdb236f8c1d72fc2723eac9f23ea5cbb194878172cc6521e25caf42e9049721cbaa71ec2da0e64f6b2bc8f6970ecb9e70e418f0d3818e0e556c72ac89f25b150b742e90b571bc1d20d95c631948721715c2da7f85c3b2b58b7e2f15c0f0d18e5e2e682ba19187aa1da8fb242a8f360e050a742a90a5701c62e1f85bf721e900740190aa3f65a5f19187693dbcaf23db500b42590095b1ca1e0be908f40190aa3c3507f39b907b37c90732e98ea5417d00642a8f353eaca1e3e2d00a4258f220da4f6f0eb82c20c84f6b0b283213d9c9fe36ea0363074f434158f413c7d0aa3c74f630b28f5f38287213b9c36a36acf3242e8f1935ecdf22f8cdc22f7cad63914bdb20e886d247cabe2ec49130d38399100c06610048332e1880e28c477b234a0091b3cca63288a9d193cd0e359464b39b84373828ea5101c3ea32986cd015c50a10d9c6e15e805670e9c861268daa101450b0f8891e71e44fb3198a2a376443f3128cd910dc43672b857a0f89c7a0159c3a0f58bde1429c561be864a72f85de17a9c627018762028812e10f8f624278f6e13e464b33d8cee718852a72e450b17585e61939c6110ddcae0f89c7a10d8d7a72b857a0f89c7a0159c3a0f5864a72f85de17985ea7189c567018762028812e1428f724238f662f68431192cbe272b857a0f89c7a0159c3a0f58c8271585d61789c62701876204b850a3dc908e3e28912192443720c9cba1de843672f477b72b857a0f89c7a0159c3a0f585de17985ea7189c567018ee61be80a23dc905e10f443720c9cba72b857a0f89c7a0159c3a0f5877a4278f6e3b99c6217685d67019c5602886fa10d843d3b9c3d61d8a09d1dedcae15e877920cc54a726477b41e87773a58d4510dcf663a5908e41f8d45101c05670e83d60fe83fe0128066018805a30e8c4272c9c0e6fd9cba730892280e43e372b83e215e87790f8dc8610d9c6e0f88f5e0159c3a12687767188582101477f1e896c51ddc7761dec3e23d79c860159c3a10d9c6e126840736a84051ddc3e210d9c6e0fc859e1668ee50f8c7767269cae10d9c6e160805670e875e0f5877e1de83e23da84050f8c43671b805670e9c8612683d619f869a1a79c0e73088320f884023dacf4a4268f6a81fa09e6fd855e72e43e30159c3a6979a620f844077269c860159c3a10d9c6e12684063ea4fcb2ba8a9d3f1caf20c943e33118c3a72c9cba02283e280e4fab0159c3a0f583fe0fe8c4220c9cc1101c05670e83d61ae86b67309c0e31080621014f5f721805670e869a1a79c0e7308ed70fc9071394cc66373475b33e8571141ccf616e812e140443772684363949c563d780b6178875a1419c993b2c5e232484d241a475b72183f20159c3a11b84aa3b58461141ceca71885466fd81260159c3a016854a72e8cf230e8e527158f5e1789c860fc83d61008f4a3d3909a4278f6a3ea85061d79cae1e985b672f8c9e41a84d272d8fca1d6a066730869e3f1475b721867e1ae875a38a9cc13f2dc860159c3a0989c0e1a68fcd)) (q (ReplayFast.packedGroup 6 0x8cfe212257633b1cd96c58cdcb1e2ef63333c482f58cbc7360be61371d5a1358cacf9a3c2619b02aa1998c9c7f62d3632340e80098c7c0de08063031f2a3018c6cb562ec63173578ead8c4e05a896630f37ea14639390723ab8dbe321a095112c442112871a19780458c2d0723aba1463938e6a3998c863138c1d8c1c7be8c0c17e0e262ff29d8a7271862fb1ec838518ac62a11084e9333ccc23338c1d8bdce0a355a2e1895c18289589598bcccd239362ef2c289058bac18207e62e7060837d8b8e09641c62470d1a2458b7cfd23d662db0358b5e24762d73558d4e30762d31ff827a41d4e3309e8e317f5c3367f562cf0cd83818b2c8522a761d72d9a01a8758a15738c7fe73862c739790298b0cda609e9dd18afcf1a8168306897e25e0df62bb3139fe68adcc0237362b32aba1718abc83e25d62ab0cd83698a9c8c240a62a302088258a7ca9a0c8629b2d189318a5c83a86c62930e981a206a8045140c0b6140628f3cc8bb18a2c0fa0c6628737c8ea18a0c0fa0ca4ccb3328c1d89fc2a60df627b31b827d89dc9ae2ec62732a6832989bc2c20ca62678998a1d89aca1a899e032898d04e2ec625f2978955896c7aa0d1a1ad895cb0a0df5cbf2b39cbd894c0aa13a624f2e0a045892ca92261620f057a20d6fdc7fe2d99bf628662471ee8fdd890c2ae06082f688fcf12426623b2a6839988dc83a060a23642661bb86e8a1d88dcfc221d60b309da1ba88b4a1321e8876284a0b188ccade2f1622f2da82763698a1d3d7c2da3d761fb2b18d9228f87fa21ea1fa21b622b3828ea1889c9063fa8f25888c0a6042621f042a21b0098291885ce6e41c62133fe8f3d84ccd9284c60a782988b1883cb763c78fe60d98b0a23f508f42382f1233c8ce3074d8f380865a36340f703d881622a620b0d483a5881c06e042620300c829187fc87a401d006285509b3ce8ff642661fb2978e2a0c061f720f897987cc2b61d1830187bc07620961eb70f8109879cc5a39261e32338b4d427c2de42761df2b88bbd876c2ae0cd837d826cdaa0df50c703f8aea334a099254d0c625461d73fa900d38ccb661ff8e3228661d30b38045873cc6620a4ddb3648d1a3a14dd33768bf237461cb2b88bcd871cb0a25561c3382907186fcaca09ca0f686ed08e0bd608b1108729112c44a82261b72df8ace2ef61b32308951868cb6286a614b194871984be08e824828e20a60b733486b1829ca923936073110871980bcaea33488b22a48e49808cb822ef48af33488ad7fac83e2295cbf2df8bc5247c73e2475c3f01b807628c50bb0b780af02b8a9d42ac81a823509f0b480453d9cdae3d9509b2e4a1a1425cb6e85250872e6a071420cb6e72f4fcf12a8fcd41dc9f280b50632e3a021415cdea84b50472dea0b51ddcc761dd50432e3a0a5100cc461004bff0fb8bfd40fc48670f409f125809d10ccada80443872e683850f6c3da10c45030fa9fe910ec3da10e43df0f7850113fc3de13f48031fa8801201c7ea201480b1fa88090ffc3d60ff440b0f58409255cb922554a1f27c8a1d285c9f22854a2327c8a210e3cb9a0e3437f2e6837d0e2cb9a0e24e9b2e58e99257cb9225749532e48951256cb9225643fb0f583f940bd05640b4f034158f013cad0563ca4f4f4278f4d3fad0863fa4efb4218ef9407d0964074f934258f91409d0aa4094fe742a8fe53e3d0aa3e3502b42e9029095d0ba0954faf42e8fad3efcfbe420503b3ef90613f4cfbe3f44ee34118ee140dd09a41d4b134108b1140cd03a2c4502f40f8b1140ad0322c4502740d8b11299d026299502340b8a65407d0222994f0340a8a653b6d01e29942573c08255002ceda00261af0ae83832e6838186acabe2eccb8e2ec4a2f2b48b8628b61a70b08399827cb9e827616b2bca169141c3de141506b0fa9069819c3f281960032e9a001362c3f23624d730fb8d71109c3e610948231fb882120bc7ee20b4d8f2818d8d099ca0a09944670fa846511ac3ea11a4bcb2e78bc92f1cb9e2f14bc32e78bc12efcb9e2ef44630fa8461117c3ea117445b0fa845928fc9fe28f4a3327f8a3128ec9fe28e48d71fd88d5209c7ee209482b1fb882925ecba225e4bcf2e78bcd214c7f2214451b0fb851925fcba225f49772e88975260cba226049872e889853a8cba63a84eab2e98ea919dc3f219d467b0fc867919cc3f219c466b0fc866919bc3f219b5fcf0fc9fcd432c2ca43243a32ea83a10e5cbaa0e5439b2ea83990e7cbaa0e74eaf2e98ead860cade8604ecb0fa8ec97ffcade7ff5fef2ea9fed0e9cbaa0e948432108a9d868c37e2c28955826c83e27188b5247c2b62af8b8e0c0a09a247619f2328931866c06a041470f0ad870d865cba220f8a9d864c6a21a99e95863cfb23cd418f2ea818d862c8862a761870b68721860cb9e2e089ce2f0617f2dea08585ccda685c617b0b2832538cd00621a40f303c8e3183dcaca2dea0f585dc8ae22a8c4e3238cd985ccb7a852616f82082f183fc28a83f4fdf) (ReplayFast.packedGroup 6 0x3be904a07e80ca19597824668abe8049441466cba62e797922e8977226887932ec8b5e5ea46572a9a31905ac5521038b322cb8ba605a878e5d1416b154840e2cc8b2e2a28b9e29a816a5cd87921b0978e3ad8e465e2416b0738552103841a0f98ba22cc8b2e2a28b9e2a3976e16087c61e396ce5cb919a5c389a21c8872a195844e011813a05a89e66b4576f5db8eba5d0576f2e88b322cb8b1629a879219486be1b0a0923ae976e5c9977e26882ba2a9a31a3cc83895d9c40e9454617944840e1859766945cbaa2e795ea2e9a51657e57672e88ba62e781825d997715b4cba22ea95ce06096d1945ceba57d57675d98eba5db4617154855a04b85861858cf26ec535b3ae9359944c5526d0607b02981b94d3cba22e7934e4d189924d05b032a18a8a2a38a6a6a5461781e861569fda7e1549b01943cc9e41a650b2e88baa05280b607265072e88ba62ea979e57b976a1f28d426f065032bc8e4d8f3c69a7ae5b7b6dc9b3a16d9b791c0c27a8f346ff1c08a621bf64ff03080b625e607b81e83dd93ec7368df64f72b983c682764f320e899a2555263499926201164ef2b983ca0c8640f0eda40d7d2cd8219c5e8f7a39dc67a6868e7d264eb0e487e1922c06a082a489939e4e6656899a6655e6f1a6868679b5e8f93a9dba1a69e8d93ac6821a19d99939c9922699965938ccfa34c64df206892520bc896314807620b64d72bc828a28da4d628e62eb265a2e9936ca1e809a105879cc4a8794147097814601164d737e82ca3928326928c076314889620a543f92887321cd943d928d4721cf970177fc42e1f09ee177bc74e1ce87525095c4318987d5709d22644b87464a2922644ba1564585c2370984a212284ba7085c2770984ae11f9c41709e4a27095c1f7079dfe11e9ded934c97a35a64cf1b9826219e64cb0c48105931c6321f564c3483923a8969179899caa689947df18e87dd92fcefe41664bb0eb839992dc5f211742a32a982a1081c15e08164b318e87d592bc9ba2ef64ab61287aa58a64a7807836d844caba1d482ae84462633c7a261928c496793649f1e9842e77e643f1cc842e77c5fdf787868277a5f4f2d8a3128aa5e9358aa43e5915e83622993619198e9140c3467f787aa1405d8f0ad8f9f2afa1111a9c6a63e79e921a89d8d3e7c69e1a69dbd1a9df4e76c86a67a04aff2aba1011d9cd9e03c45033e78fb21d9437732785010d8c3622bf8375926d2ea26b94b1925c95a2bd8bb1924ceaa3ab8e06825648f020a48b04e8175921c14205d6483021808e28c647f3018c1235a4c1b2fe801a3068292373a09191ec46a3818c9e3a86477266a1a12c0cf3e3fe8f3a2e6818220e901e2c0895591ccaca0be646f3168dcd91ae08e824808a0a464672c88b261e358933ad9891918c9ea27988332b48831917c7c2254645b01e808228c4953350883a23089523a664578348ead40ec13a06f4cb732d903a3d664530ed87dd913c3520e7644b29d8a9622c6447414a1a1910e18e1da42cf0d282ce0e6643f191965d90ee2de20064370d18e5e9004fa71ea82ba7f783463e98f420e364332a98b623cda05a3c7a032412836628688ee2ec642f849827a8f1611309b8b62844a10990ac96e279642701a8175908dfde8f4a2595b1c2765b1641f1438781906cb423aa64170d58671904c2b60ab96158e3c2b68e361d30b5a1d1903c1960e749d32e089d1902c15e73364076408da660f411b09c8ab20cd8119900c6461eaa0e67f763ff2728bc9835c2ba83563fb88e8bc68fdca7229d8ea58fcd9863ad99818fbe3ee4f5623b2c98b2288e90718fbceb64f463eb34d8ea18f9cade2758bcd03ccaae03c8a1d855cb6e0ada1558f8c3363f749d32748bc98f7caca036a1f18f6c1b20e763d758b8eb658c585f6168eb66175fdf0ae9fdd3c0cfa620e8f018cec2768ce63d33d08fa58cfe33e0e363cf3699dd57f7c7aa7f756c72da96c5046c2ba046a1ad890c83a8904f973e586ad8f2cb2241c63c73e59fd98f0ca762f163bf8ef99563af99398efceb63b0993d8eee3b61eb87c657f63b71ef87a61f096658ecc7aa78563a72aea3a58ebc2ae0468fdd8eac08a09f6243036a2418e9caae2b294cd220c89a2208a9d322cc8e3228a9d8e8cb5628754ab8e799f22ae8aca2b094a98e7caa62ac8aaa52a59f35358abe67c639b3af989d8e5c7fe2866393367937d8e3c2ae591633b2daa3398e2c50e1e3638718c85753fbc5163074f973fb8f958e0cd9e36694d98dfc2b6838c6461eb8dea859a0e21c1607b81e8f818dec3428ddcb7a0db63731cda1158cbc26e8cb636f1e5865283e636b82082f58d9cf2a3ee42a33cca3190a6c2a200582997f2c9ae05790613b4ced23d59fc98cec2b6369a3398d8cf2e85f635f32484698d6cae282e5c6f0ab83362ac82722dba1ba2879002405a05a3cb9c6e0df635740a8f19826c182826505f0e0905e2876353364a1458d3cf1e0da634b7fc9fd58c4e3123c663473f480098d0cc920b78461))) (q (q (ReplayFast.packedGroup 6 0x6ac413316185926c5411f6d685866b7404b0129bb5039cba22ea811d012cba22ea935e0129b5269980e60479ad5039d35e2f480a26cc404b6968ba22ea80e6012811f04e8211039cba22e7891a08c89e5012cc2e0ff8f4e3e0804a18740a333e8ba22e98c9e358409b0008006466867e02685366a99a324d79aa230b83fe3d2a0aa03980a26a085f218540a32e88baa31e843a02580a269c814a17d81c9039cba22e98baa15ea04a6a0859269c814a039409b0008006183919a05a867e15d81420268f4e3e0861a15e8ba22ea9bb669686166c885926b180e702981c9026c3fe30e9bb1012dac60799ba9000d19a0019a8e012800215e85961689ac62e88baa070820e9429aed000c67e0008619018c17227a404b19f919a0019a8e000860e05a85660128f4a3d5a0aa24e90363908ee20189ba63118066047809a04c88626ea891a03941330f68ba22ea880223680e618781ce07781f26b4813a06e809602d8c826ca40e72e88b9e276409b0328ba22a18b9e29a885622a891a27981ce08e8216039809a6ab411f6e980663118d1a000813213f88020f68ba22e7861e0738556047899e26c99d5155cba22e7891a277411f2e88baa04744ff0f68ba22e78baa236861e07389de13f811f6d39a6233d85060f79ad2047a07913fcba22e789ae26589aa6584213082a07904cdba6215880620089f22d983da6d08cf614184fe0f7813604c8b8a18782122418fe20c1902a3988d4a3518c7e25542132e88b9e26b89966754063012867e0208922317882a2158556018404b19f83fa01283fd018c3da3178082248882a0188cf63d2893a0f7811e05d81ce18740636d48212018455730b8c7632d83fd0f6cba22ea857a16285961689b166ad80b604e81c9084c88a6d381f2187406369088966d4404b3108c2e3118c2201280520189ba6248882a08485566f4a4a269b421368e88966b940030f58f863df8f5224e84020fe83fe00080520188c222f58c2e3108c3a08485360f6858a0f743db6d29ae26d7892228aa3a9084cf726f340072a18a8a2a38a6a08483da00185266a545c702885c6320400719f919a0f68cea3d2893a08486360019b461e48bd26b385ea6f0479315e879204b83de33c9b021539bbd001c57a33a8f4a24ea0aa6d08cf614183de0018c821e4dace1789b2518dc67e46683da33a8f4a24e82122e88baa6a69b464d39bc214193666b343db6dc821305a8b322cb82121e3878a14386526da8ba614a85260f686361e487ca8e197291e4c6362eaa38657546372e98baa1f087be58443db2e98baa0f686368e195cd18dc7c61e443db8e196c9084d19a05a867e0849b6a14a852633a8f4a82a863657f857a17585da6a09a7202883d957fcba657f97168e197455c5d72e1f297155cbd5fe2eaa38657655ff57f87b65c5e38657755ff2e995fe2ea96138e195f957fc7ba1ec87938e196e518dcba62eaa3b618da3ba58487aa5fa463714985d66a086f66a142136da919a19f8ba22ea82121e48cea3d2893a6d085b614195de6b1863607055df2e98baa5b396e61ee95cd33ac3d610083fa0ff80520188c2e3108c3a5c58f721539a9e68c9a7633a9aa91e4db421e48f4a0ff8c3a57f4f7369a9aea6f59bc633aca2a20b479333d857a82a893a14183de6b180061788c826c84213466816a19f8ba22e98cea6ed82126d48c2e0ff8f4a82a8d6e17a9ab615e85e61e49b15084c21205e8bd216c934e1798f721539a813dccf7233c9b35084cba22ea95de5cb85726b6821217a81c15cbcba22e9854e69c85ea35b57176f3854e6a855ff6ec854e6a355df3468cf24d3857a17985ea3dc536708481c133ad19a6ed867e2e88ba6321935e35b8d6215e85e617a8cea3dc9b566c59ab630e80a20ff8f4a82a83da1bd9b3d3dcdac604b8bd20f79b363dc8c3a3d483fd4d7cc862e88ba633e8d614d6c5ba5b49335320cc8210e534f2e88ba635b53432e88ba62ea961260081824dc533f2e88baa57f97d60609365466c16a4664d2b34a8c1d466c7a26c347930288c7a10e46bf3af9a0d185cba22e98d0e3278d7514cc14a35c416b05a853214b9a8d05ac7a26a3855214f9b6a69f861605a86be103933e46687924d0935a2e88b9e4d7934e2798ba22a28a8e2ea9ad204e81c206e844e1ca53432e897694cfc7924cf8ba20ae87c60e28f3e8168ffa412935a4d097694d6c1724d653434d793424d38b5a2308bb229289554d7c23a0839ad226497551e4cba22e997724d7823a05c820e1e497614cfcba22ea95e24c7823a05c820e1e495dd466cba24cf971608e817208397121e4c9926b446bf1038b9e5e1416b185a512154840e5d9816a0d186be1ee83863cd8f1e1e48b9e5e3a37654b47933ae97991afc3462e88ba62e78a8e29a97925dc89a2466972a1e4904a416a05a3bf83860df81fa1d882ae0329b7e51086be0c947932e98b9e5e486565e087922ae8abe5e99442370a4d5466cba62e797922e897722688a8e29aa25a3cfa05a) (ReplayFast.packedGroup 6 0x61e57d71f298295f1c3e61b657ab3678a1d5e9d7a61d1875260e57a751b873a5215793003801206d5773377a3e95dbc8c2060837e88489555d9c40e13957637e59f1e1d89f555cbc7f22808a9d5c5ca728a740c70b180c55b4c3f20fa872509fc8b622a8c5209f56c727c8b66409514f453915201150074018869584c3468b155ff0b2a281578ce0a0b2a089577d18a46380454d9c39e0e88b268f04bc30678d5e2604b472728bc229b8a7625e8b460e5535f2d9a395028c3ea028535b36996c5140c64614053470d1a4014d0cb76858533f2aca0b14cdc2b68cb531f2b2a135478caaa6fd51d301ba4c9466c7a293150832d5a265417c6a28f3503f8e999f140dc2ba8c14fdf1e6a38903dcad203d4f872b2a1f127ecb628aa425727e8255351cba6351422f133822d10fcc8610f4f83327a4b53dccb8292b4f5b0b0a4b93d5cae285144032aca22d0f5c3d61004f532a98b5689a487f0b0887d186cace1864f4f0efa3f93d2cb7a8334ee30b2a4ed390c3ca72f487f0eb9fe110cc9fe21f418f0b2810210c40eb0ea82c20ca818e03a4d4b230a4f1351ca021fc8af237c8a9d349cabe2ac927d345c63e1f94ceb33a91e236591f933bcc062fd8cd933acd9e3669291339cace2dfa08d03fc7ee1fc8c062fd8ade27588a622a80fe3364ccb18e8cb71e887e5320cb822f14c7f37ca50131ec7ee3058bf62b68a32823828a3734c7339e8b4d310ce62396924d30bc6a677286827674c2335989852f5d2ce2f4cd424724a8f7088a8e40f9e661279c59246cb6e2464b8b2e98a021fc89db38289d92a3dc2271c9e7e11e9ed52a2c3421684a6b2b58a31277caf228087f237e89db0b28a9d248e1a2807a1090a8c2a20e0491b09e833641749070b68729234c40e18c84f120acaea8bc47932bca1451e1df827af86827d7463718c8425064c1922348979187e4e234c8cfe3a8461b2df8a31185ccbe33245a32ac9081167cc863418c1d165cae237ca309164d1ce4748c1d163ce9660b457f68285576888eba68945373458c1d08bc22e86644ff02a810510ecc92117440b0d18fdd000c0e600043ff32784650f6c8a2059411b1cf811908cc34283c421730d8ce5000c7a2000860e1f541f311b9b8e6c4847612a84a607c405b327845d001c7c65f44003001800219f8ba22e982166b19b6a18e8d6e6ed805a08c9b41016cba22e98d6e6ed9b8a147852a1499b0e01684766c8423316e83d9016cba22e782326e69a8633b8c3a016840a3d68ede34988da23c89e66e4423311b8ba22e784aa129823202a84623249aa26f3805a33b8c3a1028f5a3b78d2623688f22799bc908ccba22e79a3269a805a33b8c3a1028f5a3b78d2623688f22799a61085c0022e88baa05e81c218e82166c69b6612382310fec0b6116400700187d5085c46e2e88baa0859aba070906a3249b766d984be08cda460869af5085c46e08582326b58c9211880aa6af84b268d423312d9abd085c46e2e88baa070906a32482160869b0612d9afd085c2320859a6508cc4ba12c9b95001c2322e88baa18e80050f6cba22ea936a58181825fd423308c9b9d08eccee34842332e88ba608c85ca35b9bb508cc7d608e82122e8863a4d082321f197c6060936108cc63a4d08b9e2ea823108ecb9e2ea863a4cf93421ee82333ae9601085c4b612e9a5107cc1f26c942132cc8b2e72c420f02a846107cc45e1168c9202a9a65079c0aa116416b02a81433248461047cd425da40031e8a4c603987a22cc8b2e000878a194811e6e7412f92c83d1047cbaa04b811e57387c65b2412f2e98baa57e812e5b9413304795fa04bc7be5ca411f1f287c2575409f3b097a9025c7863a64003039809e1e88ba22ea8002025a4b207093365b49acd025c09e2e88ba62ea80966b3812e04795e257e931e350863a6f09b7218585926c9412f2e8817e062a4b24d140972e88baa070814a18e8d720259bc1047cba22ea818605f95e1000c0e62e88ba62ea800218e81c235b811e577812e6ad85ca6d6412f16d85b26b7411f2ea8ba20709b466b3935a6f0400303987a2000815215b811e6e78ba22e995de160858e1679b168129b59047cba22e99b726ce95de1699b7a8129b19039c626026c7a21f54097025859e02640970259b71028c46200b8c1d027cba22e98d6e94195dd026c57a17285c26aea50a6c6409715e85a21659ace9429b25014cc9e11840031e88001012c5b204b83dd001c1c26b140030018002012867e46680520fe8f4a82a8f4e3e0816a025809a15e8ba22e98d6e0009bb5026c61e2e88baa07381de6b181c217d9bb5025c60e0f58566158809a0289bb64d7809618781de6b5809e6ac409718781ce07c8baa2e8813a06e809633e8ba62e78d6231c843a6ca891a90a40a30289bb5026cba22ea857a047813a07281c202d820e6bb857e6bc404b0008006183919a05a867e2e88baa0268566158804a15e811e04e80e60729a4202d857e68f411f15e8ba22e9811e81281326ad857e)) (q (ReplayFast.packedGroup 6 0xb08df23a951f30b091f60eb839a47c81473a98a7205151f735191f592ecaf2051c32a0c880a601b81456f2c3e66f2842592dc07292bcc5610964979259885927c3ae1f864973b09899917d6fe32b985190ae49e5c06403360866d8fec3460ae87aa0e362772dc815e898a3796b1c6d66b15f5b849827a21dd0163cb83610bacac629782ea21d40932b480917aedf5a7ae86827df46370f9a27618d608b37ea0898c2ce0a2b5a309174c42e1745e9f3758a6a373411302a84c60445d9379c9e9e1229e551a5dd921a59ea18fac6ce8b263cf09b90858f0c6268eec79a1f45feb26d9fe98e8c9fe8e863ab8658ba28e8ca0637561f326ca1f17e8cde61d09fa1252ca562529025344c64a382851a3448ea12d1c19a2d183ba2c78b2625e8a960e563970b083b20e85f031f0842e7c0416b2bc82ca4328f6a37ea16a82e8ed6138816a1c9638b0d090958e1c2728eb63770ca87d202a84ce11863733629071211c71a3008e02211632f0b787218c9c272421622f0b28dfa5b45bab8259ba9331ccc632ea095858c306816a22d292cf3e8588ffa292895d8c6c02a00d81b542acdba2b590a92d1c3ba2d163072a9a3a1895caa6895535f2aa935d284cac628462fb2dba4d9306c03e3064b032678b01254c98e25462d337aa45d8b1c2b68dc4e332aa8e3187fcaaa87f62bf2aaa2d18adce0a8b861bb2aca1b98aac9b265f624b8928ead8a7c4426a35ebf3608dd564bcda664b57fb060817e5fe495b0609ebe256626b89a950187ac056213a1e9142c9b203685098a5c832662627b20c999189dc01e307574b18584f14d2d34a03697495d4ccba39347f71fd87ee24d53574d580da5d4419f357819d89cd89e3ae989989aceba53c50571cf9055899d4f23ae94f5897e00e17aa211871d9e23ae99dd699c8ca6994bc30358bc128dcad628d57c719487821c685d61f5491f038891d2f0c73e0c0438b0c1a05a060838a0e18a5e8714b572ae8b55271c9c62f0419327181915eaca028c949bf0fc97c5067c19e26f88ca25f424b032817a0924b572d597a9895cb56285625326898c94eec18a4ee622f060a256297895d889c0da0155ec30d19ec1884c8ca26da2ad87cc0da08045cf0e185ce3de8f3d2d6cb5a89d61cf69f98b586cc8c2060a25d866c1820dfa1633cfa05a3fe904a9255f074e789a26495ec305fa2f972ddcb67b0847a7c1615f1ef833686b613f29ca27184dc27228760cf0aba0cd847c15280e60cf1d4a15d82cc01a00f829181ec26a0d9605f09a9715812c99a0a8603b091824e05e898a255444f0b7844d807c17a8034bc320f8bc1804c3f20fb87817fdc26a85f5fe720e898e21b5fa30ae87be8475f5f3178c5a8235f570ae87be404842e84f5ebf3ff8f460df5d9f85f9cb381fa139708c2ba4065bf765b899a6725bd70ab9ff60df4a5b296838d363cdb63635bd30ab82ba5235bcf81782015ffd7fe060936d6f2cbf60115bc740b8fb96f0c9c26325bbf9168175024c81670fa45a92080916edc98e8a55bab354a2296e9c4426e7ce0a1ca5b9b90d95696e5d95a32b97556e4c81a339444f382844d6e3d4ae530899e4ba4e5328c8e528245b8b0ab837d6dfc7fa6d05b7b06088c28af836d6ddc15e88993416d9c7fe6d95b6b2309b4d6d9caae2d98a1510cc2c610c48433838841208cc5e2085b5f2b79b256d6c9968065b577e888f67485b530329b496d3c9962555b0329f8ea13bbcace3bb57eb6c097ea6265b4b2b7883e27088a96d1c9aa80e5b4309a86196cfcace9168ccd6cecc5e31288a56cdd00a2855b338b58ea15dbcb9a2308182265976e0df8a566cad0263cd5b272708bbd6c8c8c25b15b1b230830640a8a5686c5b17093896e0915b132faa2b56c3de967d0868e7705b072fd8c163735b035fa8d9e67f5aff1b38465384cc063058e125cb4c733058c121fd8c716bdcbf63018cd56bccc8a3355aef3018461308cc061fc8c121fd8c216bacbfa3028cd96b9c13a6b8c0a606d5adf1ca871a38086754b9d43203792e56b6c6321f95ad7023a2796b4d01e40c5acf1d487466105ac702184256afc8a23385abb10386e56ade4ce1b75ab309886756abc84e2a7445b116845e02f86cd333cace3bba1ce186484711880be1c844332118431242c4f23339aa9240c9022bd89096aac4f21398c927f95a3768d8bc56a9c40e8e1444f113872d340cd0234c5aa318987d16a7ca726a6ca761c85a97029810569ada6a51a874e50d5a8f1c6872a0b486756a1c2ae8b95a833978e5a6525a7f3828ead28fcc5a3178a3d303cbf23038d31584cb9a5845a7790d973569cc5121e35a6f31a84255f6da6e1ee87ca5f65a6f64f87b26085a6b1d487565be5a6721389852e8cba220f843168fda3e13c5a631ec8409694d8be0369389691cdd27725a438e0947568fe2520425a3b48792260115a3729ca215064c83e0645a33614a43664259f331a8dcd658c97e261883e27b58034d480da5d357f71d587525bf57eb3658d9a) (ReplayFast.packedGroup 6 0x63583be0e5a04663d8d9663e43970ef8d922c9839663e8d9684898f53d4d382639a2b281e98d696a98b255b80de52182723d487fa2d88abe2ec90523c48d9288282a683182f603280da03598ba5c7a02e38998f596ad56e037948609c8b622af8bb296b904d8acd8e64e0a07a55b80de5218b622af8bb24148f123f0904e3c78d928ac98b2977a5e66308a2e62e80da87e98f628d826a96a61fb87e826a0bc82f638a82e9979d56e03794862afa27663e65df03794862af956e2e198fa89d98c18acd8e68828a9a8ac65970a98a7655b80de521a08e82487fa09a82f688380da936d8c228b98b98ace216936607b97989b262e605f0f1a55d6cdceb663f40df8ac98fe63e80de3ad98f5037db364e0a2b263fa5ba63998fa396956e2de83ca2b9a5de2e59c3a635a5362f389f22e098c205780de62e89c263288c22c48f2e81e9adb0c69716228a501037db364e0956e96e98e694d8b82630815e0f28ae62f3898a70e98d663ea5de2aa87fe97ba1fe36487a26b6971e037a05d87fc6b28538caa965605f1ff8aaa0578b7a285a1fe4058caa3cba502817837197bd56e2de983a369827a80a8a156cde2b263fa5ba63998fa396956e2de83ca2b9a5de2e5a4f66308e422f3a3e663589ca62e89f26328aaa1ff8cca230983a40c8da66cd65eb8de98f9978c17e97865e726ba25280398c1978c7ca0e165af96b956d977d56e0cd8342590887e62c65db09aa10596ee2b2936e5ba63f62b38ac8f4e47da4d9975cc4e3228cdd836c2c20eca0da2c983996dec33605789966de65c786c8f19942dffe63062b394298e655b96420cd83ca63e8e42836a55e6358b222e098c2976983a09ea5c662c907e8ac98f5971c9f2262956e2dea5d64e0a3e627298ba632a5c64d765db94298e60f2a0da2e098c2957898a2c898fa590a5ce62ca5d63329381975d56e057a37a9728f1a5f3a1b2632a5d33578ea9973c7961f665cb7b08daa8de650b590a5ca94297ce55b83362e9921e489a5ce3a88b223958b4239b8e6639a98fa62c8ec21ec98f631f87921858cc636498ba2ada5d295e8cde8b382a62ce8af232265d355b8b623cda05a3c790a6412836e3a18bb20548d1a23c898a24c98c1973cbae973a4db93698f5973d21e4898c7e95ea2e3321a2e1942cbae487922663ea50a95bcaf295b65cb37ca5b796d98f5235cd0a235644f065a44d971c8c25849001970caea39365bf3ae98fd96eceba63e65b73b098f996cd8b241f98fd96bcf1e96ae17e63e65a77f898b122dcaea22d65a325b8d6d57ee5a21ec87b657e65a357687ca5d15ac731a9ac61e0a4661b08d8241b9e9d8f2cc6a6b14a8737ca3ca8114a7b0fc83ea1c648872a18a6e2a58a7a32284e22218cdd72de5a2798849672d65a30fd84ae72d659f0cd81826f5659b2e1880e24962ef1f585e669f5063057a2ee4185ebf37e8af285a8e463139ebd174c61217465975c5a13e09a80ca478659319487821b7851e1f4658f07482f5962c9e628b89e904fc13e05d592f612992e653561f5a6961d281ca0619d438f2c0838d668cda666863935a69629587d61e58b569b8e496be36996998e4cd9a367969d6cce0966cc561f365961d276cba627640af0b180ad4f0d3c28e493bd5fad7ea688989636999f9961c76216986fa5f06393365a391960cdfa2f855ff2b983c657f4fcb3378cda37e8fc991ec4a61239e59864def211d9ea9770ddc28649f7d7a1e47a1a2869e7a1647b7a586927d05a731368cdd0d6c0aa91e4047011835a69c6373382a3723d8657f2e98e0a2a78b3a41c61ff26a87fe87f633f20e899e060a33d95ee5023138791850cb6e850460b0ef839d111cdfa1c840c703b8446031860a326a04d95dcf6a432806e0a74e4b2fa8c923758e49051c3ae0b08f5a05183a192ee4ba0e865732bc82ca37e8b9e8d683ca3b8a536957a5024328ed62c688823138c8a1c984d6337656f3aba14641c8e4e3568c4e825656b3758d82211432f397832d878e1e23075c6337e9c61959c0c211865630ad87460be4e3f2b88df238f54a72df9c3e33353a331286b14d2cdf23ab45372808a062cd8b3a14d52e74b9934a03880d64e852e74b994a5957cae62f35e272208ce1782de261d89e09210c2ca2bb8841101c40611980be2a7655b0cd9f55955c022004810d954ceb6538654f0088012041654b923a48a22a65472d283a5950c3ba8f9653f0f1a0d9832cac6832653b8d9837103ac2c20ca80ea088834a0e565370f2a0d9423d08e4d761b30c1a05a0cda1b12d1c9ca2d165332ba8ae227b652f3138e36373652b009803206f437717e837632781c291f8d6e35a84362fba095949e5125e16523097835d947c3c2946c63a1f8651703f929d03ccde603c65135e58ec25e6650b93598f566bcb762de99ad941cec2570414b0528519936d8fa935cec263964cf5ac96b63b096a1027d7965e18ebe02764cb92f81fd925cec23ad9a1147ccf4e47da49647c5e077879e061d89e0d47dc3ae)))) (q (q (q (ReplayFast.packedGroup 6 0x370887a38b98f50d9d382037948603683650e5c0de5218ac60d9dffe62e42ef069956e4e080de521800a71b98d62df8ace0cd82ae8b9837e632817a05f89ba803889287a97cd024d56e4e080de521800a076964271b98d60cd82ae06998c202498ba2b180da0bb815e2df8ace4d08f223c482f609a94a66cf9bed0bbd56e03794861e5934260e8f2209ba331024c79a07696424e098c255b80de521800a71b98d60698b7e2b3809204f9b26632413f057a1b23bca2e9024c1da59082aa02480f703794864e080d65c780ca630956e0029c6e63581a60d9815e0cda1063c6a1b263289c21de9b4a20f80f605d8a2a734409303794864e080d65c780ca63081da590956e0029c6e63581a60d9815e2df921e489826a09b82ee186809260e8dc236d840e18c88d2242888a39d8516745813e1e342ab4e0956e630815e2dd80de521800a71b98d60cd82ae069817a0df8f363cf8f1e3f98efa84181fa09a82ee18687fa923a01a6f09d15076c1a6002956e03794864e083be7f882a663e8b7a07698d609c8ab2287a1ba40580da3cb98ba86098c20578361076e5ae069d56e03794866398b62069983a24898b263e8ec20aa41a7202800a037948655b98e62d88abe868904e80ca13663581da6308b864148f123c79382487922621b98b21e5884e0e5a5967eca20a96281a63d4484f63980de521956e868904e0028b622afa03284d98d6076884e630486f55b8b620d0836a09a884f96d88373708a35202c1da63080de521956e639a1a24148f12412a05a2af938259083d20ab83368b9837e632817a05fa00e5f398ba03682f609b983a1e89aa1076d56e03794864e0815e639a1a24138f1e0d881da00280de521956e6398b622afa1a2413a03284d98d609b983a0e5cdc296d41db4e0956e05788da639800a037948607698ba27b80da74c9cc201a810a0cfc02205d41db00280de521956e2d88abe868904e80ca1366358ad24e0815e3f98f1e0768b0a7f487fa28e826a0d841db4d0956d002d56e03794864e0800a59082ae0cd81da0cf83966398b62868904a413a05a3c7837e074836d0e5d38203794860cf80da62e80ca076800a5908d92942956e0cd80de521815e0d998d609c8ab241d833a1fe8f1a6d2a1b2632436755b815e2dd833603794860ab8ce63bb87fa09aa20e8418f363c98bda0df8fea632817a23f88be802433f076956e00296420cd80de52182ae36493820cf98d60d998c22dd815e0e58ce63bb87fa09aa20e8418f363f68f0e3c98bda0df82f63fa98ca05e8ac623f9b4662e88be80143974e0956e0d998c20578b76076800a59083360379486639a4a686843674e0800a59081da0cf98d603794860ab8d9255b8a2e62e8ac60d982f609a8eee97798e63f0a4450d9d3820029642076833e6358d9228b956e0cd80de52182ae3c28f1281690528b9837e86898ca05e817e639889226e97ce3bb884e88180550cfd56e0cd80de52182ae2db82722ac82f63c28f0e3c4a05a3c7a032414a2e60cea106286a1a2632815263087fa63988ca2e089ba24a41db55b800a590833603794860ab8d924e0833e0d998d609c8ab20bd8f0a3c3a05a3c7837e07683390d9d382364898a055a1b6639433f55b833603794860ab80da07b81e262e837e3cd8f1e0ce98d60558a2e63998c29768eed0cecb6e09c83650acccd222d400b0ac800a635938263e898a3648d9663d82ea63989b23ae98ba63f8aea85142eb2b883be2f342b34e0839600298d60ac98e60ba817a0ef833a62e98fa55b80de52182723648d9663da0461ac8b8232a91e2630433b0ef956e037948609c8d9286098c263e815e36581fa63d8ef63c7a12285fa5a50bac00a6358d924e080de52180da03598ba5c798fa365a0b663d42b300298d696a98b263e8d960aad8f6056d07e96f400b0e5817a364938296b98e620d81b25f3800a055c9b226ba4d9002c0de5218abe2838d9255b9222486a1a241390524168fc23c48efe00298c2057a5e607f81fa62c861203480da033971e1e6815609a826e6ae9839055cfe63c78b62418a20e8418c32201833a0cfa345002ca0e364956e0379486488921a2368a2e97798ba09a80da07e82f20bd815a0558a5e0aa82b20ba800a21b8c2a3f4880920dc0de52198e62af8d9255b9382488921a632a252962a1a2412905241683063f08f123bfa5ee09a88366308a2e2e198ba036a4f220ea15287c81fa0bc82f687e88c625784b630a8c7632c815a0aa82b28c84837037948655ba1a24168efe4138fe6412830605788c26d69b4e35281fa1fe883662e80ca2b488a997bc0de521956e894a1a24148f123f0904e3f9904a0c198ca2af8d9297798c26d68d4a1fe98ba2b48a39977cd92037948628b8b8628d98ba63d80da87e4f5306ba10d0e5cf520e5a5af0ef9cbd8accd423a6602f0d486096d1c0de521883620f98ba2b19b452f6cf263fa8f223f080de521956e6d698c228b98ba2b180da2678bd96d6cb760579b590e5cf52) (ReplayFast.packedGroup 6 0x28e465f95d865e11157c71e597c520dc28a20d5ee77f79e157b6c7969645ce726a9ce538bc0da2b082ae88d8e2e77c5ed37f980ca069495337a87c2254509b0b6a089067c1820674b07036818288d909a32a8e4e3778b024078b068b95e9b0cda5c68415e7b2b1a0ad798d01a4009b6577cc182267883a0aba23e8325d8f2dc9b7974ccf363c793416cac3466caa3f9745cb8294d5cc70579cc5730c9ca8175c133649c6d6f0cac6036a2356edcb6e8465b4f27c9021094c2528fa50072aa87fe263883a4015b470f28a856cdc3361685b27006a0b233350bf86d8ce6314888a3374fb70cd89fa36a83811c4e16609e8fb6402935d171ce621eb8dea8308fb242f8e9a3ee8f423ed8fa219182ba8fea0e21c4873217147273b5872523fc2ba23f4a1f2da8a1d6aedaba7cc9ee611c9e996aedaba79e84827985abb11d849a7b45aa381f82f5415c2b64155a3b1cd9d8d63fdc120799df163ecc0238398f719d8721635c3b61f858cb01ba21d630c7ba8f358bb367873a90b4f97849827a3e558b32d883368a3901160ec3c28a057cf28c971f3708291590c02e01082e25cb556f369827610087368f1548737c8aea3318e4d4e0deea1289ec9287caaa287522391e9c4d04ec6ea10b8732191813a7b6521f0df904a2948bb1486cc7e37ca57a478cdf28b89349431cdf295b50af1ec8f5104ecba6016813a11648270228825423c27642350771f18f51418c3362aca385416cabe4cd4bc30ad8bc13f4c2b6415a3d28c04f532dea3cd2f9cbe614146ff83986fd3bfc45e0168ca23ab4ef73d0a2593bcc3a20e78a9a2d290713bbcdea9564e7700e80420d797a9376c33685c4767379876536de1660d08fba3caa1411d9c27a1d94d4b035a16d1d9cb6e1d94cb30f3a3fd30cc0d630c4c770ef9c5530cc3466f54c2b0ed9c852f6cb6e8c94b0f2dd9b7923fc64683b48d30cd82ae84548c70cda3ad224ca4e83a486f69f8e0a1799a8d213c5e6014480f134a0bd202cade270a3368ab48070f2a5cd1decaea82943972ba8dfa8bc438f31188068b783d50aac2aa4d7436737e8af285a8f0639141a720e88c2847a019067c2ba37a87c60e3415b20e899e257413b2cea285037c272286409363e813a63581a6364956e037948609c819e6398ec263d8eba05698fe62c8df2851a17e2ba8f1a3c88f1e62ea05a402904e4d7a1a2630899a02498c9069d8fa04e98d655b80de52182722ac819e6398ec263d8b7a287815a405a36262c419f00283ce06798f606998fa04e98d655b80de521a0f64058f2e09c8f4e590a0ce85f983a97398b1069db3663e419f0678b826308b262c8956e037948604e98d609c89f263e8b7a00281a60d998fe2e58e5a8f9a1ca62e89ca4d798ca40088c20c1902a6ed834235098b23f797cd0d9d56e037948609c800a8a1a3e68728d3662e89ca4d798ca0aad0020c19bb5069c3ce002419f55b80de521813a635827263e800a06798f683d8eb640598fe3cb83ce68da17e62c419f002819b2b883ce2f1413b002813a055c3ce72f413b63e813a2c898e6935819904ec0de521956e63989fe63e8b7a002813a630a4d63ae815663d98fe60e8ad60568df262c8922269899262e98ca431a1965c782a61d28f9d04ed8e663e813a2d08ec2066ceba63d907a63f413b63e813a055d8e69358eba63d8d7a63f413f09a883504ed8fa037948655b983a09b98e627f8b7a04e898a868892241398b23c7904627e83325908baa2d38e6e96f413b60e80de521956e6398b7a9358eba63d98fe41f8df262c89228428e5e3c68f2e81690b202498ca26698ba28b8dda966409300280de521819e5f39a6259083b641c819a2d2839d002d21e4899382024898a002a1b6639a07a26c89ae894815662e98c2232883e884880e2b488322e1a59a7fa88aa24a8c5a33e8c8670f80a604e8c1e68ea10e35f825a8ea400b002956e03794866358b6e09c8ab228790163cb813e63998fa3b08eba85fa5b263d413f63e80de5218ab2002956e2db8272287900a42b90163cb809226293822c383623a181520578d1a6308b827ff893262e88ca26798c903dcb6e84d4093069956e03794864e0809262c834203d8b820e582aa6329ffe04f98ba03683660ef8bba59082ae8b98b0288da59e3778caa3878e4e63d436755b834200280de5219cbe16898d50aacb8226e813f0029382037948655ba1b62f298d60ef9c6e59040f755b809262c8342069800a03794864e098c205781da63580f60aa8f1a3c9a05a3be81fa96b817a590813e698a24663297ce63f8d5e0bbe41a89242ab55b815e97a40f755b80de5219382002809262c834263081da635815e06980da62e80f609a861a1fe98fa8de8f263fa9b5a6f0a1b503dc1a64e080de52180da62e956e002809262c834263081da635a5ae59082aa03d41db09c8ab28be409302481a655b9382037948600281da5909c6e63582ae0e583660bb8f3a3f08f120bd830209a826e3bb861a20c983a1fe98ba)) (q (ReplayFast.packedGroup 6 0x1a5862e02646970d78692065a47e69f469300780420898d7a0a441970d0927631c835e43c929e1a4911e1a583b606546974438df22e996424418aea0ae87aa8129115065cc1230181951a4cc720d7927643c929e1d78c12301869209c86960ed81973bc934a0658d691a5cdf22e996429308aea8169256412a4751a4cc720d790d649d90f200780420a5929e349875e305867a0d0869675d83b60da8f1a8168692930469731c835e43c801e0108296349875e1a586a685f92911a9d20e0ad8f1a3c8a05a3c4a4c20be83b61bb9d7d1a5cc7243592764a78d260d086933ea836a3648f1e851904e2baa1a22669259181cdf23058bf68328721161c7361919db1089cdf21fb8ad63d0421b30b86a61a286921a541cb43a821a0728c7243b917e47083b6701421b1618c7249d821a02490ea43592b637a82ae1ee83463988b928919c0e3cd8f464798f1e4338e9a25282263499b4e49f42271fb8ad6370915a7fd8a39086c1ca08690f270191c9086c58607291ca0de8c720d783d218ba2463cd8fb237e87ba0d18e623a287ee1fc8c062fd876e1da84f619087221c68a761108e4e39e8606086822622a8cdd39ecc123018d61161c35e31c91263ae9131072ce7a3a28c06304857a35d803a49d8d421ed802e43e81ca75c8c121d7803a15e851a7ca858618e9f3d43ecd421ed83b678d4e7b31c8e7a43b435f0d78c724a791f63ca435f0d7903331c929e3cad0ea4b34e7b3ae90f90d7cc060d79c4237c8c1235a8ead0d7c35e3518df23ca8af21fb8c162fd87a23758e7a0c28f4341c8b2228c4e7b0d78c12301934a1f8862635a435f3ca8c72435914e49d8c161d78c1239e92da459803a010835e40c86ea19e8b922fd87a2375917a1919b861da9b825ea8fba40b8b863d088c289691753cac7924b6914e459903231c90d61d7804230586ea19e87a245e86461da9f467d88fba1a88f2a3d0836a896913545ed1fe47e8eba47951737a19eb9459c7aa1eb9191453cc724a7875e96e8c1601082ca2778dfa1c8800219d514b8a3a2cd43fc7aa3ed50eb3ae92c5436cc724a750d7435915a2de92b5435cb5e2d8916540cc3460d0913531ccb9e31c89de49d803a00b83ca94d8b262e08f5a40c920645d87aa84790ea06e818274f503331ca5362c98f5a2e789de49d8b9223090326d192da45883425b18f36461a25a02450d30609cc540cce424a24c732b89276007804200e802e31c971e434903245e914e0ba8f4e0efa0be0d0898a4b69296811920e2c99a7a4efa54290392568b491b940cd27631c90d244b88c2236801e5c780420a58b9e1d78b9200e89f22d990320ef83ce44d8176436834209c8996057a1067348f1a2ed902a3958e7540cd0d22d989f249d8c7244b88c22e4801e010803a00ba1ca4359136577834209c8e5e2c490323cb900a4d0935e43689d645c50d749d90d244b801e5c780420a591623d392da2d989f223088da2e48c122fd83422c490323cb900a34c92c609c8b662ac80de0d084020dc88f677387a247b50d331c971e43f90d244690d644150ff45e9266435c3be89350d331c971e00780420a5875e4348b8281183be58450d32ac8ae245d914a0efa0be0d0827249c92068b191de1e89d7931cd276498971e84d8c7244790d244c90fe2da9b7931ce1362308b9e4358c7187ac98e28550d70ab971e0d1837a2b88b9e37ca1825908b228d69a7e2ef8d9234d898a25693be16890d531cc03a010837a1d7835e0d18a024b68c722d4976e43c61375c7837a0668b22860a1ea4b6a13644c61eb397912e84de1364b361832b88b9e37ca1c2590613723083462e4a2463cd96c64a2576f0ab976d498c37a1d7927649896132e08ae22e78c16280804200e8c062fd9ffe0d7971e31c8df2590a35a3938dd64668cdd498d6120d1801e010803a00b911a49c82ae8b9971e4528f364988b7a09ca34d584c01e304804200e8bf600ba13644692725849cbe0a5914a34c926209c9b363a09d8184dcb820de8ae22e7875e280804200ea0460f3835e5c790d643493be31ca3526cd56130f390e9285cb7227c87fe2aa96123f8900223e8e82285611f93d926d69ec1ce2e488da2308b764d0815e05d8f1a69e90294b6ce6239792d95f3c7ee00780422b58b865f3a08d843dffe496571f1fb801e010861a5c78ce583bc336820a1397a8cdc27a85edb2ea83525ea4ee30f2801e0108ee27b6829d7cccb7e31e5ea32b69f3130bc6a630b86861a39ea183acb9e2b8972d839c2da11144df137a4b5832cdd684860bf37e8baa0b6972d82dcaaa85c4b2f2ce8b2e2a760af3659b35829e4ca2ec608b92fa1f1248cb62248607b2b287522345cb372c83617b4e48292b5bc30ab9bc13efc5e241a47771dd8fbe3dd4ffb81e98153f9cd9287f4a672e48a653b6ceb660b4a67263883a27c8b661ff8eda4068a663f98fd63fe9ed181ed82a3ae982d806c4e68d784f1801cf1279e5fdf42e9c3e0415fd311d9f357ecce0a52190717ccc28a) (ReplayFast.packedGroup 6 0x54996ee4ce9ce65bc44872788c8227a448312084867fe84b612c9c59121c4827129eca12e9ee9120c48212684861229c89126c48271984967cd448312084921239c7111cc49a11c9d92120849279f449b1bb938212684aa7b546ef7959e4e12d9e6511cc47211f9fd1002c6ee11d84a6711800a71446ef2019e52797800b1bb8009201c48e70a86f202447f392694dd1f7cd9a66845f75be97063ae970914cc5f614c47d30b69add1b1c09210b9799177cd5e06c82ed0d4caf20eba26d066c6461ea83460ae87368f388c62be8891065d81e04e978d03fc0fe066894a4a740ff0668e163058bf603f8dca0558c162fd819a38580fe37387ee372861a1b1826a06587967cc8b7e2b385de2ef835206692761f489ce8fb912e4968ac217647d326291620d4819a49da3ee7a6926d03fd2c649d819a0d487de1f4802e0de803a38580fe06e87ee3398d961fc90f20609d420f29c251fcc19a0d4819645887de1f48e1603f87ee3398ee23658f291f7c7ee33983524588196066801e01087de0f287f24a48eb64a58806885829e5c547f31fb8ce6458819649d819a0d487de3b88b9227c8aae1fc883a275922e37982ba4069002849880647e49d7066835206591621f787ee1fc8aae0f28336365a17278f87fe2759d1647749d720181951fccaae0cd925e85c880647647df1fb8ce600780420a587de44589d6495827271b9d860f390e51f7c7ee3398c321f492c600787ee33980420a58e166bd912e0ab827286f9dda2199de11f4c7ee3399289182caae27c8b9220e9e61176c99e890419706592450d4c352065819a46187f248f8f4e4948eb649343531fc929e4618c7606691861f78a320ef82a629d8352385803a00b87d218281be176809230c91624a2912e1d1a159176c7ee33985da29247d349d819a46187de28c83be2a68e1603fa44e91f8eb22f58e163058bf61f48dca2bb8cea7924aef3859af61e58d1631c9e4128cd1860ef9fe11f7d18621f91861fc8196836923d1b5e08e1b58a311f4dfe229d8a4a1e587dd176c7961fb87d228c86c617687811f4e466176c5da1f44a4b1fb801e01082926c18a39275cc2e49547f32528199177cc12301a0021e087d61778d690eece425c7419b0ee91860668c4229292bd066cc4227592be007803a3018bf60668b222c98b7e2e087f22bb81762ed83ca2f4879a35d8e7a33786b236491624a28f2b43c9c6e44b4e7b2fd8c1234c9aa535dcc1601086721e24bd32df8c162fda35a8db8dd52edc9d60668b822bb87f24af89e28724aef275819a2c98b223a28c4249d8c1230183ce3588aee1e69e312bbcfde2f447f327587f222ac3ce8f947f3275819a2e092be0ee9276007803a00b81ba05d87f2458926e43490f11fccae21fb801e1fc802e0f28bb62298aee22a419b4af89d694d971e4a2916227592be06690f20cd89d64afa5362b88bbe262927635d8e7a86c815e3c6833a763913139ecb6e0cd911a0ab82723b9a2e535dd276275912e2ac8272890a10d310d2be2758ae22e783ba0659276450833635d925239e91125c7923a2ac8b6e09c8c420668e762ef90e2395898a5dba24248d9ffe48c4c434508e7a5c7923a2db91122ac83362e0924e310923685c976e47590e23bcc3ce3324e7b45083362e78b92277a5363908c424808b8248e923623096c63cd9fd535dc9d64af81960ee9b4637ca0ea450804200b82e2444a1825c7a35a2c8923a364819a71b90e10e1c3360e140971f18dea0259fd5292d07e4b343bb0ee92be27590f2007803a0efa0462e0817670e8196010924649b91624a2887e057912e0a5827273349d7292929d0eeca4a4af819649d8c12301802e0ee923e0d4887e41f83b6721a40e44992ba48591c235d846a35087c27c091a218f9f821f487361e591e50eec3ba3d392cd0eecae20eea09e06592763048c063a28d6249b83ba275a44e49149d739e8bd247289d64914e7b26282e9275cae282f8e7a27582e939ed2261fb87c2496a2d23958e5a7b68b7e4a487fe7f14e133f69fe52bbccd20414a4b4af8196491907e3ca46a72d883362688182292a162487419706592be25286a5285cb62846475f2bb87ee1fc88a622a810233b46a706592761fb929e1a9916244b83424b18eb64b38f4e461a0f24a2861a72f826a0f3a17e43c8f1a81681c91a9c3ca2b98e4294da55e2e086a626291624b1928a49b91862309d8e285875e4964d270f087e11a9cb262c5a23a72186a531cd25a32b91a930cd28a36592c530bcd96497494b3b092c51d7e51643c46a70b08e111a5cb766dd460728087f22b689d910dcaca1d58c310d7c4360b6a545065cc720d7819640c90da1818df23ab912e073801e00b810a49d89a20738c1230189ea496a22635a460740c8df23ab903237c8ba62ba972e065835e20a92764368d3644b82a618191862af89a20d1a199181c9a2073a0be4b191aa8b68009072c3466a1419707292ce458835e1a4875e3058042065869619d86051a5d0f2))) (q (q (ReplayFast.packedGroup 6 0x3998e6a39b91061f8866e18986321648cde27e8a96331924e04e91b12a5ce6e492813a46b49fb48a922e33144fb2d28f5a056989a39b8e5613e895e27e964a436990127ece6e6518e6e626815a2d28f5a13e895e399866e191a3b25ad496764e96aa685934663b495f30ca3723d887e2098895b213831913eda0e0f08b4a3d684fa256827a67f495b257895a27e969d256ce6e257895a2598a5f8e29945259c9fa5a6495f3c8900a67f8b56688495b2ae8aa668144fb3a78e6639b8e562c890fa09a910e0c284fa4e7932e4f693464e244fb3a78d3639b8e5613e893e3578ba25ad89fa3c68f1e816904e453990e7b097ed24fd92667998ce4d1968913ecb6226886a659896be0d08aba8988369056cb2294d803753c8e6e00d9945044c73619187a67d1403700d815a68340370b98e9e6268e662c88ba60448ace86d803644483e22fa9f5e13e815624f8f722068a6d24fc26e3a799b62dda10a3c88f1224f99e62b2875284e8f4e5a2493f27089662cb82a629793da79e998913ecb220448ace0b9803639991120f89f5e2fa9cbe2578e9e34d989a3958ba624f8a1213e8a4a29b8f4e0f3895929bcace2d08b3a2c89ffe24da45a0a48026096a2c9256d67a25693ad292c3422dd8bb63c6a109256c2ae0d0a1622568f1a2bda109284cbea2ce8b2291aa08e009825a204a2c90f8cb223068a4a3a78e66373a09691a8c9a0968b2d00dc11286d989a0b98e662c890ea3d58dba3d385fe00d83e117fc9c28b589ba6c9403724f80350f8c26e5a2927a066a30a63340370449cbe0b9989a0f38f4e2c88f5636e90ea09b8e660f88a12354802a0fa80360fba0b246290f606e818217f87ce74d4a1309b91ce583a30a06697d10f8ce6a15e8d6a30285950bec19a4e2411345f895e6268e9e3998e6e2c881120f8a0462f1a3f60be43e32c88e6e399989a3a7895e0448bba0d08e9e3d382fa0f892924a385950f8cf4e0b98ba62aca1421688f223648fc23c4a35a38f9336590922a32a8cc662f9a5228442fb0f882fa2ac93bd0f8c34209b8d3639583e229b9ffe2708a96674969e7a699a52a5cb6e2aca10285099e666f8bb63c64a6f0d099766628ab284043e30d08ac60f8969e84096bd0f8c34209b82ae1769e7a3c28f0e8168f1e698a1426748d5e60441130b9829a09b8bbe2a88ade2b882fa3749dc677787521cd868a1a7998a6409dba76680da6a381120f8495f626815a2c8898a2578a6e683a1b62ef8ae22a88ade0f382fa267998129bc98a0568b222f29a0d257c15a2579a0d297c75291c499b2ac8342840495f262989a2c88bca86d8bbe2b88a6e2a8898a0d0826e2d08f4e0f382fa677897a05e96b60ab837e3cd8f3a3c78f120d881ee0bd42fb0d093da84093bd056d89a05682fa39b895e65180fe2488f9e1d499de4b09a222669486660495f2d282a60ab83a65ad42fb3578b622d28b42435a10a2488f1a262a05a25e8a960e996b66989829056c15a0a9817a39b994668e82fa0b680910becb6284283423c6a05a0df96b5056c15a4f4817a2d88e6e2d29946842834268e8f1a024a05a30a9b8a5ad415b05e8abe3a78e6e05689722cb82fa24899450bec9b265199820d08ba22ba99fe8409a21056cd3605689a2677415b03f8abe09b8e6e8688922412905249299260c18f12056895e416990e29798b67ec82fa1d4994d464e08a453517f0f3a51945ec016043517718987e1459cad2394514f2d89041452cdf22b88f56450cc4e39351335c686465cd512756e826e538511f85fa3660cb511b27790d1282ca0a7bd51175058ec250351132b38e51443c2ca6ac8721441ce6639b8f6a6ac8f6143ecada39450ef3668da6636438f71f9f7e13e8dce67c8c4e7da9e967dc886612b838d43ac04200787ee0a48a69439df421be9edd438d06e31a9e9d436c0924d19945435ce6e6514ef73bd8fb9434ce6639a8b3a2e982ca2bca16a52186163228365282c4ae7964a072828a0542acaf282e505f0f1a28940ce3661da50071919f413ead6e61f195cd2a0cb3627f8b1a6b5a0762228931131c4c60834a7f29f8a821c84f432ce9b013ccd8aa1ee984d3cad55609c98793b8ccfa35a4bef2fa8bee35941b700b803a06d4e7b2aaa0dd388cf327b04dcb7e18e227e24d7f770905e765869e774475b359864e1d64d772e0a4e1213c4ce2134d17098829533ad7fe05f93b9320cd966d94c732dba3cd0ddc3ea0dd43d726ba275019c0660f54c472b2a561310cb6640145db2b185d90e3c0660e34c330b29b9d037cab20374c2f2b394a5308cdf295e420b0829ae503dcab203d411301c8111304cd7e94b4bf72d899ad2f5cc2203f4bd32e190a9242d74a242445729e84552edcb926c64afb8bd9a7d2bbcb7e6cf4a331b280860a449d737d8c9294049cf2d89149252c4521ca48930ae8fb50f5cc4690e83d5213c0aa213480717ea50d1bbd84a5eda42a60f44b737497ea0249e0278886f678e44b360a97b26029452126e33a024448b) (ReplayFast.packedGroup 6 0x1e9842e1bf49fb388914d1a4c3423b99ec10c8c2a660e413b142803625990820c889fa2c8a5362d28f5a04e895e416413b2c8a5364a6929e3998e6a31f8af23d986164318692024978604e98150c8d0822d28f5a259850a00d8e6639a832246091863b096b231f8af23d98616431869202495ee04e96050c8dc0e27e80920c891062b690d1420cb2294d988600d8ec247a91ee0659895401cec262549fb2c88b4a3d68e6642087923088dd627e819688b900647a50832c8a5362d28f5a0d08e664359a0a621908243e8afe67b50d72d28f5a3998e6e2c890d243e9ab23d88ec2024989670396b1434c3423b098963c399f9420ce6639b9ab23d8905b682809290d96a1401c09270391813e7cec26214f8f8f290e13d9cba64464a0b2829c4d3c3caa685c4ef70d0826e1cd90463c88f923d58d927f64c07004a201259c50a00d8e6e2d28ba625992464908c0664c8ef65968f5a525826e3b0994237c934a521815a642992a369a33a420809226c8c2a4e54ef739b92424918ec26508ef606594953bdce6e3b0994237c833649092462e98abe85c992a38fc15a4d24c0739b9242491896614280362c88f4e94d965a525a07a16599412d5cda66cd496739b9845142ce6e55f896600d8e6639b8b4a555850a19b8b563d68ef630195b64578e3d3bdd13e703913538fcaf231f8e6639a90c6185954654c813a96e4c073018e3e3b09c0e5454c0756e9b9a543450b14293ea301895f2579a7d0c8ce6639b82ca3d89ab20c84c07301955538fd5723b09569301cb5600d8c067038e3e25995be3b095b538fce662c8879231f8c4e37589fa065a22e44e4c072d28b563d695112d5c50a4fa49671428b2294d93e91a4ce6639b90d219b45ff1cd9005142c9664d28e3e555850a1a48df200d8ba617f8c0630285963bd45ff259934a38f89665558b56142869237c82e600d8e6639a8b222e98ef63d38ae23d5914a2ef964237585fe35a4ef7456915655a815a55b95a938fc96614295b60eeca7a399a35a165914a0ee8dd51a4ce6e55f450b39b957e2d589665558df20b980363998e6e2d28b4238f9a7e29e9a8e32795461a4951230a8f5e0b6899a36283a625ba4fe45893120059486561810a14246930d18a7a37c82e639587b26988f363eca0321da8402190869211182fa8254e3f5558b5639b8e6619b80921cd86467d187a655146931a49151351c7367f64b5f70380912d5d15e0b9896637ca3164d28a962d58b4a351a40e555803656b8b5e100a03241395a24c489a286a4b572d58d4739b957e259934a37ca31655582e600d8e6639b95124579c0e0ab8a9602495ae6a3935a1108bf71d295312a5cad635680fe37c8e662d28b222e98d523d98a12824496755589662a58b573d395b52a5ca9625995b52a5ca9637482e60a6803656f8b5616795092d5c7520ab935a56b4a9756f8a965444af7102957d2a5cb22399911209a87522b2a13a3c2a05a0ab8e6e2a5837e0d1957d2a5cb22399911209a87522b2a13a3c2a05a0558e6e05e957e698931207295a20bb8d5e551499b3828b4a30a82da86183a694a8d8925dcb4a2c8839a0b38a7691a496700d8ec256f459f1d482763679dc9164d14282e42fb29d91428484197399934a31f8c2216740375708b4a0be8f5a164989a00d82fa3998e6a39b8e562c89a7e94d866e25998ee64e92b64ac8c7e2bc90c61858195164c5925ad493f3148c4e82345930be80366269a7e96e8e6e39584fa65142fb0be897616480366268b6209b8e6639b934a24f87521cd874a65396be64097a24218e0a6a387b2110983124fce6e69f893e0ab8f9e651493f5989a3a59242fb25d989a164826e00d8e6e0be993a5aa819a69f98ed0bec99a00d897662685924d283ce69f826e39b8e562a58aca1d48eae2bd83360aba13a3c2a05a0df817a0bb893e8b982fa4e74af71d48aca09b8e6a39b918a4639662592932e8348342191933662e8f0e5a78f1e3e393421ab967a3649b912a5c26e65396be0669901266c0362c88af62f149771648f4e626803625d8e6e64e934a685899a67d92b24ad826e39a8b422c89a7e3aba45663b8a727d78c463c38f1e84283622fd8152206893525dce6e2d88a963c7a10a25d90523c4905a873497739b8b4a2d0a1a22628eae2a68a920e689760ed9f052a5cf0e413905a868898a2d28b4269f8eae2a68a920e689760ed98ce2689389164c03662685925068f4e5398b622a5948e2d5904e3d394e64d294fa2ae8b4a2d08bb22628eae2a68a920e689760ed94ca26892f12d5ce6e5278592506934a53e98ba5368f4e5398b620d08e662c88f1e0da826a3948af729c8ead2a5c03669f459339b949e3959a7e52384fb1ea8ef6830415b2d28b222b58bde3938c863d9403700d815a6268e6639b8b4a2c88ba63d684fa1e48c7e3088c86375859227e8f6649292b246283e62a5a22e48a4a971ba866e19187aa0ae9f463ed869a7a249fb1fb8d460c28a69164cc7e3218c222bc989a)) (q (ReplayFast.packedGroup 6 0x1c0400b04e800a5378f4e504400b056813a044829a022800a1428e6a39b826e1228f4e0ee969a3749dd676b9606166858274e814a768448b142808a0448036259834244399ed056c13a044829a022800a1428036259815a1228e6e399866e04e829a142803625983423d390d63bd9119122c26e39b8e6619b8342395848a191910e634448b76d9da612298d25f2840216090023eb8771122c7a655b9805056ce6e399866e056944e52094ce19187a609e9db5056ce6e399866e3d38226435411304e81120569412148815a04e850a00d89662de8b22151848a3998b2251494de05591124ba826a1a4454702289662d78035148c15a044808a04e850a2598e56148941213e8091148c15a04e80362c8848a3b094ed056c112022813a259850a00d8b220568ec2146848a5ac90ae609448b43aa309056c15a044808a259850a00d848a3d4a07a1ec91ca8c29825122ce0a142803625983425a883ba5ac87522b2a1160a98e21056c50a022826e044896600d8092191819a4559605044c08a14280362598e6639b8f4e056848a19b851a6058112024451b68e8091122c26e3d38b7a2d28e0a3d78c2a0b68642362899a010a10a2e8a30a3c88f920e39a0a248a2aa4f3438f36687521ab415b3d3813a537813a00d8ba63b094ee44b838d022c08a3d380362e98f9e122937647b98866258df24d2815a12cc96604e946e2af803614283d661891ee0d08b7a61e8f2a2858f223c7900a4138a1a868914e1fe89a261498722ba8cc67fa448b02283e30eda519022c13a142803625983422de8e662c88ba651b97b258991ee1ec90860228f2a0e3cdf238f408b2de98963e780b651b911209a9085002c13a2598e6639b808a00287ce148863a18c853a096866e0e3962643d9e1e78582164d2805a02486f277e438f39b8e6619b813a14280362598b7a7819ee60f8838e5739c0e5b2438f1cc874a511400b022813a14280362598b7a3998e6e18c863a00285421f683d2089825a19b838e0f89ea67d99f521a082150f8c3421ec87a657593225008d4a585438f399813a39a8b22472838e0a68ace7d783e2915438f44484b1096ce6639b8e0a6a39a7e327846200982de63d421762597f651b400b1f6863a18c808a04e8e6639b83d2085852614f8226122800a35f9ab245c400b04e8e6639b8b223648dd26c48a0e2b391129169ab2301829205d80260969ffe3dc91d2118872e0e3800a77b943e5c8448b04e83d208989663998e6e2c8848a15197626ac9111122c13a0f48226142896600d81528de8f1a81683423998e6e2c880b62838ace86d91129169ab2301829205d80260969ffe3dc89163a091d2339838e6c484621cb800a44e96ea1d19701089cae2122421718e808a04e83d218c850a00d89660d08e6639a8e6e2c882262ee848a146821602d45473749f767f09f96389a3921ec97b5085cdd20a682167dd9fc21a89dcd146d112301851a15c8f8e41b8ce5122cba637c85960ee9641085c29a0898dd28b08d7e147906e12289c20708e827e79f2675b9d2e7ea85b2085448b04592e63a09ca9089cbbe86d8aa22b88ade374811602da1724b99caa3a09ca102dd7ea18d408b00780b60228e0a3d79a7e0b68d8a266872a0098d56122408b04e829a3d3896614280363998e6e19b854615282263ab8632381845e022454b0ed8e6e399866e3d38e6a2d28b422c8934a17fa14684886b22ba83a6321817a152860e45c937651b9886464985117fc66e0d08d924568dd631983a62fa8c5a31a8d6a25b892617f863751b85a261e45ff6c39e8e1fc8736024454739b8e6619b896639a8b4a151454b315863502dc13a2c88ba602d8df24d290ea05645470e7814a12dde0a78440b70078f4e04e896600d8e6639b8b4a02d8a9a3828e060e9866e18c8fbe02240b73ab813a00780362598e6639b8b4a089899a0b69a8e35583a602d848b18c8461089cf4e3998e6e19b8632016808b0229896024864650f90e67d4408b3e78ec245485fe935401f04e89663998e6e2d28b422c88ba61f3854a151852218e863214ea3f60e682ce721839e0fe8a9a0b586763ab82260a68c060a4a46a06f801e022806e355896e825815a24da176313848a7819dee50f8091122c6ee122a45e70742272d2839a2a68eae3999c860e783fa8fd8226456a14612d42273998b222e98e520898159456ca9a37482fa37551571e9911d454d48251386461e9873a7d151431e9a0c144fe39e85c513b4ffa25a51751174459c0e5228ec252051370d0826e161911b58e910f36985a11bfc73219186fd441c4fa51f50f71ea87b25eb50ef2c0a2e5438c34209ba07a06698da43b85a1436d0da52294d6191827a3699dbd436c34290d8afe51f50d7374969a435941650298ba50050d709b9dbe77287527a447637759da21d89dbd420c00e8864f675358ec2533443705f84351cbce0a2ce8ba695f8252214872e0098d89388cd9a09b87524118f223e4a0a21ab4d4b09b874a35246ff) (ReplayFast.packedGroup 5 0x4ca9e7a59b43f35059c0e52243bb3998b2244483b9052c3422de836a3c68f228168f920248d4612c41133d380b6022800a04e850a00d89660d08b7a3998e6e2c88ba603f82e22fa811209a9ab20a6815672f8ace86d893e7d7836a3c68f228168f920528d9267c8a2a12284b211383f112cdfda896873a505448b00d850a2598b7a044826a0d0813a0a69cbe0da800a02280fe0b8815686d814a3648a2a39999f23c88f922c88ace24f8e6e6ac80b6351848a113c092382844e18a91d29128721122c03625980b61428b7a044826a0d0813a0a6836a3c88f92002808a03f82e2055a1b60528d923518a2a2c88ace7d78bea2e983f32788a6e3828091052cce66e4881227841130448f4e02d813a14280363998b2244494d25a5a07a67e411302d808a04e850a00d89660d0814a04443bb3748e6639b8e0a19b90d643890d9044cda62bf85a253b40b7022813a02d8112052cf4e0894113022800a02d8df28c5934a04e8a9661e98860528ab227c8036142896604e800a02d8df28c5934a0228a960d08b7a2d28e562e38a1612c98723c68f1e4dda05a40a904e9038bb258989466e240b7142896604e811202d42e33998e6a056cd5291540b70d080b5044c00a04e896614280363998e6e2c88112052815a2b298863d39112589826a6ac9d9e5e9a072085415b2de8e6639b8b226228f4e444815658a826a4de908685fa4aa3c6983e8168e0a072a31661d414b04e946d044d00600d408b47a813a142896629e808a00d896604e8a7a0528036259813a82c850a04483ee2fe83f23998b2209b815a37391121d88d9a4a9415b142826e259813a82c800a29e81120fc8b2237c8ad629aa316393815a1619211056c03e302802a2ce8b222e98f4e2ef82e2222a2c9044c3e62fe83f23998159002c00a29e800a47a813a002a0b20f98bfa0fc850a00d8966399808a0448a0e056cdd608641132de8112052d10a4488f4e7039101044c3f209b8112161920a4848f4e055916e1a490dd044c26e46d91be0668f4e45a408b1469129002c13a259850a00d8e560228112002814a14694d21468da609ea30640094520248fae450414b0028112022813a142803625983423c3814a53483422de8b4a8428f0e3c790d24a296964139fb230a996e41093bd052c3423c3814a3d487b2602414b0d08f0e534400b04e81120a6808a259850a00d800a2d78b7a0528f5281e87b28428f22402840260183ba603414b53783ba374945253487b2))))) (q (ReplayFast.packedGroup 3 0x4480b62d08b2252182fa27a82668a484220869e8e3168c66249a0550bbc2da6a383760e9414b002808a37ca31603f82e204e934a2a5829a04480b6142803625983420529fb216482fa2a89ba644f94d2089c2265a497761d288d1089dbf6248414b3998e6e395866e05283422de836a3c8900a08982ee100851a63442ef51f8f0e52042272de83420da8f1a816a25a44d940a3c3940d052c26e09e91065024113022813a3d382263d380b6002813a142803625983422de8b220448cb2357a3160bb9a7e202817a0ee826a0da8f1a3c8a05a3c483f236681490fcc3f28e3837e) (ReplayFast.packedGroup 1 0x2ef7108009052ce6e3998b4a0028df24d2a316052a40e0bb866e02280fe0b8813a2a5829a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,114357),(1,3284751353502260255),(2,34291411118),(7,2356488145663480644767),(13,34291411068),(17,2309344430058809920644),(18,20492647683599),(20,16447352950406),(21,14317174956040),(22,16448428265639),(24,7895689421230221),(25,5232362016805),(31,17074569463976),(34,34291411107),(36,93238),(37,4476813809827357),(38,92848),(39,17488091893800),(40,4367733418490417319),(43,4439367835569164935),(45,34291410996),(46,32130567823),(49,2291005349339999837319),(55,11969020128410137),(57,92847),(58,1996020206171370369681),(60,1118121352194840096276),(61,23380213643801),(63,105667),(68,34291434164),(69,13766483845257),(70,1533409089457764889),(71,7259542597164584),(75,15418438007960),(76,4582072343223623208),(78,34291411097),(79,17139791915541),(80,16035036089990),(81,17549547355801),(82,34291446452),(83,7118946850904203),(85,59091601),(86,4602202348973547170),(89,16455287541928),(90,4492142121536012441),(99,7508108479124121),(100,27835835019),(101,8989296942466201),(102,1064788298824954388),(103,1172956300338697876497),(105,212109072629964040055840321081924),(109,13423693340815),(112,14179607584911),(113,5174290599591316502),(114,10068167183053329),(118,2092666194026312209),(121,12530342776457),(124,7858645317483561),(129,4902736442195976712),(130,11978432912009),(131,15828877659785),(132,15349725359797),(133,8738116372296244),(134,16791486146613),(137,72826782483125016866979640499255833),(139,12185801661065),(140,4406372991777305),(142,25028816324684),(146,7330463520661001),(148,2272956331818542517910),(149,14534585141962771),(150,8989288080432296),(153,12252775786643),(159,1996074744839839223940),(166,28501422229),(168,1750392832935080982),(170,3876132708717076),(172,8775229331034760),(179,42024595),(184,8989294123900578),(186,33479303327),(187,34291415220),(188,19248976242696),(193,211791),(198,21515020424),(200,14866129953303),(203,11056491107476509),(206,9998206727893516),(207,14038137638532),(212,33461973640),(214,8989219225161353),(215,34273574542),(216,38125447180),(217,8776741021372569),(223,19657937923086),(224,19662099985430),(225,19662099986958),(226,14536653850295825),(227,5552841109614899732),(229,33472999081),(230,21516596374),(231,21516596366),(232,21516594318),(233,21381065870),(245,2255218755442063889),(246,8425107223826569),(247,20492643227146),(248,81553),(254,12530342776463),(255,16448426692230),(256,23381421615641),(257,2273100658525699920039),(258,19662107328025),(265,15692244011652),(268,8670639898833543),(269,2181821332927033873),(270,16036111405223),(271,17074570515112),(273,33468277910),(274,1163494864104392548226180),(277,2236279437563089458308),(278,4006810749039628455),(279,15829952975015),(280,15828877659782),(281,15829951401606),(282,15829952974470),(284,15966584522793),(288,15966584508457),(289,7614214443188368),(294,12523744291353),(301,12943197028411),(305,15828877396617),(311,31320001161),(318,4296555239849501),(319,5922471102452356),(320,4261370867766303),(321,40026002959),(322,34291410972),(326,6410229442165273),(332,32126883471),(333,4295746193206367394),(341,34156376161),(351,34156429432),(355,17478130105902),(356,17144227410103),(357,17556945863842),(359,8595173534886425),(360,7982875423769),(369,5300705638887996957),(371,1015689508846934176782),(372,2787442124183145030158),(374,2784586084132881),(375,34279874207),(381,8952247876610088),(385,17552106155673),(386,1118157802722487996950),(389,4494115958587740834),(390,30254925972),(391,17556546373836),(402,66942647),(403,17486885510315),(405,47270111824),(407,2300445281738295423638),(410,12806297577106),(411,16655125670067),(412,16654588274322),(413,16655125145234),(414,16655125669522),(420,1659403774809352209),(421,1948375090130596881),(425,3876957330356753),(428,65399016),(431,30098126969),(433,12529525874215),(435,8142874722520726),(437,7755433906367141),(447,2199836282807144986),(448,4400729124742130205),(451,5588619561984085017),(452,1172902186774968429085),(454,48063654),(455,34284598967),(457,4440175010922441877),(470,4584082117095934092),(471,17070400308889),(473,2183407243030719005),(477,10527769371115054),(478,17142341011592),(479,6661826075974696),(480,25282045098),(481,8386134664576053),(484,34290919577),(500,6556893075553938),(503,4475043952815544373),(509,16247378249356),(512,11406618723912196),(513,32122162831),(514,32002907849),(515,16042292241063),(520,16315023724741),(521,14595962014357),(522,33484804777),(523,31328406153),(524,28642218644),(525,17139791915673),(528,8142873914863257),(529,16723441441960),(531,32124522121),(532,15833181032070),(539,4602199044395197103),(541,45775857676),(543,49102489),(544,4439755275993715350),(545,16042291978889),(548,3417152090290708),(554,59085457),(555,8775229330510472),(557,8776879538801800),(558,8847113526539938),(561,1587452352362983956),(563,4367592540483716258),(565,16451657373322),(575,1127379273013450795551),(576,11688643994617868),(577,33065618591),(578,1159216066543118690894984),(580,1995749603165635162774),(582,1071499418283345197590),(583,1750639125022396953),(584,3418389583510041),(587,16245767637132),(590,199467),(591,16042431721685),(594,16936043634326),(596,2292126543291641391),(597,11757088458443790),(598,8421250732995220),(599,17548075679897),(601,34291411002),(605,4530213674119413400),(606,14321487285390),(607,16383207117966),(608,16383207115918),(609,16383071587470),(623,25280464532),(625,17551302418065),(627,1750498386051349014),(628,30252810385),(629,33480855193),(630,8986886527348377),(631,17140997254809),(638,1749969175347739153),(641,28368791731),(642,4185966545633038886),(644,311318895737461674145232269461),(646,11969020535539732),(647,11971292036370964),(648,11970670339852308),(651,32805067465),(652,13010166950546),(653,17143954774676),(654,16796599290004),(655,16317309627028),(658,577144725770896227449369),(662,10068442463613966),(663,3355048968195435037),(665,426298806659355057314894358),(666,17140733544596),(670,93859),(671,55406258),(672,8319551822711436),(673,34290909856),(674,7982883289625),(675,8174891275718697),(699,7931148401453197),(701,10075520569718809),(702,8987710757367458),(703,8326479100442),(704,2649236575264828042257),(705,158090122471261836142235707780113),(707,5439181568529),(708,7786519121491432474),(715,17281662946454),(721,30253334161),(725,4403894788307481),(726,24202298038801),(727,12523737475615),(738,17552508808857),(744,16933634019990),(748,24202299093072),(749,3811454284453059009050),(751,30256771280),(752,9857678891561489),(753,30256771232),(754,30256767136),(755,30255718560),(756,33480354509),(757,34142510222),(758,5849485163033),(759,33484826837),(760,33484810933),(761,539375486465159209960463),(763,34154072750),(765,11552536410137),(767,6556823552086183),(769,24199113355),(771,63822540),(772,33216123572),(774,4475326264253695640),(776,34290911897),(779,7931148401453193),(780,34273578137),(784,4088545417140809),(785,19257708261908),(796,2994939356789273),(797,30248103583),(798,17072014067353),(799,34290913433),(800,11971292707461705),(802,8213862748890262),(812,30256766609),(813,47538336),(817,4602520039787431074),(818,47530129),(819,7931148401453188),(824,33347178664),(825,32808217284),(826,7259957199126031),(827,33347176104),(832,31869474987),(836,8988394725660298),(837,14592593963652),(841,46215825),(842,4367838971614823586),(850,1659192255990739473),(852,4602202692570930850),(859,34154060974),(860,16448965138058),(861,16455824425693),(862,34290903733),(867,17212540022453),(874,147229),(877,4474264344095261),(882,4476171788005711928),(884,33350330548),(886,4404105247473181),(900,7497091443880921096),(907,2182562408059122193),(908,960764735757185739293),(912,59091609),(914,2301059709731463063719),(916,4476100595728869524),(925,8811378325157022),(926,11970670339856969),(934,13449173917031486),(936,34291182830),(937,17556526153366),(938,66974958),(939,66972910),(940,34290130107),(945,16862759955090),(946,31319215759),(947,17143951617705),(948,472846112721497963891716),(949,32932193941),(950,17478133805614),(951,208749),(952,16455824940206),(953,19734845469716),(955,2289802721431404061),(956,59075217),(958,217873),(959,17547939893415),(960,2870597715875271053846),(961,16867604926632),(963,4404723722762778),(964,215833),(967,213789),(971,221981),(972,4582213900782299167),(976,66968787),(977,221983),(978,2256062971387326998),(979,66962079),(980,4402314240342553),(981,34290919649),(982,41759897),(983,34273584287),(984,34273584281),(985,4475466718662404120),(986,17135753573012),(987,33461973652),(988,30255718093),(990,217903),(992,16448427479207),(993,19257708261896),(994,23445697213460),(996,215861),(997,2183829455495259165),(998,211767),(999,15417354809908),(1000,215863),(1001,4261370867760654),(1002,2345876924542421326888),(1003,211771),(1004,213819),(1005,3417148868537364),(1007,15829280312975),(1008,215881),(1009,17131724417160),(1010,1102436881185352412123286),(1011,7223209650213),(1012,2289766986495570449),(1015,33603542682),(1017,2299507332198894180937),(1018,217933),(1019,4367592539003115170),(1022,34150112302),(1025,17066622239284),(1026,215893),(1028,19661164658202),(1030,7444104811786046486),(1031,7588219999861902358),(1032,7786378383466204182),(1033,7516303143849202714),(1034,7444245549811274778),(1035,7732475925962986522),(1036,10035938158470170),(1037,19661164658193),(1038,7259957204163206),(1039,8741145934869076),(1040,24202299085329),(1041,10000958728975385),(1045,10915890115400217),(1046,2291437904836308268597),(1047,15484605245585),(1048,2994939759442457),(1050,15828877659791),(1051,26488164517),(1052,66974966),(1053,2292230443908217369),(1054,66974969),(1055,66974395),(1056,24199113351),(1057,3241227008094740),(1058,17486886589102),(1059,1533938094008709640),(1060,29710172319),(1061,4087445898672666),(1062,17135757513375),(1063,6838365632402564),(1065,213885),(1066,33484271257),(1069,211839),(1070,4439367835577029255),(1071,8601029356923560),(1073,8989152116556953),(1074,17135753573000),(1083,1089945952003782355985),(1086,4476100595317551764),(1087,1749476317112577044),(1092,4476100939863124116),(1093,1173216207278049151707672),(1095,4402315050629652),(1097,4475462591191214613),(1100,2069392429491724510760),(1103,2069643572583280687642),(1106,34290911969),(1107,24202294082065),(1113,4476100595323070612),(1117,89760),(1118,7048439057683078),(1119,115345),(1126,92841),(1140,5922058382938758),(1144,8989157364958370),(1148,8984405769264692),(1149,34290876057),(1158,17556937720985),(1160,3392558813812118054),(1223,9859944751049745),(1229,9857678894709273),(1231,4403894786731016),(1232,19526673773585),(1234,66974446),(1235,62766766),(1237,2291005065728112996873),(1238,4403895196725782),(1239,23376050819604),(1241,30241013390),(1256,33484298981),(1264,8740317004098064),(1295,4473915582632194615),(1313,8989296944317602),(1322,8741145947484249),(1371,4403895599917593),(1400,17548074373785),(1406,4582213080711978536),(1407,15486488490641),(1415,4475042307978357278),(1424,4439367833563511960),(1460,33065617046),(1479,17141404632728),(1492,17144227934409),(1497,12461891996808),(1499,1126911498020117295633),(1500,34291117679),(1508,11978433175173),(1513,12531143864889),(1521,25146780335),(1523,17139791922840),(1525,11974267141663),(1526,4583551325958077983),(1530,33341663349),(1534,4474830784305046031),(1536,7048438627709449),(1550,14866129955985),(1559,8950598596857908),(1572,4583550907071119412),(1580,1750498385116020253),(1582,4263158111562269),(1584,2291069634507192857),(1586,7049264363806857),(1589,46218897),(1598,8140396384300178),(1599,3284754175830805512),(1611,4475042723247745594),(1624,4295322396969738382),(1660,17075377105061),(1676,1848031427286888640031),(1677,17553723324064),(1678,3416945937627673),(1679,2143431396337335214212),(1680,3825396133021411864),(1681,4475042306634838036),(1687,5660817893913029146),(1688,19661701529113),(1689,16383072345223),(1690,4041570018404909113),(1691,16860475116164),(1692,8213794830508709),(1693,542478679135733543054102559),(1695,66968759),(1696,34140125819),(1697,10068163423646225),(1699,8672010659784870),(1701,5921439236297348),(1702,33074540210),(1703,56979122),(1704,10033596720490504),(1706,4476204769075349640),(1707,4439367835583327367),(1708,16655125145237),(1709,4404040798633028260),(1710,7330466345558057),(1711,17073757835401),(1713,8633115566756005),(1715,6415941900726809),(1716,295536007888346133676176406),(1717,28507736741),(1718,8775298040541844),(1720,6132957785691273),(1722,33347162275),(1723,13423695974022),(1724,2291601657314299973782),(1727,2051487103507484191878),(1733,4312736524929407112),(1736,7516303142908893722),(1738,576997368096435623181838),(1740,2356399941885481551010),(1741,7982875949593),(1742,8354461990884038),(1744,30254925845),(1745,34290909849),(1746,15489718126728),(1748,15489718126601),(1749,3753903964982386765),(1750,11686650724760081),(1751,30256766665),(1754,11757019469455886),(1759,30254860821),(1763,7261744984531480),(1764,16798347274957),(1765,7191378381820492),(1767,34273578134),(1770,2356327461936969899682),(1773,19527747515417),(1775,3970782161124006538),(1776,1876317633397928465),(1777,5678834495882040346),(1778,3248514064563375236),(1779,10103418794548232),(1780,12527378382359),(1781,1587239527471389704),(1793,45957265),(1795,8597867883039),(1796,8626016485650961),(1800,3811381663634455817759),(1806,33479305888),(1807,15147331818117),(1808,96431),(1813,25146769567),(1816,17136296487574),(1819,4087232486191633),(1822,8423450695245967),(1825,24603868826),(1835,1749476389053805076),(1836,1587239527874045964),(1837,2143575159334315774473),(1838,12944408406698),(1839,59091616),(1840,30253331089),(1848,3536461239548154380),(1861,59087513),(1868,19732832203793),(1891,4403485692672529),(1915,6415121025102389),(1916,2784589441151505),(1919,5849340670926377),(1921,12254925846072),(1929,2291836020415978098838),(1947,3212766661833941013),(1950,9856644067895313),(1952,2291438047230452351027),(1955,7330603511881781),(1960,17139789556377),(1967,8775501788309145),(1968,19661701529105),(1972,4205110286611468453),(1977,12254120541237),(1982,4258024136435341862),(2002,16860746704530),(2003,3416945931860500),(2005,2127673134846066202),(2006,8326479100428),(2007,16317309628629),(2024,10915477798539807),(2034,1750498175462418449),(2035,16654588274325),(2037,19670830431773),(2038,5552520190062520852),(2039,305071053644831502460243746953),(2040,25140739734),(2043,41756302),(2044,147225),(2047,59087561),(2048,66968763),(2049,14817640532420625),(2050,15489718391438),(2051,27836912270),(2052,49378979),(2053,30253355662),(2054,3284824958128164998),(2055,27836912143),(2056,30255718605),(2057,174877),(2058,12004196973291532),(2059,30248091278),(2060,213845),(2061,4494221511301360290),(2062,1578896606172082413016134),(2063,1088250721305268557792410),(2064,16454879108267),(2065,33479309472),(2067,4475677003494018184),(2068,2291005488493576087561),(2069,14183645126737),(2070,211743),(2071,30253593233),(2072,16455825723560),(2073,16861283575442),(2074,203589),(2075,166669),(2076,24608595625),(2077,28506688165),(2078,4406368689469977),(2079,146201),(2080,19322528609300),(2081,19528694905364),(2083,16797136956100),(2084,16797136956052),(2085,8989294401258658),(2086,10032979051555857),(2089,896327513966534466572),(2090,199463),(2091,4406372984437273),(2093,4403897478429210),(2094,33484288183),(2096,5660817893913029149),(2097,9857472864203286),(2099,4263157299952153),(2100,8989020060222626),(2101,1951427411780842591383071),(2102,59063961),(2104,2289908344344033814),(2105,33468277919),(2107,1660424740075221524),(2108,4406372983911449),(2109,11971292707437081),(2110,29711496882),(2111,14661857919129),(2114,9998691797842457),(2116,2183159165310745113),(2117,1154508745646549774870),(2120,65398935),(2121,23380884744733),(2122,10913279717174822),(2123,2254617815286635663541),(2124,11979542804607061),(2126,9857679023157780),(2127,33193800328),(2128,19527753808410),(2129,34290919640),(2130,25146780326),(2131,33484826777),(2132,5912387943879447048),(2133,4087235848452633),(2135,19661164658205),(2136,14538715573272081),(2137,11056628142729757),(2138,33481125529),(2139,1659296984070367240),(2140,4404105247472154),(2142,14868009003144),(2143,19533124090388),(2146,2273154701721233337481),(2147,161567),(2148,3753620981390799401),(2149,8670227180917398),(2151,8318658069502604),(2152,24202295917081),(2153,21516596377),(2155,19662106279450),(2157,59091664),(2158,2092913033848825864),(2160,66974903),(2161,34145354318),(2162,33479303328),(2164,6836922120737924),(2165,1071499419523797518348),(2166,19657938711054),(2167,33479309520),(2168,310071218169265385156247110810),(2169,17144229513944),(2170,1154455513346898949663),(2171,14595962014345),(2173,14321487286926),(2175,2301020790438196451913),(2180,31998188233),(2181,66972859),(2184,7047339143139972),(2186,34291178679),(2187,33468270233),(2188,30256763552),(2193,19670831480345),(2195,33479301792),(2197,23380216818244),(2198,38401764895),(2199,14252499100335),(2201,34131198488),(2202,17475180741144),(2204,34138538548),(2206,4583165600053393480),(2207,19674045363214),(2209,34291184366),(2210,11635106588817),(2212,1792492405704369972356),(2213,4475079208995975240),(2214,8318658068952716),(2215,4440069457809858217),(2216,14595962014349),(2217,3811453721503374023194),(2220,6885977045511994415),(2221,8987851014893218),(2222,17075374756020),(2223,1533938093599765516),(2225,2254899825121440793),(2227,19662099986966),(2229,4602202692574348450),(2235,17548747562663),(2239,29174361781),(2240,10071464107322385),(2242,8989154671685282),(2243,4602447398061304482),(2244,38267547167),(2245,34290114223),(2246,11979107934351),(2247,4902736167321215502),(2250,159513),(2251,33065624711),(2254,8601357543961),(2255,1015996634260212034577),(2256,8210557758951063),(2258,19327233048093),(2261,5138402540597580826),(2262,33484292791),(2266,850136516596331980808),(2269,2125273305196244578966),(2270,19533124090380),(2271,2289908344344033817),(2272,7469548514339352),(2274,4087445900257821),(2275,8738252460667415),(2276,4475042307978095134),(2277,30240748174),(2278,17478938051124),(2280,32943220404),(2281,15421656855129),(2282,2273371085609177016470),(2285,8949633556180527),(2286,49111200),(2287,17484860682810),(2288,49110688),(2290,32927468181),(2291,3241229961411097),(2293,8949221254522910),(2294,14248461811354),(2295,9859949053882897),(2296,19662099986969),(2297,30251761809),(2299,34129113616),(2300,34143793736),(2301,34282487967),(2302,19661703626254),(2304,16861284100275),(2305,4473986771714353718),(2306,2887520679655385105),(2307,23529862289),(2308,6415946446025239),(2309,8527493062551195),(2311,25282045103),(2312,8322989976095),(2313,14038137640073),(2316,5173551107811849236),(2317,4406369501080095),(2319,5851608278916649),(2320,10106306902647834),(2322,15969947823752),(2324,25279151761),(2326,15147331820165),(2328,7895964702025872),(2329,29711496874),(2330,4403268670215762066),(2331,17075377134260),(2334,6626091412509193),(2336,15147331832453),(2337,14041762306692),(2338,27417975433),(2339,14045251968653),(2340,17555470255266),(2341,34150087289),(2343,46218905),(2344,31326309001),(2347,16035841395332),(2348,96401),(2350,2300120141372454679190),(2353,96425),(2355,33344797726),(2356,2208609392785905769614),(2359,4259470416373979850),(2360,32140282060),(2361,14183645102673),(2362,23664078479),(2363,30239173780),(2366,4472477100292633),(2367,14321487269511),(2368,33484820633),(2369,31769116),(2372,33330086440),(2375,78481),(2376,12803069782666),(2377,33344802856),(2380,17140329846928),(2381,59095193),(2382,11089403298981900),(2383,30256738961),(2386,1996002546301737705101),(2387,11565311006345),(2388,4475462592138362904),(2389,13766481745545),(2391,30253596825),(2393,15832234676391),(2394,4421564264797527208),(2396,17141397548697),(2397,4493056915609301650),(2399,17552509595286),(2400,33476144821),(2401,3357093644141876775),(2402,8600408595733648),(2403,2584130318511991168525),(2408,17486880005263),(2416,33484820681),(2418,2253878925622256140),(2420,34291162799),(2421,2263931329684378308758),(2424,10071464107324433)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28653,get4 s28653 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28653 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5bfa52672f8dd2024811e09997a25cf9c0e57c411f72f82ce836866a0a68219007c7da14e879a1898632052801e0a7811e5b7429f0a79e1e77a85f61a7869a7b99e3a3b59d7d0a7cdfa72f8ae28d6859295a411f18c863a18987da1e6801e052853a1088a722a68dee19b839a1019cbe872811e7b995d250895262f696f5047c3ba93b832a01b829e009810e2708d6e5bf811e1e1439b052839a2c9a046114442318c86261f6879a007853a108844d114dee617d44230b3866a108444f18c86261f6879a007853a1018ae2391a402108dee65bf44070a897990eedee65c2401f052801e0ee8dfa05a95fa096907105ac2ce0b683a21f498fa41a401f1f691ca465877e5b895225b38b7a00796ca05a941e8428f2240284025b59c3a8c296da0fcceba5b9401f46587ae1ea96e6573801e41e43bb0ee87b61e997290eed70e1f097450e7d80250e42fb5e182fa5e6414b37c814a41c413304c8faa5b2438f74c9fd50ddceb65e542bf0eb82c292ea1a50a8d5ee5e1a512024973a54c82a20af97860beceba5e742bf1ea8e5e0ae8df25e184fa3ed826a5bf87a226f91aa06590710a8c7aa0be82be1ea8e5e0cd8b7a0aea25a13e8fb63cd826a3c78fb280c90a68de832e05486420dd94221e88d7a1b8943236482a23a1a2562628d1a23c87fa24b942d0ddcbda5de8d7a5bf42fb1ea8e5e0ae978689684fa3ed8eba3cd85f609a94423ec8bda0cb97821908dc20bbc7a21b842bf50d8f522f696fa35e9775099ce160bb82660af42ef5bf82ee0be95da54a833681e942a0f29cbe2bf97310bec092366a4361ce86465418f960d095e672f83ca4fe82e32b2a2c50afc2be5be426709982e23b082ef5d095f690897250b8cec25c142bf5c6978e69d95e9099d5f25c0973e5c89c0e5e840fb19ba402361a14d021d5fe0f180fa2b9983a18f905e0b182be806808672f829e1b287e5089cae23dc41a318586b1056e0264d7414f1b09a6d04ecc360178801044e2d605181c102dc96e278407b2e1a19d018cc5669c405731584da3364037371a091002c036142800a02d811201585de0188ec201e803604e80623b0811253740630028056357814a02d813a142896601894ee69f8519018c00a01585de04e814a0448d5e02d850a25994e244996a60669a7e63a4057052811202d813a259850a00d805601891161469059022cec2537807b81e96a1018ce6601e814a2c880624598b22399813a044814a0228e6e0028e0a8a780b6259850a00d8dd20538d9a3b09a6a772826e09e94d1053c34285c99f9022caa2394903e8e98aa62ac94e1018c08a03f800a3828e6639b9a8e114a09601e814e015814a04480b604e896614280368a78b422c8815a3948a762a88722190822620681a20188935089c3422de822609ba10a3c88f923c4838e0b8978a1d282650b8e4e6248422753b81ab3b094dd056c34244f94aa0898f6501ec13a3018e6e3999ab20538e0a03f808a0029a8e1c8909e021807a3ab886e17c8569053c0fe022800a3998e6a056814e399814a91b8e0a04e8ba606a829a6a68a11099e16e038a13a59b41ab3188e66052a46e08680b5053cd1a03f814a022800a14280362de8e6639b8e562c89ab269f8d5228f814e3cb90b25fa8e85053c14a04480b604e896614280360d0a1424118f65015c00a189800a0538eae2a68a7269f808a03f82e204e8b2206a829a7d7805506ace6e399866e002808a0b8814a02d8b4a2c88e520998dd28a4842208640570028b4a0538eae2a68036142896604e80b6044814a903808a03f82e239b83a606a8a7269f83422de8e562ce8b222e9826a0a6836a24f8f1a3eb82ee91aa58a82380160688c6e204a48e888a05668f856a0159afe13d9cb60be42ef14280362de800a2d28eae2a689660d0826a0da8f263be8f223e48b2202282e229c813a0a6893e0e981aa05e8a922fa9a7e903814a04480b63998e6a36499f2319839e11985ee242856a03298ca05488a626281fa0bb97a64f342ef1ab9fda1908f5e02441a32d08b22937414f39b814e14c800a17a85fa0688e6602280fe3548d5a3a78b4a903814a04480b604e896614280362d08b222e982ee0dd83926a3866e0ee8e529188a3e0998ad28a4881e10889268159e8d0eec3422de8b423958b2209a836a3c78f2e41390b20e78a129628aa22b48a26632a04e33884820ee8d1a249a0563728bb277b943e63a43bb3a1a51236697890e7d9f2313847213aa5250ddc14a022813a3998b4a2c8839a25da3f687499f23168e5201e85690bbc7e20528dd204e829a39b800a06881aa02d8e662d283926a3866e086826610884166f2414f399808a00280fe3548d5a3a78b4a903814a04480b604e8966142803639a8e6e2d08e562ce8b222e9839e7fb83a619d82da0bb87ce0dd829a374821a14b8552108814e874437729d80fe0d08b7a394893e7d7a46a09a829228c8a2a0da806e01e8f1a912890a24d856a3eb89ea815840613d9aba0bec7729449131) (ReplayFast.packedGroup 6 0x534858a044802a667866a4ef865e67f969665b9d8e2b799ca20f89c26d7880a2c78b222c9897a3f7879a952979209f9ae26a5851218c856e6cea4e119dc9c22f3465f00a999e19a93be05789aa19d80da5a5980a05f865e8764677162866f1e69c4119ad17e044465f3cf8efa07e41b30ef81b24d9461f3509809162d9fe044861e00a999e534992a19a93be39783420ef8f4e1ada0462c99c860ba898a4d08f1a3c98fae42d8efa19799ca270a3da680809265b980a1eb8dea036876e3a6858a081465f0d093423c98fea6d687ea6809282197466b39783be3d386b68118b267218b468f9a40e1659a01187d9fe044802a667866a187465f4d08f1a0c18fae3968b962dd88c2265865e34e8d3e1a5902a3a58d1e29589f61db8be66da466b0ed8b7664a94d25a5a2466308f3661e8f1e4d08669187c61e64a466b3bc93bd187c3b6187866e4ef94d2397802a66793423c6a05a19d868e37e866a68046772dd976e5a5466f0449a020f38a85187c3b600a999e18793be4d08f1a816868e00a999e0ed861e4ef93423c6a05a19d8e5e2dd8e0a69f8d36197866b672a3161ab465f2658bb5187c676534811200a999e0f3a3e6187996e19799fa0f3969667280922728cb28968bce2c88f363ce8a723a88f1e3c4a37a3e18152032863a6c5465f2dd88c22e48ac620e99fa397969602482ae1d18de66be9ad1187c3ce17ec266089459702499ca65b895260243d7879861d0edc3360d096510e9e5ca602411304481a317e99ed04bd962279411356b992a53499ee044812e06883a6052865e19b41a317b802a66781a22af802a6678b761e8839a00f83b64ef83d619a98dd068cabe17b82da111865a37e96d269f90723a98b4a39a83b606893be0f5929104bd9ee04b81110e9c22617b412f04b85ed089c00a870411317d99ed00ac02a7458111042c69e257402b00a81122e0a24e0429a361ad410b534810a044802a89382265a78f4e1ad422700a811227493be0428b822f289ba8939ffe1659975042c02a044a24e19d8f4e042992900ac02a0449ffe65b402b0e9802a04482263dc8a7288586b719d99fd0e9c1120ef96960448b820e9a1de2628ae20f393be67286ca53443a704483be5a594d2044802a0f393be16583a619d45971ad99d10e9c3ce4efa21629c83a656c833616546cb0ab8ac62e6883a2c146b71609a0500ac1120f393be0ef802a67f9ffe19d82265a5992a534996e68099ca0ab8ac61eea2462c08e8e0d1a33d19dd9fa3ad9a0100ad9fe04483be00a99fa5a594d22e0a1de26282267ff83ce4ef996e37c8ae23938caa6f099c900ac1120f393be0ef9ffe534992a5a5996e00a8e5e0e98676024868e7fca3dd19dca7629c9a9e1ca86428bb85de60243a77ff996e8088f722628e2e67241a30b6872a06883a517ccdbe4784113236811267b41cb5f181c9165c2ae0f393be41f8e6e41c9ffe29c8dde65c8f722b190ee673421b1d09f55072c796086410b7ff8b828938bc62f289d22a8898a26e93be534969665b99fa67282ae6f081ca77c8e1e2c0402b7ff8b8294d8f4e1f383ce4a2801a56b94d25a599fe67ea07a1e89879006cae21658df2452802a30283ea00683e63938cde04284e5044d5ae19d85f2044999d1abd6967b098091a7c2ca382872a3d89a7e1f687e21ad8959044c5f617b8df21e48c7e47d8c2218a869e36c868e816904a1a893be453996e0398cba4d2907239a8d6a803a31a06d81111a8c3c2332469f05285ed18acaf288b8b8a18a469b3eba0c11a3c09289696951a0c2b64c7467719d85ee17d80e6052467719d85ee38290722d285f60529a7e1a082da0e9872a46688051a0c5f62eb812f05287a204b839919dc5f2024980a1e994d268e987a1e8919a7d9873e5de466b4a487a237c90721f6919a52183b619a93bd19bd8e23ae98dd19ad9765df89b2247465f68e98823ae987d18dc2ca197462b2bca30e05242b304082b1185debe1c845ff18b8d2517ec5f641f85ef17b9a0117cc5f217dd9fe3b099f917cc5ee680907e64a45ef3ae99fd177c3461eca44269841a3327880680d81a1161c26e17645832678e2d154e34a3e1454b15d85627d78d0105adc5605a43b30a9983a5e6431f2b983b20b0831d151c3c28a242972d98e7900fc01a00f829626f450b14297da58087b65ab453b0d0965514bcb926c8419b09b8199148c27a2dba02a849450b5f69655136c2ca0f444b31ee8bd9122cdfa8488729120ccfa422447339883461eea44289144671f2953d114caf2364a0b90c4c3121149daa1a39f2d114c69a1a09da50c4de7279b9d8901bc31201b8291113c2ca11144231d4826e2b29cb10eec79a1f6439b09981490ddcdf2970434f035873e63f429f0ab8abe273401f00782671e887d9086e2fe0b2a14a194a3763838721070c71a327821906fc0a607081be0d38f5a953421b1178462382a32d047cc4e22c401f18986321f6879a14e801e047821a096d79e0dd9799086c25a870411f)) (q (ReplayFast.packedGroup 6 0x69989ed122c48a6ad4dbf228a555362cc9e3e08d8a1184d9b3938aea0454d8f2139a7e0794d8b008864a35c4d8796885a935fe1461ac8aea3158165356c5ae3fe4aef30b8d1a04588a22bb4d5766a99b63ae99b906ad4ee06a94f1323ca9232385f5354cd0a341cc9e201805a1188e0a03090722d08d069344d4732c82f934fc4ba9499a7e10e8cb134ee1927db4d2b7179c4e725a58671d4d0b3218d6e3598bee342a1f60594d1f18c85ae5b74c2b30a9c99346cd1a4889edd346cd1a11ea47a7a54d1b70c847671f4d03232a4fd319dc5e1699c9530bcc6630b9f7211d9ead332de9611e9edd30adeaa11e9ef1141c50672948ef30a9fa630a88ed16accca16a4cdb73d847e7494ccb3329d4a1699d4d332c5be16c9ec516add5e7bb85aa7c44c2f30b8c6532edf1a16d9f9132cccb27ab9c3212f9e9532cccb212984aa7274cb37dc84ae71f4c637ee9f1a16e9d6530bc49211f9e95282cc2a7eb8c2e74a48ef23b9d29125ca0a318847e1259c31141dc5e1419c0131ddc5e72985ba7004c637ab9c9e11e9ef516bc5ae3189efe1699f2116bdf127e685ae7bb4c6b3d08ba669f8eae29c8459319def679684aa7b74c6317085b67b14c377e49eee1259c9530bc8ee7e94c2b6d588f223a9d1d309d5965678eb6566494f2539d05302c3160c38a9d2f7cdae2f74c0354b8ec254e4bfb56f8beb5708be73ad95c52e8e33a4ba4b8b315807d13fc07213f4b6766c99aa3b099b52c7c5825444b074f593d23ae93c51afdc0e64c457f56fa50656d41df57195b63ae95c1075c1de6fb81d670041df07781ea73241bb60998163b0982902bc10e0458af202b40b302c81b912ec57e92586be68a44a34f493c63b093cd127c49e70c84ba7ab449f128849e72748674c48612551406721980652c0c24217a896e06f4aef225892d138c4e232485d60834adf2288ac309089ed2a5d31256180da4fa4a672aa8a6519dcade19d4a8764f98f21e99821062ca864c3818a4bf4a8705f81825504a7f2baa0b90f5cdf294c83d529bd9c664687ba59e4a3f275836528dcda68e094f9244c3ae0b0891128ccee68764a2b1f28c71234cada234a091289cc9217d4a171e694a1284c27a4d749f71d19615233db92233492722e8925279c26a09c8a3600a49df5ab8eb65a9499b09c8159263c79a1f549773968e5e65449673c493350afca7a2ea82bd252ce0e252495f4278ba1256e422623494f71a81d2754494724f8cd900dce6a2c886062b6828a00d48272db8b76667462f190862d0c7e1ee209831d17bc27217b49273fb878d247d8ca30b490b2b38b7e91681763018aed0eac7aa0ea4907241a39108ecc2608e459337e859104ec8f604e40df2db80dd069c98e06948ff3008e490eace5e23f40eb0ea80e9241ce1658748fb2679bc1234cd8243e48b339c8d8d21bd7fa58281865a1481b24f8cd5112c4421129c3e92084e500dc0363074817410a295204d68620e966d1fcdf7a7c385ba75646ef53786ee684476337087611fac782905878d1d8e1221d847af93e80911e1cfae859476f1dba12d1dfc9fe7f7476f24f86b11d8cdc220d828a7a88fc692886b11cbc9fe2f48b8622ea1e11bec81628e46ef02498868df99311b8c81228e46cb35e814917bcb6e17b46b7057a2bd1abcb928a9462f18b86dd028c65272e871a6a78a7e14586ce028469f0cd834259746972538e99056c15e056468f0749d0d19ac42e7b8415b0568361197c27a09c946d18dc2f607b833918be1321b646230b29c61185ca9e1b3a565114c45202445f73918f0639345ef3e2935d071cdea2e59fd60ae81c5171cdfa0b28615165ce7e23e458b34b8d2915bca0e3699a45159ce0a24143b710b9cf90e9d26e49aa2d50cfc88209442d77d09ede1be9f650a8c2a257d402b00a95ad072c1ca18d41a30f287d9044e486159402b044802a0ee83ca06842bf27782bd00ac11200aa0da00a811267b85ee47d85f500ac02a66781120ed82d60cf93be5a58e8a67f8eba0e399ee024a5721ad433f04483c20b58e8a0ed802a667969667f9a823ae99ee8f983a60cfa1ca95c89ca16543a764a99fe3ae99ee3a29a820f081ce2e5999e2dd862e0cfa1ca95c87e6272809267282ba23087a261e80fa838a16617186461cc8fba82a902e3df86226d8433f3a286b50b5c2d600a833e4ef992a667815e5a583a667f433f0b59a0204483c22e996966028b9a0cf99ee2b9a3e66d1a536021996e67e8b1a957810a5de8ce22b0845a272809232b842e7e899ca0ae8de66cb8f010cfd28a4a1921a17d42d70b5811200a999e0cf93be5a59a022c3a5366728b22974433f04483ca70142d704499ee4a1928a68090c617d411304495ad09fc00e0cf4113162811200a999e09f8f4e0efa02e31d9fe20b5865e4ef815e5349a02024866a15b980a1f09cde922a48e7069b4a036996d15bc56e35b903a73b466b0efa3c1197c58a044827e187c3be7f88a7680b8bce08a879a914456f680861e672427f) (ReplayFast.packedGroup 6 0x210810d015ccf615e83de1dd9f95000c00e6eb9bb201a804a15c84c232480560188aea00085e6016814237e80be185404f12f9f75003c63a012857201a84c20198c9e20185e6016846203080be06f934e013800e01e81221ac814e111412394984a212f81ed01edd267c69d66074936a16c9f91013c06206188562a09ac26a29ba204e8122074804e23d807906fc06a019884e01285721308c9e179805a11880c202f9a5a695818600b800e0fa81be8ad8e0a41c841e00241bf2fb84ba1098dfa1ac8e4e1b09a9d061cc563f2406718e806a0128572130806606186260c381be0fe9a7e08b84be3fe9f7a7c385b67d9422f7ee8cba3fe41bf01281be12f81ee1fc936907bc68e75641bf7499d6631881d24da4187019806a0128572130818613f86260e94187019806a01285721309c9e6fb81be06183fa69f823e3fe4187729850631d8f764da95463b7818506fc57a17882d5061c15e08e4067012857201a80030fa8c9231585361308626050843a00380c202fa4ae0008fc9012c04a06f8632012853e7ac806a0618c9e21385e61189ca209f823623683167ed891612b80667e94187012853e7ac81867ed81ee0c3418701a8c92189820e06141ef12a9f75012c63a14f806a08b85e632781ee18c846209f88da0c5891601a85e618c805a201884e0128cb2949a16a1de839d0c5cc9e1188d063408d6d08bc53e01a81ee18c86260c5822e0e9cd8e079a16a12e431707b8cb20c3c632023404b2139c5e70c9c0233c8c3a348906624e804a72542df85a89d611a423f717823e72942d77179c9e1419ca67258cf21dd423f16d9c9507bc06a32484d208d81ee189820d08dc53e1348eca32483ea179934e01681420b7800e00b80c2354823e09f8236382a2b641ca57e3138b3a002889a6a79e261b9a58228f8d1508dcbee35ba00e05941ef18e8626061c06a134843a69f814209f853e3b2808e08d8b0607b806a3b284d20509a663fe818638342434da93b635093d508dcc763fe408f023a52507bdd461299d59075c1d6253406b1f5863201a41e307885a674081ee7c541e37e381ee74641bf08d9e2d065c19674881d2758419707b81e2732410716f9c9502bc07269b408f4d282f901ac06a1f5407f38d8e3a86280ad01ee06e058406b01e806a01f808e041819615c83e618e824231591aa478419737c907e0fb863a189934a41c8d7200e81969534107949808f18e807a0238df201f8ba606f83e601c8242315888647887da00b8a023028105090cdf231f8d9906fc07a0238df241f806a15c8c2e0fb86264d2814a41c8d0e35c8c86399803a80d8489023c07e01e806a02383e601c862614781ba1f685ae16a8b8a2c080a66a581be0438c321d783160c38d4e25c8092229842e31b9b1e834a195023cc2e6af8ce234e889623b892e2d9407f18e807e46a82420f9807a949907e37c86261478d1e35f814a41c81961b094861c6839e34a407f18e806a123824201e807e41f8626147934a0528d7e36c86c21c68d2a0238c36024847a2cd82d5023cdf241c8b224d283e631591e203f916243c87f605783a501fc242189851e06e8d0a01f808e7b78b36713407f315807e16b424301a857213d83ee346807a5e195325e6a52641f973a397834218e907a090800a1ac8c7e35e8d9250e85a200a4243346953241f973a0d08b6246a935241e800a3318d7a5d3802a4538ab6412904e3eba03218b877101ec07a1898ffa0ed807a0be84ba18e86263fe86f6090806a30b8aee2288dbe2bc89ea232882e0eb9ae20f68c8e261482f37282f91bdc62634683b71478d8616b424312e82fa01e806a20b82422b78ac22278e4e37e86263fe86f60ed809120bc2fa01a848e18e86f70778d560578b05123dcfa743848e6fb447b1bd82d5023cc66169848e7d9407b189806a18e847a1478d5a4d38d6e2fb83e612e82fa2c18ffa20b892e30a807a86787ee41ba076336808e2c6883e803893239388b61ac8df637e9a968f286c20248f6e80f842e8ed9eed24ccc86225820a10b80923f282da0b283d27059cda07b9e2920bc1de12e82fa3558a0a057906e6b59cfa748a58210b89ae639447b18e84791d6cc861d6447b12e82fa0778b0611e892e30b8d1a20b8dca2bb8c5222589fe2e18ad60c38cde24c8b2a322447b11e8d55383e1c66754dcb7799df611d9e1920bcc2e20b8d19336cad62baa07511ec15e11e8a0a73ea4a23364c2b2c9a29911ecc2a7be8dca11e9eb223c9cf5372dca223c9bed342dec67c3848e717420b73e9c4e07b9ef101ac52618e8626372806a3429a9608283ae1f64d0b372806a1898d0a16a91ca2e981ba4718df241c8b3a52180ad342c62616a8ff90f6cbee0f68d09372c53e054860e372817a3838d1a9498df2052907235e802a46991aa5e6935254c97865218b7a2a9974e26ca0a5383cd1a0be4dcb18985aa34696dd0fcc5aa5b683f25b84b3712f9ef524dc0be3f2488327b888a2208b1a2cd812f24d812d27bc9ea))) (q (q (ReplayFast.packedGroup 6 0x5058dda53e418700a822e061821e5ac8246376a051087d98a08796bd08bd516572955a56293160ab80da4cf420f41c87a2002420b01c8b8226e8bca86d9ffe1e88122374829a00a83be167820a8f5822e083821f0368245082d55e3ad956101cc07253b807203f8b827ff8b9e08289fe86d9cbe2b383be1f381221e8800a306a1c241c8eaa3818dfe20691123019082632879a162a5222d3890e23399f26aa856a0ff84f62a394224fe942a1409425082c072082802a08787a2002829a87081963658dd208fc65e5e99dc9065cdd251d9a42065827a772421f01c812353c8eb653d407309f93ce09f821e3d3820a2e09ffe08fa1b62629a222de87a2002a1c241c8eaa8e38dde37f8d36444826a632807204883360da8f1a3c8a1623c49e7a65a41238e3966e5a1812220496462b19e7a2e487363c29a4a406423f09f821e3d3820a7ff802a2ac82720b582de01c823e37696850b7c2727ff87961a79bb63c88f120b7996a5a182ae79e42df1e5869e6ed8f1a8169a865ac42d7082802a09c827e0878f4e7ff998a67985da5af427f09f9cbe1f38ace27f821e3d3820a03f8b827ff8b9e1e8800a30690723aaa1c23818dfe20691123019082632879a9488b4e23399f26aa83fe2a380925ce95ee06696fd09fc20a087802a3d387a2002829a374a1c2167a41209097a63d2424358b9ace049421f087824267642470cd82ae0744243087820a7ff82424f39cbe0ef87a265f96b21619895090c21e09093cd061c02a4ca81866cd87964f04243082802a09c821e7ff87a2374829a08f83be5fa9d8508fc27201c823e4058f2e6ed879a1a7423f09c80f610089061769989087c20a087823b6778eb6678421f087a3ed08bc02a0ef823a08b8796374829a4f08eb61679b3658b423b4f8a0ae4cc422f3ad932e12c939d087c22e160821e00a9cbe0ef82375ae8eb65ad421f26780da20e821e3c88ff66ed8b0a0d0895605e82361e6858259642370ef936508bdffe8fc421f09c8aca3f08f12402a1520bc8e2a03d420f00a87a2374829a167985d082d3ea56f820a2fe93125688f4e2c7420b7ff9585015cb6a01541ef65196b666d99de66099fe39883462aa87fe14b8e11078cab209c82f5075c88e6d041d32ac9bb609c9aa1065dace06541bf0a6859d067c3465db419751d873a52341932ac82726a8a17d061d3164f7932a12c9399053c34606740bf02f9415050d55a57293ee09d856d04ec7ba1f1956504bc19225741270ab83362db8272820a0c5048d66e036932902fd4fe1ee949902acde61c34077196872101cd37a58a9856176987501ae03a0918ff23ff817a4098f4629640671f79865015cb72667400301580021f5806608785e21338069019c06601580021f585e23b2a4c620183fa69f8d45019c0661f54003000805671087d6133a4b201acd8e12e804b0838ca202a81420b78d99000c7d6012a4c6710a4b20158002153852a1508c6a0be8ffa2c18c7601a84a607b404b931a4b2000807610f804a128854e01c404b10f84a2012a52501ddc429318056327846200b805a0008cfa0fa8ee235980622be4073075a5261508cb1012c1d6156804901adeb675185ba79a405700087d615387d60158002931854201aa52610f8c2d01ac0021f5a4b2710a4c6150852a01a805633e80be01d812231f8c2e0dd93525b7811601c8209048c056000a0623218ee280388ca20f8aea34b806a37c90721f68b222cb892a0e487ee8c691e102fc0021f5a4b2710854214a806a01583d602f8c2e0dd96de27a896e16a40bf321a06226d8ee1023c9be80d407b55b809101ac06a1f540770188d3101ac63201a40730788c6501ac7d618e80560008cfa01c85ea3598c9635b884a968806a12e8542940807612582f901dc1166a58aea01d88a501cc00201a854230b852a18983f101ac0020158cfa1208c868188d6289780020158c4a93840571f5800214a80561f540671508001015c002150806a015800201c80668a18cfe399860213a806216b8cbe47291c6307406701a86020194073356860201ac632015406716b81b9018cc5a4e8405702387d6019805616b934a0188e96189982d019cc2e0008c4a6ba8cee92484b9018df667bb84767a940577bf9eb611d9f79003c00e10e404f65f99823b09979000c0021f5404b1279e7671a84ae7ce400318c8001003cc9205080c224d400301a8002175800e3278d8a193400f003863a01a8002175830e147804a69f8cb20838ca212ea16a366404b0c3806a000851e17581e632c400f18e806a00085d610e81420088d121388eca003806a00085d610e81420088d1202f80c21388eca149851e0c3804a27b888a34f8dfa2208b162ca812d012c98206582427ad84a67de400f7299c0272585ca163400318e800e01a80022139ca20129d2a15c84c22019d6a07485e67c7936a16c9f95000c00e01a804a15c9f1e0009d2a0499fb67ef80560189ca2013830d018dbae6ec84c2079820e18e807202a84fe) (ReplayFast.packedGroup 6 0xe9a0462c99c8600a83c71e6809262683b736d99450ecc34240a407b555807a55f43a701587a20ef9cbe836a0462c99c8600a838b57093ea12695550ddd5c24fa935a555432300695910c1cdaa7f541eb37081ea08d42d73648f2240280f5093c3360db8f1a8169fd60244237370823508ec7c62f642372b8801a2df876d07ae1b6339888a1ac41bf94f8b1a0f1a3e62b88b9e85a90aa0b295fe97541a73968e62560405706f8bfa015815600a89f2006882622a81a608d87a253b9cc268897ea65f8296400879a07a423706f8bfa015815600a89f2006882606987a268897ea03d9b3640096b22d1861e07ac976676823665041bf00681a666c405706980564f341a700681ea22a815600a82d60698ae6730823a68a8d9666e99863108e1a32b860a0c8979d069c2d653d8bfa07a815600a81be00688aa0b599ba20982de320900e3fa90020c187fe36583ce09c87a218e8dd20a69dda8a8a1ee09381a627282390b7c8aa66141bf0b581ea055802a54087a237481be62a42d72fe81ea055802a00688aa3788eb60b58ae68179cc20b7998226299de20e87a262697ea38c860a32b83b10b5ceb653c81ea05587a20a68dd23ad802a167989907ac0568fb41230a68dd216740bf230a1e9015c01a0158e4286d9cbe0ef8bfa02f87a21e6869e0488b7a07a93423c68f228168f125ac8b0e53b82ae0b598a667a826e2709e7a66342d7891994107ad9c252d967664598c2619412353e96be68b99be628994e2dd98c102fcbfa0159cbe0ef8e4200687a21e680be3ad81ea05796ba627842204841eb61b94be81e967d02fc0be05796b60cd93423c6812281684220ab8f328b340bf52e986a59e8a6e2b2826e1d488c5015c01a07a82d6015837600a89f202f83ca0e987a2374879a25d83b60e2855e8a8832a1a797ea7919e3e4d09b0a238a3550cac3ca2b9801a8e582c292283290e2c3b60b581ea0dd87a20e9815e02f83ca00a801a374838a3a09cf10edc3760e980be0f281ea19da0da5ac8b0e67643a707a801a66c40bf0dd802a00682d607a87a20a68dd20e980be53b81db09c9d869028e821579d8102fc37600681ea0b587a20e98dd20a6802a0ef879a1a793423c8900a076947202f8701076c69e076840264b890612c98a50e9cdd20a6802a52d98661f782722ac8dda76183be59d4393876817a805438b3749cf273a8da62089ce2615437707a95bd0b5c1ea00695ca209802a0b58ae60f29a2e4b499be4b5a55e05787a2628827a0c396be21f891265399020cfc34294ea1650c3c15e2c383368af99e627099890b5c1ea572801a1e8802a20994fa66f98a209c8ab205783620568f226628f12402933603d8a1a64087fa0b589060ef909288c42d709c815a6628b0e0919b5267941eb07a802a2ab82d60c387a23ada0da5ae8333376989d0c5c01a66e430f2f982d757087a200a830e0b543130d085210b5c01a0b799c507ac2d62fa802a05783123ad81ea1e8947a148834228543130b58bea00a87a20c3c15e7d698990b5c2d6006999e0c399c652f82321e6991d0c3c01a0b7ceb666d42d70068c2509fc15e3c68fe20d89b7e6d642370d086ad07ac27221da0f5006dd1600683ce274413f04894ed01cc2365ac401b2e09ffe01c8ae22ef8f722f183be1f3813e4ba8ae226280fe00693ea2e794f653094f252b941220e8b7a0cd87a251ba0b600a814e3f58f1a0db836a09a879a18694961fe8b5e27f898a82e8dfa36b8e4e32a9a8e0cf8c9221c871617d81ea1328311053e1623a5838904fcb8201c8ae22f19ffe3dc80fe1f3801a0ef814e4c4813e08bd3d64f493764c98b7a630821f1e6939504fcb822b88bc60ef93121e5813d082e0ba9608d926cd802904fd3d64f493964c98b7a12c87ba00a813e421418737e8e4e1c6a072289414f2e080722b88bc67ff8f7203f87ce006814e0828b822b88bc608b81862b183be3dc80fe2ef898a2e7809208782b632a8e4e3778df637b827e0cd90ee678987241d99dd09fd6ba5ad9626460a33a93ea2c600a965a0cc872d08bc1862e08ae22f183be3dc87960368ac602482b608b8336091802a37089e6176a36a2de99dd08bd6b65968b7a0d081928da802a37089e5082c0722e08ae22f19ffe3dc80fe1f3801a053818603683be2ef898a82e8dfa3938caa082821f0368ac60879872677968209b8b7a0cd82ae8da421f0368ac623ea1525ad96263f68b7a3c7a10a083c79a596420b3648dfa96086ba00a87222db82720a9a1b9061cb822b88bc60ef8f727ff820a59a9982661809206187c62de89e6421420b2b8a0ba061cd9259a998265983366cd8182876802a3cd8dc23c79046614414f2e080722b88bc67ff8f7203f87ce00683be561814e06195a25449556024873677c41870619585053dffe2b88f722e08bc60ef95862b1879606195a2571951255f814e024418737e8e4e32a95a223e951101ccb827ff807226e8f722f2a1b629c8aa20ef802a08387a208281864fb9472)) (q (ReplayFast.packedGroup 6 0x2728d920a5900254480925688dea835413b006805601e80ea053959272f802a27ca1ca2e58ab206795c21e895120ab9312272955609d840240095a220e813a0aa419f0189585053c0ea0f3931104ece8e40640eb018807a01580ea8729cbe262802a053832204e8e5a1e895864faa1fe1718d920a590023eb951255580921e687c6067957d04ec322053805603a9cbe00aa1ca262806201e958e4fc951a87f8d920a590023eb879a1e881a6560a57204e955e0d1876a1919575067c346697414f03a9cbe00a806201e814e1e895120ab9586036933e555414f0c8805603aa0462d49cbe00a806201e958e54680da0ab879a1e89582557847209d908e1a2a1b903ac3ca4fa95c20f281ce018807a00695865448a960ab87a2555933e00a891e1e6957e1ee840a11c9c823ce8686801406301880ea05381ca07e8e5a0159cbe00a89f2006882619da1ca22a807a2b893264ea93b64ba83366b686ae067826a3c6900242893760dc8da608ace8623d8a2107ec0ea08a41cb03a806222a83ca4ba414f03a88aa4c440eb03a814e05782d619d9cbe07e8b7a0188b9601582ea2c3824e53081ca95c42eb057805672f802a27c86768728b7a01e968250488c26b6826a1e6965a0d0815a3c68371053c0560b5a1ca262867603a81fa2de806201e801a59c94b266583366b6826a0da814e3c642d703a81fa018807a01583ca0b5815e2de94120cd8b0e09393425308dfa0e58f1a805880a201a05a05ea27e1ca42d70f2806200694b107ec0ea01e801a07e867608799b507ec0620f294f103ac0622e595c239683222dc80ea0159cbe00a89f219da1ca01e8ae24fa951256888c2060819e17180921e69b2a55f419f6b686d21ac8e46228a13d03ac0620f293e9018c2d603a806272f802a2ac819e22a807a4c981fa0cda1724dd42d703a822b22a93d103ac19e015806272f802a09c867603a8b762e5807a2b8815e0d88f2240280f6364a0ba0b5824e5a088c208a42d70158ae2067806272f802a09c80ea05783623c8900a03d8d9282e87a20f1406303a819e2dd88aa01e80620b59b5e8058b7e05e802a09c82224c942d701880ea0678b7622a807a4c993b64f4833639681fa4dda3ce4118e963c686ae2ed89f209fc98a86d802907ec07a22a932606780561e581ea4e584b200a406306780ea22a80562b8801a057827e6d7a016202883e2708b7e05e8062952802a09c83623c88f264028efa03787fa6d288a603280a633481fa47488ea735427f03a819e0578b760158ae209f83362c3824e0e5820a5da8d4a61c427f01e80ea067821e396815e2dd82e622a8b960158ae2006968226588c208a802a2df81ea09f962609b83623c98fea6d687fa186879a301965a6ef8a4a0568e966a4422b27c82720d88f1a3c8815a402965a1008796589421f6778b0e5ad40630188d75067c0560679b5e2df802a0b9807a54482ae1e895560e283760e58bf5067c8aa4c495c239680ea2dc807a1e69512568819e55f40eb0c8807a00680ea6d7a0162d48b7e05e802a087827259e82230cd8a3103ac32222a807a015801a03a821e86d81ea26296724ea999661883360538f1a411421f0c8807a006802a2ac87a259c81db376986106bc4b24e440eb00699b501ec0ea01ea0da53d415b39783b103ac07a0ef80568118b267219cbe00a9a2a1e8879a024994a55b989d01ec3be015a0462c99c8672f802a05688aa1e880ea01e81ae4fa82d602441af0ba8352088a39501ec0ea05687a201581ae18e83be8118b269038b4622a9c8672f802a01e809237a82b60768a66648a4fa61c41db614a4fa642407b069807a5639576569895255340eb1e8815a2d180fe01583be8118b2622a9c8672f802a2b882ea006821e076914603a93e5087c7a201583be8118b267219cbe00a801a06b821e01e99121eb9861087d59a631986a93e991906bc15a01583be0baa02e7f8822a93a415b0ef80568118b267219cbe00a83a60f5815a1e881ae087937602493a61c49395087c15a087887e4ba421f0e987a205683be015a0462c99c864dd809293e821d06cc79a4e741af00693aa056c3d60e983be015a0462c99c862d48b1a72f802a0ba8ae20068b9e1e8848606c815a076815e02482d621fa3960b0831e3db832a03e896a06b826a2a78df611a833e1ff9d1274286f273f433f614833e64242d752b865e51b935e4008fae859879a52541db66d8092618995a52c827a369887e28799121e19001056c3a61e883d60ef80568118b267219cbe00a801a0b9829a0b581da05642d70b980920f699b5076c15e09c83620b581d9056c15e09c8ab2056836261698be2598f210f5c3be015a0462c99c8672f802a0f587a283683de4dd8ba202443df4f483d701582ea27083be0e98b968118b267219cbe00a89f22d4801a1e8a0da0f58e5a024865e0f683de51b94c2230879a52583426f1a1650f7c15e27ca33a0d898723c6879a1ab834261143db618a33a52c43d701583be72f87a2) (ReplayFast.packedGroup 6 0x478dcd02dc0563d3807a006802a1e8800a374829a87080b603880da974812251b8a3608f94ed048c12204e40e30a68dd2241941203896be58aa33a59140db0cd80da0538afe53e94c676392ed036c3360488ab2036a17205440b703a80b661999be2d594b5060e07e31141534de8b0e61d40b7586940602d9679053d2de2c39465048e0ce04840e3385827203889f677240eb2ab814e03a946237694b9053ce1658680e250141430cda14236a838504ec1266cd8bda90187be1cd97b5048c33683c824103ac336833a0f261a40e30b98a0e04840db6798b0e4f640676678d9601940b78ce963501ec07a1e88056006814a055802a22a800a8708f4e02d9cc25649586544809256f97ea56880bf37982ba18240b70558dd200a800a870829a55593ea16781421cd957101ec0561e8807a05295bd01ec7a2015800a3d3a1c21e6807a4c6930a4c092fa90d930501ec7a2015800a8708f4e1e68092379807a1ce957e54483aa3e9817e060954e97495a501ec7a2555406b2bd93e9018c1c269f4057006805601e806201a80b68729cbe262802a20980be1e880da038833604e80ea2729a2a67887fe27c88c253da1fe3648296400900e1ab8fea16540eb01a801a01e806202d80be1e880da72f802a03880ea2aa833103ac3364f886b662a40e3006805601e806201a80b602f87a20369cbe00a89f2209a1ca5b0963209e935e40090163cb879a5998e5e0d086ae0dc968e05789ca4f540db72f802a2aa967e6718dda61b40bf01882de1e8801a01a80b672f802a018807a02f96ba4f58b0e678867666140bf59f99c64ec995e61b833619d8dda850999a294a09902dc06a018807a00683ca0f380b61e880be08b92f502fc3ca0f380be5ae94f60578b760cd836e3c88f120ab9e7a09b989d02fd67e67194be4ec986e0cd8b7a0ab80da2b1826e8da40b70f383ca01a806201e80b65ae93d60cd8b0e4d08f1a81694f6661839267840b7018831501ad5c6018c05603a80e21e8819e8729cbe00a8186069813a0188e5a02d89ca1e6806a530987264885c609e87ba053809101ac33627c8b7602f86ae01a984502dc0ea1e880e2015819e72f802a06181a604e80b64dd92ea09e85c64d780924008fae1e6a1664e5414f053935d01ad002284406303a80e2015819e72f802a06181a604e8336872898a1e88b7602d806201e801a06b89ca1e6863a01a414f1a6900101acb9665199de07b814e39887ba230883a032815201a414f1ff8aaa05394f106bd2f24df85c609e938a4d790023eba16606c41a703a81860cd80560679cbe00a89f287287a20388b7602d80624e989ca06b8e5a614996609e8da606941af0189981069c6ae3c69002428822a0dc4187015819e72f802a27ca1ca03a87a20388b760188b9601e966a06189ca5ad96265a0827a230935e400815a083419f02d83ca0f392ea03a87a20f380b601e822d061c0b601e9325053e1fe364a1d6677413b0cd85ed038c0b603a8b960158ae2006819e06f813a4ea83ce055a1ca00a89ca27c8aaa03899b661894b2665827a36985c620e8a1e024814e40040e308e9b360918d9203887e282e863e5c4413b03a81be0cd819e02d8b960158ae2006879607a802a20989f22aa818687281a652ca57266d8e5a4ea89ca644809266587ba04e41a708284b208e98ad061c3ca0f381ae4b8414f37a9c2104ecdea0ae883a408901e6b48f4643086968fe40b703a8056069813a05789aa02d83364d08f223c9900a3fa87a20539cbe00a899a0a58fe6072414f03a87a202d833604e93423c6a05a9788fae069815e2dd80620158ae200683ca05394f2093945206186421e694961ee832d072c7fe8af82962408e8251d414f0cd93423c88f123f0838e26a815e2dd81ce2b880da2b182ae26683028da802a09a826e2df891e2428cce186a4821fe9be23f3887902dc1a604e80ea01e805602d9cbe00a899a1e8941258985c609e80924d790023eb879a859965902dc13a06980ea018807a015801a0f287ce053941205781ce2b880da266802a86d8b7e5c7891e2429bf26f99bea3a59bfa02d9bda1669182589960609b87361d29bde02495ee301a0ba37e81861128ed5053c3ca01e805607a802a266941104ec1a603a8056006814e72f802a2aa813a06f87a2076833652e986a171a1420c198c506fc07a0069671053c1a603a806201e805600683ca053802a08d94b259c83360368ac60ab81be2dea36a09b986106fc2ae61a826e79e8f0a816a3e21e68a6d069c0ea01880562b881be72f802a067815e07281a682e8d9271b94ae3da86d217141cb018807a59a41bf03a806201e83ca067966a0cd93423c6a05a52ba2461e69909069cb76093419f018801a656414f0f280ea01e801a2aa813a52e940637687a2518413b01e80562b8801a036824659e813a1e6964d04ec2460d0819216882b6364a0ba58d40eb0188b9601e805600680ea053a1ca72f898a00a89f2564813a5618aaa4fa931206fa1fe)))) (q (q (q (ReplayFast.packedGroup 6 0x376a38a59680f641f96b1053c0a62eb96b612e8ffa05f809240d98b21ef8f3e816898a26c89a23de904a660a1c6053883e34d85d20ac82f9074c1ca08aa271071c3d2099412309c8f363ce8f1e3c48635037d0523c4904e3c7904a816833609c82ae876a58e0ce405f01780de2eb84a1017c05e41f80de2eb8b05037c276072805e00a8aa602980de41f820e0cd97ea42540df00a827609e80a62eb80f60cd8f0e037812217f8ffa07199060ae87be3ed41c700a827a1f28892024412302980f60cd8f0e68a80a603d8bae12e81c602440df02980f60cd802a09d8f0e2eb84ba07281ea89a8c7204880a603d82ae0cd8f0e2eb84ba09e8aa62d8a142074a0ee6cd8f223c7874a364900a41382fa037a1a23b38862664412302980f60ab83362eb84ba2e38e926cd81223648a7e6604277072805e89c907e09142634e390124dc411b1ef8119083d6b23b096b5071caa60ae87c6273898a7f58f3a3c48f3680c89f20718bae89a827204680de0bd82fa1fe885a03288ae66041633ae96b902be3ca02b8319017c05e058825d017c05e072800a870802a0298092058817a58998ba5ac417b091809209e9f4d058c1ca052805d050c0a6589851a504405f083802a0d081ca017989e3c39a29017c12a0d089f22d88b8e39887ba3af805e625827a82181423ed8f1a3c7817a29890b640a904e3a688be1958d36250898a25f99d9017caa6017a2728e28db6114405f04a8eba2d8805e63094f1017c05e51b412b02980f75ae8eba5ad405f1ee8e620d08aa627c8b622e3827289182ae0a78f363cea4323c7a0324098f120ce80de04a82f601788620588eea81a80f630f880108bc0a65ad41eb0f082ca95d8f6a0988445044c11215d40a708b81ea02991f621f825f6508ec2651422f07a80a608b83ae0b083a23d6834a21f8b4a41c8dfe19e8eaa14c84b61e891f21f89e06007873202442531e98669029c0a618ca49e07a40a708e81ea0d48af208b83ae0b08baa2eb8f5a0e88b3e0299afe09487e20248626007a27290f8ff9094c1ea0eb826508ecbae12e422f07a83ae7218b4a87081ea21f83ae0b3822e19f87d20b098fa0e887e218c8fbd08bc1ea0eb82be099822d07acbae08f81e908ac14a09141eb072823a052800a07aa1c209182522d8822a8429945094cec2093c51a6504247401989908acabe3c88f1208a42431d280d6702423b08e8bae08fc79a000423b07a83e208e824208f8b622eb84ba2c199460d09a3a0248d4a42682f9090c23a07a823e2eb8ffa12e9a2a090994619086468398091090cb6265183428428e621ed903108fc1ca89c423b07a83e2072a27208dceba2d88bae12e8b066528342248851a35289b237e82fa20a998507ae266072814a07a422f8e6989508ad336024421337a87c28ac420f6528eba6514153116845e27f815107ed7e25b386825f041ef19082ed07acbae06a41db2eb8001072cbae04e415b2de8159070c7a26ad40ab1d180a9068c01a068403f1e8803d06fc01a1f641b337b8bdd06bc7a272e41a71e88211067c7a21b941971e886dd061c7a21b641831e889bd028c79e02841571ba834d054cdf623f414f4538b5a660a21266d413b1e88001048cac66ed8f1a3c88f1240289f209c80de406885e0bd40773808075047ceba65240f33648dc22a28029038c0e215940eb27f8ad618540e369f88060d740db3bf9ee102dc9fe2b6828a02d825102fc18285f40b72b486f9021d7f2698991901ec01a68340572b486e1006c056006806f1e88149019ca7a8c3401b01e806e055802a22a80563d3801a1e8800a870806602180b6730800a27c96b262597ea65f80926768b9a09e8aaa0a582ba20e82aa400977240640b7021805601e87a2002a1c201b815600a83ce3d39c065ac812253b4087006805601e806e1e88066002a1c2055802a22a8f4e0219cc202d97ea02496b666080be67740b701b80860159cc2006807a1e88066002a1c2055802a22a83ce3d3809218e879a0478de60ae9a32299987290d9921021c05601e806e1e8800a8708156374802a3d3829a02181961678241021c07a055829a015800a870802a365823d019d9b2002a1c2055802a22a8f4e03a80866e580665d7986a631874e1d940672098066618809209e873a03c40870f39c06021406f0158f4e01e806e3908ae60f28bce04287a202d80da1e680e24ca93da4de939a7039385038c02a3d380e25ac98962d79941038d6be0c398a1036c0b601b8e421e880560f2810a01e802a00688263d3879a03680e24dd80924e5a4364c940e34df939e62e9389036c79a2ab80563d3807a05780da02480e2047d62662e9659038c336376836e8c49845036c0da58b831259840db0cd85220db984e8c4984102dc01a66c87a2015806e01e8e4200a8f4e0068aae618967237699b501bc0563d3801a2e780b627fa1b672f8ace2df87a200290723aa8a9237f9112301806e2588b4e1e6a52101bcc0627f89e22358b4e097a46a01b8ec6) (ReplayFast.packedGroup 6 0x5b0412f5ef98a605f812b2b29bd5048cb7a352403b09c8ab2418833684e8f0a81682627f58039044c61251440fb18493c5020e54e6b8403b4d887ca4c840337d597b9008d78a0299535004c03a008801200c8045015c0fa0158081043d07e93340fb6ef8549015cb8683ea4667d2851200581760448c5a01540832b68b8683e808228e82867f38c0e044408303e881e020805503ec1760448c5e01540f703782ca80480a237e8dba2cc872a275892503ac1b62f540df198884502dc51e6b140ab2eb823e00d40a337e80ea1ca4047804804501dcc863ac405715885761458d3100bc6521c6805600b9aed015c1ae145851219488b20138186065828e0a08dc6115404f06b851206987a2804841a107909e028403701d80a65ad8036015807603d804e02a80b6091a42202440b7015834201d80f604899be640a25a3cd8f1e4d0a51e4f640ab03e9a21013c03601580f60488bae01380b62ae86a212880921ea82ba02a404f00d805601d80f60488bae6f4804e6888aba12880921ea80ab2d989ae273404f00d80766f4805603d81222eb84ba02487aa896863a3ce8f123e89a222ae89ce2d994f226489a63e180aa677804e032842a27181ba5d986c500dc07602996b603d8bae00d822612e403703780f60178bae00d84b9037c0b601580f603780fb2eb81aa8448245037c0a62eb814207140b701d80f668840773b0807603d80a65ac407703d81ca083805703d825d00de0fe0f0828a2b6a17a0b289fe2e986063828c3242e80761b3803611884c6063819e371814d00dc2ca01d828a0608ada2e989fe1b3803688aa17a38290ba18180de5788d5e371805602d810d03dc05e1b280f603e9945009ced681980260c940fb04780f7017812204b816204a816e1d880fa0d0a27202487aa89684fa03d8f3639893e23c79342671416f04a816204b816e89c8092066a26905bc12a058812e0178dc22f881b237781c21039bd22eb809289a82fa1eaa25a1cf8f3a72b8fa209a81ee1c14163048812e04a81620b2805e37e83422b589fe0298b622eb99b69478b064d0821e3c7a19641390426604163017a582074412f2eb80021e8812a04b8b5e89c412f04a805e2b5812237ea0ba1648e4e32a812e05b82ca3648bae00087a23ae99ba0588b0e661a3aa871416f04b81ce2eb80021e88eba05c412f04a8eba048812e94793d504bceba04b41633978b622e38ab62698bb2412904e4148f1e4298fc28de8e8623d88e621a8a56056412f37e8bae00087a2017a2724f599ba4b292ce53d863a248817a269899205b998604ba1c5048c122076825d048c0a601781ca07681ea0488162002a28634d86a62e18ba639d8bd2002a286490992206ca2d507ac1da651811e076c1da07a816207281220178b6208a800a091a1c202487aa908a25a0aea05a3ed904a09a881508ac23a076c1ca05281ea05881ca048805e2d8a27207680921eaa25a0ae84fa8168fb6398904a09a904289e41db076805e2b5a0ba08b8dfa07682ca01781b207a816207281222eb998227e8ffa252a29e0d941db07281ea076816107ac16207281ea083ce5e2eb84ba401800a13ea1c202441eb04881ca058805e2f48e5e2e180a607a81b208a8ba6002862a8a18e760248d36083422b07a81ca058805e2b58eba397989e13e80920b2a0ba08a822f20c8ed6113422b37e805e06c8ad605881ca0488bae66189fa3fea29e25285f507ac12207281620178bd23ae8e5e5f381ea002a1c28a1809234d81b2083c4fa1a9987247aa2d507ac1ca04881ce05cd89e08d94f5058c0a65ad81ca0298ec25ac80a60528161013cbae013414f2e9818238289da30ca17a42e8ca66cc8851048c1220538bae2c1800a87093d202980924dd9326703939503dc0a603d83c22eb809219182ba7838fb61cc826a15182f9048c63a3498121053c05e0488bae20d86a212841232eb814e0488172128814a2c1417305c994605c81d2002a1c20768246024819a53c41db05281d32d8a27289a98c268a41733ae81da05c814a6524173076817218e81d1076cec22eb84ba62581aa002a1c209341d33ae817b05283362d8a27253d892209b8abe0ab898a088824a8da414f0178bae05084a235e8b05050c63a026412307687a2029965a03d822605040df2529ba9009c02645e405f074867e017802a2eb81ea083814e03784ba002864a800809234d86a604881ba97499dd048c2ba19f8aa61ef97ea24640df053802a2a981d209e805e08383367f281ea19f907e037a26a17180920ae8fb61f19a29037c3362a98b620ab80de410a1a2268812266d9982871a01e876414f08381ea074867e00a822e0538d9e09785560898179053c02a07481ea08b8d92083827a19f814a05390aa02482ba0ed90fe655414f053805e07380a62eb83d245d414f00a805e07481ea08b8d922a9822a2bca14682e814d08bcaa6297422b08381ea00a81d219f814a2eb8ffa89a8a2a68a420f08b81eb074802a2a980a63698ec2)) (q (ReplayFast.packedGroup 6 0x3bf8e0637f87ea147a04203f8026014821600540531d28015009d46e0059dee50f9489005ccca71f4003007801200583d2009823e0299a0e0f480a601a94de2c1811e0d0800204887a26214027004801e00583d20299a0e004801e00583d2029823e128993200083421e8988604894dd005c05200783ae00484ba2bc805a0b290aa85a806e0209c4211387a20099ebe3609ab28198a060c98016225807e2c58a69020c0360b284ba37e8af20eb80fa14280021f3808101bd0aa1e6862219b85c603a80f5016c05200783ae004805a19b8036683809204780021e8988670396a1016c0522c1801e0048ffa184823e00d809201687ce0004053014806b01b8001014c01e0eb8012128805204e8225014c09201a8052039866e00d993a685895a5aa405302481ba014817e85787be3ce8f3e3e88f7a7e885d26858d36800803501ac06a039866e00d808f046993101ac09206e805205fa15e1ef8f3a3cf8fa23de9fa21748d3680080360719935014c10e00d81465954013570801e03883ca02393ea04a8ae20148dfa39385928d6801a71083be4c480d65448156004811620381661c6806a1d2955619486c2571809e714847670d406b7209c4a7238e961709551004c01e04a808e03880520069c420f293ea0ef95122e6931203588662b88dfa39385928d69ffe00495c6396809e551806a55f959205f8f3e3d183462dc976e3be95a208081f620288de23c84826ee8b11004c18629e95124fa931203580ea2b88dfa393801a2e780de05888ba249955637580122c9874a028877e6d780b20629bfd014c01e03883be0f2808e4fa8156189931202480525448fd2551415700687d5038c1de023c12a0078df201b9c4202383be2b88e4e019812a37c808e2b88e4e3d5801e0ef83ca2e980235908021023c01e04a806e023862a03883d1023c12a41f9c42023957e3bf93ea55180921cf8251023dc4204a801e3088c7e1e48af237c814a41e934a2ce8e6a0598c8635aa1960c29162023412b04a8bf9014c05255e412b007812a15f801a0f283be710815656f412b1e6864a710857e3bf83ca0ef93ea04a957255295161ef81bd04ad54654481ae02440ff0459ae280540ab0cd80d65f780aa65040672b88592870822669f80662d0816603f81b6802404f03598365b0812a68b402f0378336048812e194802e013802a7048195072cdc22f886b237d90bd070c7561cf938506fc73e19a418737d8aea5d4416b1ef87c660d4163718a34285240830208729027c7ba11940836dc9b6e18540534fd955254781861cf87be40d8f3a3c48fa284a8bc100fe1c239a8b422ce9a7e3828ba66e788060148c9e18580c235a8bba25e402305285f235e803d007c01e027802205883ba06f87da1e8917605a801a3fe80365378b0603587a214281c268780825aa41c362181223d4853906fc1621f681a300681dd060c17e6f3412f03598a61d5812d020c7ca05f9c1a0209d3d05cc02e3ce802a3c481e1058c5fa0274157060957d054e3ee4f3412b0cd80ab05f875604a409f06f809e007c01e1f8409f024816205580aa0278022537873e054862632d86ed058c0aa56d415702a809e008a3c25378153605842e0558b05053c03607740ab02780aa077409f0e6809d042d4e6524813a05c409f02483ba008857e00d87da1f887a2189814e1cc8215022c08a3e74023008809e00781ca0e682f9027c1be0088af202782ca3da90ca37e87da1e6a0ba45d804a1c9409f45d809d02bc09262186be5a8409f02480221f687a2027810a02b8af21e680363fe816210b87a207c815277e4147073963d027c09e57040af2bc80ae1ac8e46137a13d027c09e042c39a008409f5718eba56d402306f84ba04281a207083ba07482a20088c0200d91a2467814602741d30ee857e00d98e60ee857e00d81c207496a64ab92a605184b9074c3ba15f91761d0803605341cf0d096aa5808e5e00086fe1e89621053c4ba05381ba10b80d9070c3ba0de81c200781ca10141c306f81c1072c01a1f941c7703813a62241c345d83ba070857e00d993663a93ca6069a1610b8b7a7038692622826a1e8831a0799df5070c57e0cd81ba0248de608641af1d0819b10b87be7b8415b1e68e6e00441430ab931e7fc8381047c11e64c413763a819a5a9411b4169885034c0be68640cf09b82b604692a24aa93ca64d9a167a083422de8e5e85fa2c685b8f1a3c88a4629080d20338fae0958f9205687727f686aa04d8da23b4411b09b993202f9a0d001cab209c811a0018141069c7ca3d4419f1ec87aa5f4418f4e7966262d97e60cd87be11ba1ae3ce8f123e8818e07e8bc22939f55063d49a7e89449061d55210b9579060d3124fa951210d954505ed892622417795494e905cd46a703940d05be3be64d405b11b842e01681631f08a85016dece2ff805a0fe9f0a7cf85ba755414f02481ba1e9993103ec0fa60541434cb964a58380d60ad90568ca82fd001d0621f28005046d90660d811a) (ReplayFast.packedGroup 6 0x2e980562e1801200584ea0d684f1005cada27fa2ba24f9af20c2a091004c10228b84f28068c1210c400f077800215f80074668149000c0025e6800e000801e004801a0f283be00180168d68dfa2b88d923939c420198022072802a50e95ee71b9351008cb7a50e95ee4d480225b781a65bf40235b9970a05f826e0884017001801e004800e000825a0ef83ca006871e8709c42395803e01882a619095ee00996de1779739003c0025e68092000801e00483be005825a001801a0039c4257b81320ad82e68b38f523ce8f463c490ce5e796de5bf8e5a02581ca0848d3600a976a202839e0784017001801e00483be0068b9e00382e60009c4200893525b795ee0cd817e87680923cd8f3a3c78f12005973a5e5823202fa3de4d0802a09a974e20c9755005c01a1f5a216800860e29c8dde34d83360ad801a05f87be40d85ce3ce8f3e13d8fa23bea4661e08bbe190898a1c1820207f87464d5815e7ff9759004c0020be806a000a525003c002007800e0f29439003c002007800600384060be907e949400f0eb80a650d400754c8003000801e0ef80165ad801e00480020f283be0068006710803200594f22e7802e2b8a35a37e8e4e1648d924f49c6e00a89fe2dfa58286d877e06c800e2629a8e37e8e4e9609ed20359c4226380a218382d200e817e6f3a1d900ec0d660d97ba09b874a0909c820a48e96916875a723402f0cd81520139a225f58141005c01e0048002001801a71080320ef83ca00e802e00580724c9965a8d6834204880f2589401700c83ca2e7804a2b8a35a37e8e4e1648d920059c6e00a89fe96081b20039a8d005e35a3648ae21648dfa393801a2e7820a6cda3a24dd802a003874a2df877e7b48015012c2ae054807e035861205fa1da3ce8f3e3c48efa078827e080402f007801200083ca0ef80060069c4200c803a2e7898e037802e01c8ae28d68dfa393859205880b6375a3a22df877e0038052589402f001898e18380020069c42037801e00483ca0ef803200e8b9e0ab802e2b8a35a37e8e4e164816202d8dd68e88b7e86d877e003898a0149376035989e5ec81828c0402f004833600780020f283be001801a710803200e82ae03a815201f802e03581223ada30205c989500ec01a710813e4ba94125148ae2044817e00e94969729ec20578f3e52c8efa7ff8f7252b9b8e8c7403b4ba801a710945205f8336044813e2b8859237e8e4e8d68b9e26380de02d8162375a3a22dfa1b6028877e003898a0a980160dfa47a6f340330ef83ca382a1c21929a7e00f8b220188a760a98bbe190871671e803200e804a5ad8bbe262801a1f5860e4f483360359a221d58aca4c79bd63c28f1633aa05a3be8f720818085012c01a2e7804a4c980d6596819200a877e7009c7e71387560419609012c05a012a2ce3cd8fb20cb9395016c01a2e780d602a819200a877e7009c7e7138756124886e7279b5e338404b4da87b24e5403b53c80275049496009832e863a2cd00cce0a0198e4d009d4961ec9451001c0260078002006801200c804a00e9c420ef83ca001805900ec0020069c420078012000803201283be0f2809200e807201b8151012c01a71083ca027813d00cc02600780020ef83ca0068b9e0049c4200c804a008805b5ad805a0cd9a221d58142067818d016d3da070939e4cb938a4db8de60d09f55012c01a71083be0f28b9e00883be0f2804a035806e59680920d08b7a00682b61cf8192016406f02483360358b7a006873e049805b00a9c7e85ba1b60758115012c3be4c980924da81c20cd9f5637993cd00cc0020069c4200783be0f28b9e00c80232b88df23d58022393403302494123bf806e0169455009c66e00780020ef83ca0048026012907e001c0920f283be53c8ae22e7873e001802a27f81ca116808200c960e77f96c100cc0d61cf833605aa3e23ce8f122f082f2293826e00c40834c993e23bb936d012c04a04f8072054804e02480d61548fd260c404b3bf804a024982a1cf819a5ad404b53e948e50681ae516402719b802641f809200ec01e00480020278ae20ef8b9e1cf803a01296060cd8122049802a07297b1012cb9e2b8809e1cf80d601283be006808202c404b0129a4e11640b377f96b900ec73e4c9803a00a89fe116819a4da409f2b883be0f2801a2e792ea5049452024808305f806e1ef83fa6b28459009c66e00780020ef83ca004802604f8072054833601f80923f487be0509a2501fceda6094027007801200083ca0ef802619b801a056a21680087d63bf8a72381807e02780d6024866e00780020ef83ca006873e0208e8271f9f7603f8ee1020c73e19b801e00083be0f2801a004a15600a8b7e02089467129c9272280b611f9c2d027c1c24da809210b80da1ef9325020e1b62df801a04580fe2239ffe3b8a0421b5a42615c407f00694120169456522806f10b87be7bb405b02481ae514402719b802604f80720548336048812e3ad9895009c66e006815a39ba21680087d6))) (q (q (ReplayFast.packedGroup 4 0x2800218c83d20e6850a32d80362de9886537a3ce5a84023004800a00580020b28af237e90aa85a844e1ca8ed6135a179005c13a003801200d800a000863205280161f883ae2de94de024811e62182b6842826e1cd83421918f1a3c8a16e8458f9a3e480ca293870a1aa842a0fd84e5005c00e004803602b400b002919a000400b12e8226003800218c800a08f803605e816e63987e270389de0eb817609ba4fa034400b003800a000846e004801664c8342024988600882e206a40235388736033401f024808a64c988604d8109005c00218ca49e004800e002808d004c00218c898d002c00a2e9800218c803601780a61e6a3ba05689fe0f48ada004850e9078fde91987ea234835631e8bf237f82860c280463ac8a9e00a80ba03140132b6a01227f800a2e98012105841200580220078b260d58c7a01180ee0b184ee03080262a740172b689fe00a8016330801d00ae0122e98b260d58c7a0118432009cdfe83485161fa401f1e2801e1e385168048ba68348eb20098c9e3268c0a13b40271e3878a8048926810866601182c66ab40232e99af23358a9a01d40171e28016007c0423058671005c78e145878a8048ba6307a0d2199843201140132b6800a) (ReplayFast.packedGroup 3 0x800e001879a006800a0058b7a04794de00798c25a8401f001801a003801268440030f88001005c00e0688005004c00e001879a006814d003c00e004807a0014013001879a00d80061e8801a052857d003c0061e8822600187a2052800a000863a63580061e687a2006857e00d801d002e51e000400792c80030028006000863226395c200d9a0d002c00a00040070008006002c01a93140070008632002801637e8006110909a1f884da1ca40070038012002801600086320088026001809a37e82da1c8864200d98860478ffa537826e44787b66844027008800e0048036)) (ReplayFast.packedGroup 0 0x1801a0049a0e00480061e8801a6218012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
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
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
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
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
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
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  intro h16 h30 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28653 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z906 u22 22),(zp true [11,14,26] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1754,(zp true [22,38,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z187,(zp true [11,14] [16] 1 0 (by decide)),Z187,Z187⟩,⟨(R Z1065 u22 22),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1966,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1966,Z1966⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1196 u95 95),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,(zp true [19,25,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3401,(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),Z3401,Z3401⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z967,(zp true [11,19,62] [] 0 0 (by decide)),Z967,Z967⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1134 86),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1999,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1999,Z1999⟩,⟨Z2807,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨Z398,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨Z1254,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1254,Z1254⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,20] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,19,37] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1422,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk109.1.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3465,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 54 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z994,(zp true [11,26,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1869,(zp true [25,41,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z309,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z309,Z309⟩,⟨Z1150,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),Z1150,Z1150⟩,⟨Z2047,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z495,(R (R (zp true [41,55] [16] 0 0 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨Z1309,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1309,Z1309⟩,⟨bk107.1.2.2.1.1,(zp false [5,18] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3169 64),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u95 95),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [24,30] [40] 0 0 (by decide)) u95 95),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3546,(R (R (zp false [27,30,54] [] 0 0 (by decide)) u92 92) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1016,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2664,(zp false [3,39,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z350,(zp true [22,47] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1166,(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),Z1166,Z1166⟩,⟨Z2080,(zp true [37,59,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2988,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1342,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3276 64),(zp false [17,39,51] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u96 Z820 96),(zp true [7,41,59] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1590,(zp true [22,26,28] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨Z2483,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),Z2483,Z2483⟩,⟨Z3620,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u86 Z921 86),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1771,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zp true [11,28] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u86 Z1076 86),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1975,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z382,(zp true [26,47] [16] 1 0 (by decide)),Z382,Z382⟩,⟨Z1207,(zp true [14,22,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2175,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2175,Z2175⟩,⟨Z3047,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z3047,Z3047⟩⟩,⟨⟨Z602,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z602,Z602⟩,⟨Z1386,(zp true [19,26,37] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R u45 Z2312 45),(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3434,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z980,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z980,Z980⟩,⟨Z1833,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z247,Z247⟩,⟨(R u86 Z1138 86),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2017,(zp true [28,59,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2828,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),Z2828,Z2828⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1281,(zp true [14,28,41] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [17,18,24] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1429,(zp true [19,35,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨Z2329,(zp false [20,51] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3491,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,(zb 59 1 (by decide)),Z87,Z87⟩,⟨Z998,(zp true [11,28,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1877,(zp true [25,47,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z330,(zp true [14,62] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1154,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1154,Z1154⟩,⟨Z2051,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2946,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,(zp true [14,41,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,30] [40] 0 0 (by decide)) u95 95),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3218 64),(zp false [17,24,57] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z755,(zp true [7,28,37] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1517,(zp true [19,47,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3566,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z152,(zp true [7,11] [32] 0 1 (by decide)),Z152,Z152⟩,⟨Z1022,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1022,Z1022⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2674,(zp false [5,9,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z354,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z354,Z354⟩,⟨Z1173,(zp true [14,19,25] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2090,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z2090,Z2090⟩,⟨(R Z2995 u126 126),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1352,(zp true [19,22,38] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3325,(zp false [18,23,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z825 u78 78),(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R (R Z1672 u92 92) u95 95) 96),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u96 (R (R Z1672 u92 92) u95 95) 96),(R u96 (R (R Z1672 u92 92) u95 95) 96)⟩,⟨bk49.1.1.1.1.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u86 Z928 86),(zp true [11,19,25] [] 0 0 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1778,(zp true [22,47,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2522,(zp false [3,17,18] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,47] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u86 Z1123 86),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1988,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1988,Z1988⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z386,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z386,Z386⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(zp true [14,25,47] [] 0 0 (by decide)),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2180,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2180,Z2180⟩,⟨(R u64 Z3063 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,14,26] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [19,26,59] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk109.2.1.1.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3454,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 51 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z985,(zp true [11,25,37] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1850,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1142 86),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2025,(zp true [35,38,47] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2834 u120 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [37,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1293,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(zp true [7,22,26] [] 0 0 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1477,(zp true [19,37,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.2.2.2,(zp false [23,24] [40] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3500,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1002,(zp true [11,28,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1882,(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z340,(zp true [19,47] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1158,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1158,Z1158⟩,⟨Z2058,(zp true [37,41,59] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2964,(zp false [9,20,57] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R Z511 u78 78),(zp true [47,59] [16] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1323,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1323,Z1323⟩,⟨Z2242,(zp false [5,51] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z775 u95 95),(zp true [7,35,41] [] 0 0 (by decide)),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u96 (R u86 Z1556 86) 96),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3575,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,(zp true [7,28] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1034,(zp true [11,47,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1949,(zp true [26,41,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2679 u120 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z360,(zp true [25,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1180,(zp true [14,19,38] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R Z2098 u120 120),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z559,(zp true [7,11,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R Z1356 u92 92),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,20] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3357,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128),(zp true [22,28,59] [] 0 0 (by decide)),(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z957,(zp true [11,19,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1782,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u86 Z1127 86),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1993,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1993,Z1993⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [5,39,57] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z392,(zp true [28,35] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u96 (R u86 Z1238 86) 96),(zp true [14,25,62] [] 0 0 (by decide)),(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,⟨Z2203,(zp false [3,5] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z3076,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Z3076,Z3076⟩⟩,⟨⟨Z618,(zp true [7,14,62] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1415,(zp true [19,28,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk109.2.1.1.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3460,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 53 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z990,(zp true [11,25,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1860,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1860,Z1860⟩,⟨Z2575,(zp false [3,23,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u86 Z289 86),(zp true [14,35] [32] 0 1 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1146 86),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2041,(zp true [35,41,59] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2838 u120 120),(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z472,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z472,Z472⟩,⟨Z1304,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1304,Z1304⟩,⟨bk107.2.1.1.1.1,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z696 u30 30),(zp true [7,22,62] [] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1491 u30 30),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3521,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 61 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1006,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1006,Z1006⟩,⟨Z1887,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨(R Z2650 u56 56),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z346,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z346,Z346⟩,⟨Z1162,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2067,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2067,Z2067⟩,⟨Z2976,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1338,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1338,Z1338⟩,⟨bk43.2.1.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3263 u95 95),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z810,(zp true [7,37,62] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1586,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1586,Z1586⟩,⟨(R Z2457 u16 16),(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3591,(R (zp false [29,39,57] [] 0 0 (by decide)) u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z178,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z178,Z178⟩,⟨(R Z1041 u92 92),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1959,(zp true [26,47,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(zp true [25,59] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1187,(zp true [14,19,59] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [41,47,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,(zp true [19,25,37] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3392,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),Z3392,Z3392⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u95 95),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z907,(zp true [11,14,37] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1755,(zp true [22,41,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z188,(zp true [11,14] [32] 0 1 (by decide)),Z188,Z188⟩,⟨(R Z1067 u22 22),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1967,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1967,Z1967⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z379 u16 16),(zp true [26,37] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1198 u95 95),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3412,(zp false [18,39,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(zp true [11,22,26] [] 0 0 (by decide)),Z968,Z968⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,18,24] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1135 86),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2000,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2000,Z2000⟩,⟨(R Z2809 u56 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z400,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z400,Z400⟩,⟨Z1255,(zp true [14,26,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,23] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1423,(zp true [19,28,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.1.1.2,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3467,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 9 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z995,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨Z1873,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z310,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z310,Z310⟩,⟨Z1151,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1151,Z1151⟩,⟨Z2048,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2048,Z2048⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨Z1310,(zp true [14,38,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3183 u30 30),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,26,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u95 95),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3547,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,(zb 62 3 (by decide)),Z139,Z139⟩,⟨Z1018,(zp true [11,38,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk45.1.2.1.1.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2668,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z351,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z351,Z351⟩,⟨Z1167,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1167,Z1167⟩,⟨Z2082,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2082,Z2082⟩,⟨Z2992,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1343,(zp true [19,22,25] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3318,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z3318,Z3318⟩⟩,⟨⟨Z821,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨Z1591,(zp true [22,26,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2484 u128 128),(zp false [33,53] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3632,(R (zp false [30,33,54] [] 0 0 (by decide)) u95 95),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u86 Z922 86),(zp true [11,14,59] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1772,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z192,(zp true [11,35] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R u86 Z1077 86),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1982,(zp true [28,37,59] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2731,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z383,(zp true [26,47] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R (R Z1222 u22 22) u32 32),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2176,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2176,Z2176⟩,⟨Z3052,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),Z3052,Z3052⟩⟩,⟨⟨Z609,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1400,(zp true [19,26,38] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3436,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 10 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z982,(zp true [11,22,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1837,(zp true [25,35,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z249,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z249,Z249⟩,⟨(R u86 Z1139 86),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2018,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨Z2830,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z2830,Z2830⟩⟩,⟨⟨Z429,(zp true [35,41] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1283,(zp true [14,28,47] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3105,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1433,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3495,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,(m.conC 8 (by decide)),Z88,Z88⟩,⟨Z999,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨Z1879,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1879,Z1879⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z334,(zp true [19,22] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1155,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2053,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2053,Z2053⟩,⟨Z2958,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z507 u78 78),(zp true [41,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z772,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z772,Z772⟩,⟨(R u96 Z1546 96),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3569,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z158,Z158⟩,⟨Z1025,(zp true [11,41,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1939,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1939,Z1939⟩,⟨(R Z2675 u120 120),(zp false [5,9,53] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z356,(zp true [25,28] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1175,(zp true [14,19,26] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z2093,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z2997 u126 126),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1353,(zp true [19,22,41] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3326,(zp false [18,23,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128),(zp true [22,28,38] [] 0 0 (by decide)),(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128)⟩,⟨bk49.1.1.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z933,(zp true [11,19,26] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1779,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1124 86),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1990,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1990,Z1990⟩,⟨(R Z2759 u22 22),(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z388,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z388,Z388⟩,⟨(R u96 (R u86 Z1229 86) 96),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z2196,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z2196,Z2196⟩,⟨(R u64 Z3065 64),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u95 95),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3455,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 53 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z986,(zp true [11,25,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1853,(zp true [25,37,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z272 u22 22),(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1143 86),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2028,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2028,Z2028⟩,⟨(R Z2835 u120 120),(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,(zp true [37,41] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1299,(zp true [14,28,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u43 Z2225 43),(zp false [3,51] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,22,28] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1487 u30 30),(zp true [19,38,47] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk45.2.1.2.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3501,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1003,(zp true [11,35,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1884,(zp true [25,59,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z341,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨Z1159,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1159,Z1159⟩,⟨Z2060,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨Z2965,(zp false [9,23,24] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z512,(zp true [47,59] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1327,(zp true [14,47,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1583,(zp true [19,59,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,33] [46] 0 1 (by decide)) u30 30),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3578,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,(zp true [7,35] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R Z1036 u92 92),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1953,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2680 u120 120),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z363,(zp true [25,47] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1181,(zp true [14,19,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R Z2099 u120 120),(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z565,(zp true [7,11,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1359 u92 92),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3372,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R u96 (R Z1677 u92 92) 96) u128 128)⟩,⟨(R u49 Z2505 49),(zp false [3,5,23] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z958,(zp true [11,19,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1784,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u86 Z1131 86),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1994,(zp true [28,47,59] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2787,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),Z2787,Z2787⟩⟩,⟨⟨Z393,(zp true [28,37] [32] 0 1 (by decide)),Z393,Z393⟩,⟨(R u86 Z1239 86),(zp true [14,26,37] [] 0 0 (by decide)),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2204,(zp false [3,6] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3080,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,19,22] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1416,(zp true [19,28,47] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3462,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 54 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z991,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1862,(zp true [25,38,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [14,37] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1147 86),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2043,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2839,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2839,Z2839⟩⟩,⟨⟨Z475,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z475,Z475⟩,⟨Z1305,(zp true [14,37,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,9] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1497,(zp true [19,41,47] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.2.1.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3525,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1007,(zp true [11,37,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1888,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨(R Z2651 u56 56),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z347,(zp true [22,26] [16] 1 0 (by decide)),Z347,Z347⟩,⟨Z1163,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1163,Z1163⟩,⟨Z2076,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2076,Z2076⟩,⟨Z2982,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z2982,Z2982⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1339,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1339,Z1339⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3265 64),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u96 Z811 96),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1587,(zp true [22,25,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2476,(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),Z2476,Z2476⟩,⟨Z3593,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z183,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z183,Z183⟩,⟨Z1042,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1962,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1962,Z1962⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zp true [25,59] [32] 0 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1190,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1190,Z1190⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,11,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,(zp true [19,25,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3393,(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),Z3393,Z3393⟩⟩,⟨⟨Z883,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 41 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z908 u22 22),(zp true [11,14,41] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1756,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z189,(zp true [11,26] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1068,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1969,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,24,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z380,(zp true [26,41] [16] 1 0 (by decide)),Z380,Z380⟩,⟨(R Z1199 u95 95),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z592,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1384,(zp true [19,25,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,57] [46] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3432,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,(zb 47 0 (by decide)),Z35,Z35⟩,⟨Z970,(zp true [11,22,28] [] 0 0 (by decide)),Z970,Z970⟩,⟨bk107.1.1.2.2.2.2,(zp true [25,28,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1136 86),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2008,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2008,Z2008⟩,⟨(R Z2811 u56 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z402,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z402,Z402⟩,⟨Z1276,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3102 u92 92),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1427,(zp true [19,35,41] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk109.2.1.2.1.1,(zp false [20,33] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3488,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z996,(zp true [11,26,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1875,(zp true [25,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z320,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z320,Z320⟩,⟨Z1152,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2049,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z501,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z501,Z501⟩,⟨Z1311,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1311,Z1311⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3211,(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u95 95),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2382,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),Z2382,Z2382⟩,⟨Z3557,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,(zb 62 4 (by decide)),Z141,Z141⟩,⟨Z1019,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2669,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z2669,Z2669⟩⟩,⟨⟨Z352,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z352,Z352⟩,⟨Z1168,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1168,Z1168⟩,⟨Z2084,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2084,Z2084⟩,⟨(R Z2993 u126 126),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1350,(zp true [19,22,26] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3320,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u96 Z822 96),(zp true [7,47,59] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1592,(zp true [22,26,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2485 u128 128),(zp false [39,51] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u86 Z926 86),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1774,(zp true [22,47,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z193,(zp true [11,37] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1094,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1094,Z1094⟩,⟨Z1985,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1985,Z1985⟩,⟨Z2734,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z384,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(zp true [14,25,37] [] 0 0 (by decide)),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2177,(zp true [47,59,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3057 64),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1407 u92 92) u95 95),(zp true [19,26,47] [] 0 0 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3451,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z983,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z983,Z983⟩,⟨Z1838,(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),Z1838,Z1838⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z258,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨(R u86 Z1140 86),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2020,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2020,Z2020⟩,⟨Z2831,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1284,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1284,Z1284⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1435 u32 32),(zp true [19,37,59] [] 0 0 (by decide)),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk45.2.2.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3496,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1000,(zp true [11,28,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1880,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1880,Z1880⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z335,(zp true [19,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1156,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1156,Z1156⟩,⟨Z2054,(zp true [37,38,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2959,(zp false [9,17,39] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1321,(zp true [14,41,59] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3237,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z773 u95 95),(zp true [7,28,59] [] 0 0 (by decide)),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3572,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u95 95),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,14] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1028,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1028,Z1028⟩,⟨Z1943,(zp true [26,41,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2676 u120 120),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z357,(zp true [25,35] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1177,(zp true [14,19,28] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R Z2096 u120 120),(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2998 u126 126),(zp false [9,33,57] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1354 u92 92),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3327,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128),(zp true [22,28,47] [] 0 0 (by decide)),(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z936,(zp true [11,19,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1780,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨bk49.1.2.2.1.1,(zp false [3,17,24] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u86 Z1125 86),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1991,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1991,Z1991⟩,⟨(R u86 Z2770 86),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z389,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z389,Z389⟩,⟨(R u96 Z1232 96),(zp true [14,25,59] [] 0 0 (by decide)),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2201,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2201,Z2201⟩,⟨Z3067,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),Z3067,Z3067⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,14,59] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1411 u92 92) u95 95),(zp true [19,26,62] [] 0 0 (by decide)),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk109.2.1.1.2.1,(zp false [18,39] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3456,(R (zp false [20,30,54] [] 0 0 (by decide)) u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 53 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z988,(zp true [11,25,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1858,(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u86 Z283 86),(zp true [14,22] [16] 1 0 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1144 86),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2029,(zp true [35,38,59] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2836 u120 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z459,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1301,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1301,Z1301⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3517,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 7 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1004,(zp true [11,35,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1885,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨Z2628,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z343,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z343,Z343⟩,⟨Z1160,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2062,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2062,Z2062⟩,⟨Z2970,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [47,59] [32] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1328 u30 30),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3261 u95 95) u128 128),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z808,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z808,Z808⟩,⟨Z1584,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,39] [46] 0 1 (by decide)) u30 30),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3582,(R (zp false [29,33,57] [] 0 0 (by decide)) u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z172,(zp true [7,37] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R Z1037 u92 92),(zp true [11,47,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1955,(zp true [26,47,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2681,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z365,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨Z1184,(zp true [14,19,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R Z2100 u120 120),(zp true [38,59,62] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z573,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z573,Z573⟩,⟨Z1360,(zp true [19,25,26] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3375,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z959,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u86 Z1132 86),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1995,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1995,Z1995⟩,⟨Z2801,(zp false [6,9,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z394,(zp true [28,41] [32] 0 1 (by decide)),Z394,Z394⟩,⟨(R u96 (R u86 Z1241 86) 96),(zp true [14,26,41] [] 0 0 (by decide)),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2205,(zp false [3,9] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3092,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),Z3092,Z3092⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,19,25] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1417,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1417,Z1417⟩,⟨bk109.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3463,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 54 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(zp true [11,25,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1863,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zp true [14,41] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1148,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z2044,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2044,Z2044⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z478,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z478,Z478⟩,⟨Z1306,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z724,(zp true [7,25,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1498,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1498,Z1498⟩,⟨bk45.2.2.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3540,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 6 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1008,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1889,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1889,Z1889⟩,⟨Z2662,(zp false [3,39,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z348,(zp true [22,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1164,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2077,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2077,Z2077⟩,⟨Z2986,(zp false [9,24,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1340,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1340,Z1340⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3267 64),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z812,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z812,Z812⟩,⟨Z1588,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨Z2479,(R (zp false [30,53] [40] 0 0 (by decide)) u95 95),Z2479,Z2479⟩,⟨Z3595,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z184,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z184,Z184⟩,⟨(R Z1063 u22 22),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1964,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1193,(zp true [14,19,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(zp true [19,25,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3395,(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z3395,Z3395⟩⟩,⟨⟨(R Z904 u22 22),(zp true [11,14,19] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1731,(zp true [22,38,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u86 Z920 86),(zp true [11,14,47] [] 0 0 (by decide)),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1768,(zp true [22,41,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z190,(zp true [11,26] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R u86 Z1070 86),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1973,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1973,Z1973⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z381,(zp true [26,41] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1201,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z2155,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z596,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1385,(zp true [19,26,28] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3433,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z979,(zp true [11,22,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z244,Z244⟩,⟨(R u86 Z1137 86),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2012,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z2012,Z2012⟩,⟨Z2827,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Z2827,Z2827⟩⟩,⟨⟨Z405,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z405,Z405⟩,⟨Z1278,(zp true [14,28,37] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,19,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1428,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1428,Z1428⟩,⟨(R u109 Z2328 109),(zp false [20,39] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z997,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z997,Z997⟩,⟨Z1876,(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),Z1876,Z1876⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z328,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z328,Z328⟩,⟨Z1153,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),Z1153,Z1153⟩,⟨Z2050,(zp true [35,59,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2942,(zp false [9,17,24] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z505,(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),Z505,Z505⟩,⟨Z1315,(zp true [14,38,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3216 64),(zp false [17,24,39] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z750,(zp true [7,26,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1516 u95 95),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3564,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,(zb 62 5 (by decide)),Z146,Z146⟩,⟨Z1021,(zp true [11,41,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2670,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨Z353,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z353,Z353⟩,⟨Z1172,(zp true [14,19,22] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2086,(zp true [38,41,59] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R Z2994 u126 126),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1351,(zp true [19,22,28] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3322,(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u96 Z823 96),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1665 96),(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R Z2486 u128 128),(zp false [51,53] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u86 Z927 86),(zp true [11,19,22] [] 0 0 (by decide)),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1777,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1777,Z1777⟩,⟨(R u113 Z2521 113),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,(zp true [11,41] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R u86 Z1122 86),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1986,(zp true [28,37,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2751,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),Z2751,Z2751⟩⟩,⟨⟨Z385,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨(R (R Z1224 u22 22) u56 56),(zp true [14,25,41] [] 0 0 (by decide)),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2178,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2178,Z2178⟩,⟨Z3061,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),Z3061,Z3061⟩⟩,⟨⟨Z613,(zp true [7,14,19] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk109.1.2.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3452,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z984,(zp true [11,25,26] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1841,(zp true [25,35,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z262,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z262,Z262⟩,⟨(R u86 Z1141 86),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2021,(zp true [35,37,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2833,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2833,Z2833⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1292,(zp true [14,28,59] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,19,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk45.2.2.1.1.2.2,(zp false [20,57] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3498,(R (zp false [24,30,54] [] 0 0 (by decide)) u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1001,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1881,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1881,Z1881⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z336,(zp true [19,47] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1157,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2056,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2056,Z2056⟩,⟨Z2962,(zp false [9,17,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1322,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1322,Z1322⟩,⟨(R u107 Z2241 107),(zp false [5,33] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3248,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3248,Z3248⟩⟩,⟨⟨(R Z774 u95 95),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u86 Z1550 86),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u95 95),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3574,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,(zp true [7,26] [16] 1 0 (by decide)),Z160,Z160⟩,⟨Z1031,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨Z1947,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1947,Z1947⟩,⟨(R Z2677 u120 120),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z359,(zp true [25,37] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1178,(zp true [14,19,37] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2097,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2097,Z2097⟩,⟨Z2999,(zp false [9,39,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,25] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1355 u92 92),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3328,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,59,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z941,(zp true [11,19,37] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1781,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u86 Z1126 86),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1992,(zp true [28,41,59] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R u86 Z2779 86),(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z391,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z391,Z391⟩,⟨(R u96 Z1235 96),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2202,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2202,Z2202⟩,⟨(R u64 Z3070 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1412 u95 95),(zp true [19,28,38] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,51] [40] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3458,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 53 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z989,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1859,(zp true [25,37,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.1.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u86 Z285 86),(zp true [14,26] [16] 1 0 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1145 86),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2032,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2837 u120 120),(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z471,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z471,Z471⟩,⟨Z1302,(zp true [14,35,59] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3519,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 61 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1005,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1886,(zp true [26,28,37] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2648,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2648,Z2648⟩⟩,⟨⟨Z344,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z344,Z344⟩,⟨Z1161,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z2064,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2064,Z2064⟩,⟨Z2975,(zp false [9,23,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [47,59] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1330 u30 30),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z3262 u95 95) u128 128),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨(R u96 Z809 96),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1585,(zp true [22,25,26] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2435,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Z2435,Z2435⟩,⟨Z3589,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,(zp true [7,47] [32] 0 1 (by decide)),Z175,Z175⟩,⟨(R Z1040 u92 92),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1956,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1956,Z1956⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z366,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z366,Z366⟩,⟨Z1186,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z2101 u120 120),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [7,11,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1361,(zp true [19,25,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3378,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z962,(zp true [11,19,59] [] 0 0 (by decide)),Z962,Z962⟩,⟨bk107.1.1.2.1.2.2,(zp true [25,26,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u86 Z1133 86),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1996,(zp true [28,47,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2804,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z2804,Z2804⟩⟩,⟨⟨Z395,(zp true [28,47] [32] 0 1 (by decide)),Z395,Z395⟩,⟨(R u96 Z1244 96),(zp true [14,26,47] [] 0 0 (by decide)),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,(zp false [3,18] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R Z3099 u128 128),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,19,26] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1421,(zp true [19,28,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3464,(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 54 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z993,(zp true [11,26,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1866,(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z308,(zp true [14,47] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1149,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1149,Z1149⟩,⟨Z2046,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2046,Z2046⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z483,(zp true [41,47] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1307,(zp true [14,37,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3160 64),(zp false [17,23,51] [] 0 0 (by decide)),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1499,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨bk109.2.2.1.1.1,(R (zp false [24,29] [46] 0 1 (by decide)) u30 30),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3545,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1009,(zp true [11,37,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1890,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨Z2663,(zp false [3,39,54] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z349,(zp true [22,47] [16] 1 0 (by decide)),Z349,Z349⟩,⟨Z1165,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨Z2079,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z2079,Z2079⟩,⟨Z2987,(zp false [9,24,57] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1341,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1341,Z1341⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3270 64),(R (zp false [17,30,54] [] 0 0 (by decide)) u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u96 Z813 96),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1589,(zp true [22,25,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2482 u128 128),(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3613,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z186,Z186⟩,⟨(R Z1064 u22 22),(zp true [11,59,62] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1965,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [25,62] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1195 u95 95),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z589,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨Z1381,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1381,Z1381⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3399,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z905 u22 22),(zp true [11,14,25] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1742,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 38 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
