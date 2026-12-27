import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s39250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 1044939578966605886) (lf 57349)) (node (lf 1269787) (lf 83570400133144) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 109957605818432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 7674728317161321299980) (lf 1810643) (lf 1810643))) (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691323431) (lf 8321826844) (lf 3691323431) (lf 3691323431)) (node (lf 8412670172896167502018) (lf 950350790772703252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 8560036929110215540756) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 13087014940) (lf 1171471) (lf 1171471)) (node (lf 7449600039) (lf 8322285596) (lf 7449600039) (lf 7449600039)) (node (lf 59929625468941) (lf 1062965523690389572) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 1044936279357980728) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 10939760704) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 94565516705836) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 7674647250169005228040) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846282943) (lf 8781713118765142343716) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1071986465498316908) (lf 1204363)) (node (lf 10551960965571011592206) (lf 810731504132325400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3557138461) (lf 8322285632) (lf 3557138461) (lf 3557138461)) (node (lf 6241820749) (lf 882793497424855054) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 918833285130780700) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 116011228725310) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9003056024455457079316) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 107212987826206) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619602099) (lf 900806791725056030) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510062301325) (lf 7674485120582419595272) (lf 121510062301325) (lf 121510062301325)) (node (lf 1990771) (lf 1071984265401319528) (lf 1990771) (lf 1990771))) (node (node (lf 954846693886673028) (lf 810727101253779472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 918833285130879028) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 8781587035567761784900) (lf 4630814725)) (node (lf 855771900802187406) (lf 83570400428056) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148511) (lf 116007872749580) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 1062946278613024782) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 89620398735384) (lf 11476787339) (lf 11476787339)) (node (lf 3020251173) (lf 900822184887795740) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 116010289283114) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 828753601639153702) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992841) (lf 107214598045750) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639475) (lf 98960341893160) (lf 3825639475) (lf 3825639475)) (node (lf 100949364644900102929432590) (lf 6125057697579801018376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662517) (lf 8707628904894762926116) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282159251) (lf 774698305040252944) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 900819985864589366) (lf 31339638497305) (lf 31339638497305)) (node (lf 680007) (lf 765699906978791436) (lf 680007) (lf 680007)) (node (lf 3178773) (lf 801737502104109098) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 927828389891653660) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1098994316682887176) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 828750302298963988) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098442) (lf 107214866432028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 954873077803057180) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 127557510234216) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 1098971778305130538) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6493974569610265067656) (lf 102265521143866) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171285) (lf 109959484866600) (lf 7852171285) (lf 7852171285)) (node (lf 62127843434569) (lf 8781397851398063046664) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056315) (lf 7674674287159932289060) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929289) (lf 918813497142902800) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840795) (lf 954865381221597242) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 9002758782482003574796) (lf 5973385241) (lf 5973385241)) (node (lf 3178789) (lf 9003056036550084984874) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 936856486444400708) (lf 155655)) (node (lf 2080595979) (lf 711652308303462424) (lf 2080595979) (lf 2080595979)) (node (lf 8389140539) (lf 954875276826345536) (lf 8389140539) (lf 8389140539)) (node (lf 1728715) (lf 8707800028486463782924) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126456052375714) (lf 94562295316508) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172895966150788) (lf 950360686377500692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8707628896098669903892) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497675) (lf 13087146012) (lf 2080497675) (lf 2080497675)) (node (lf 1360147564766511118) (lf 774706001621647390) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 100344827939107644646129676) (lf 1098994321514725456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943823) (lf 1044939577892864062) (lf 16040943823) (lf 16040943823))) (node (node (lf 83417800140907063963435012) (lf 109962102308936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 918828890305691692) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791167120) (lf 7231952413996934955016) (lf 114912791167120) (lf 114912791167120)) (node (lf 3195139) (lf 9002776811174164250662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3506497) (lf 8707908135768241799218) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 819738701508034584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658630516849915559964) (lf 918844281589432392) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 6241755165) (lf 792723703900438542) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609028) (lf 878300893047848976) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 98963563118620) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 129753110380627) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 13086752808) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 86867861569566) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886822541) (lf 7674512142180183867400) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 6272640672762163413028) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813060) (lf 900799095143366672) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 828762948696850582) (lf 98963563216948) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311307415701) (lf 8707908112678497615880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 8707718977986822127654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 9003074065242245660740) (lf 13221568645)) (node (lf 88521290481808) (lf 954846690329395224) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911309471) (lf 116009215262728) (lf 105015911309471) (lf 105015911309471)) (node (lf 942147) (lf 8707745986390446866446) (lf 942147) (lf 942147))) (node (node (lf 7453250302387237781643) (lf 89620801110044) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 102261024309276) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1044926383753330726) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817679) (lf 100066497658934) (lf 114909770817679) (lf 114909770817679)) (node (lf 3557187621) (lf 100062001020968) (lf 3557187621) (lf 3557187621)) (node (lf 131405532717199) (lf 6789140484234552836104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443416757) (lf 882802294994272292) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 810727106085814288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 100062001102902) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974871) (lf 1044923083876270092) (lf 974871) (lf 974871)) (node (lf 3375385) (lf 936845490925469738) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 86869740339228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 950352989259120652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1071944682177413140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 13086752796) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 927853678659469340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893197963) (lf 950360688390766642) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 107763951992900) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 109964249595968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702591025331) (lf 8322416680) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434513) (lf 7674611221371986198536) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056427) (lf 9002839860469435924516) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349909) (lf 711652306021744664) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 7527172404258653405242) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 8707628891700623392780) (lf 14564368585) (lf 14564368585)) (node (lf 3309861) (lf 1044932981896839218) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1098986073030033476) (lf 1138821)) (node (lf 12550660251) (lf 83567179005976) (lf 12550660251) (lf 12550660251)) (node (lf 8389091373) (lf 954876376337989696) (lf 8389091373) (lf 8389091373)) (node (lf 1663131) (lf 9003056020057410568204) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 954857684640038940) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528711) (lf 1071972719723921428) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 1044931880506163220) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 819744752982736926) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879678096) (lf 810734801861902366) (lf 11879678096) (lf 11879678096)) (node (lf 114912724082829) (lf 792710509358055432) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 1044942876427747396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 13087244384) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 819754092523339828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 8781478916191355863048) (lf 1745107) (lf 1745107)) (node (lf 3285391) (lf 936845490657034278) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9002947957855609290808) (lf 1409359877)) (node (lf 88521357582479) (lf 7527109335172172431384) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 927853679867445324) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 792727002435371022) (lf 794719) (lf 794719))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 900819985864507420) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 134154579869812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227497) (lf 855774099891798052) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 44531361882121) (lf 94568939749420) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 918821193724297246) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707800064226900869260) (lf 765699906710355976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415253) (lf 7674593222366639472676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080563219) (lf 79171279880208) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 954862083492184116) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 9003074032256896827400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 8707800042780114944038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 9003074071839315427408) (lf 11074183301)) (node (lf 10805772432) (lf 86864103194652) (lf 10805772432) (lf 10805772432)) (node (lf 105015844192414) (lf 950357387037261832) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990885) (lf 8707908115977032499214) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 94568939094044) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315234829) (lf 112155286831132) (lf 7315234829) (lf 7315234829)) (node (lf 7969930299079227113608) (lf 1071972721200316458) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 96768433061930) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 107214598537270) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 109955995140136) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071971074416656526) (lf 8781388844198808289288) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007257) (lf 1071953479344177188) (lf 2007257) (lf 2007257))) (node (node (lf 10330573011789929414664) (lf 837748703850086416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639129) (lf 918834387863830582) (lf 12416639129) (lf 12416639129)) (node (lf 1777815) (lf 792723703766220812) (lf 1777815) (lf 1777815)) (node (lf 3490073) (lf 1098975077511102506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 102258474024988) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 950367282910494732) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 6789140490831622602772) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 113262784528412) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 112158508154908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162635) (lf 1098994319501459506) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824868412175078228012) (lf 130853696176238) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 113262784528448) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 819749698503360556) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 855780695350951944) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389615733) (lf 8707745998485074772004) (lf 8389615733) (lf 8389615733))) (node (node (lf 119307817394313) (lf 819738698689249304) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001528610987) (lf 918836586887086138) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 882802293383659532) (lf 14564270233) (lf 14564270233)) (node (lf 3424553) (lf 855785096081817656) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 1098992670099800144) (lf 1138823)) (node (lf 1946378261) (lf 774702703086764056) (lf 1946378261) (lf 1946378261)) (node (lf 8389140533) (lf 116554675683392) (lf 8389140533) (lf 8389140533)) (node (lf 6510321749) (lf 8707529813608332689422) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 819754091852234780) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 116009886548010) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 9002839851673342902292) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 107212987432990) (lf 113810124955787) (lf 113810124955787)) (node (lf 92484965266054652776169490) (lf 819742000042917918) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510062301381) (lf 8707493781512778776584) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792662171752) (lf 1062963872007028816) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117108257235077) (lf 684626316519211024) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 7527109350565335220276) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 8560145008904202862600) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 1098975077242667046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 8560226103384309628990) (lf 2483134469)) (node (lf 105014032031887) (lf 918817891968090136) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592311) (lf 954876379022393422) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 828759097989333006) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 107212584484888) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 100062001020956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 950352991003951142) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 1071946882005975076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724190736521) (lf 918841538447507508) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 86869741010974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1695823) (lf 936836692550746120) (lf 1695823) (lf 1695823)) (node (lf 13724904574675183108148) (lf 9002758795676143108132) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671562903) (lf 711647914283483152) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 837769590544482358) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 8559955859918876213260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440913) (lf 8781695105466144456742) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 837756396002066460) (lf 417827) (lf 417827)) (node (lf 614467) (lf 950373879711924232) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 738678309751390228) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 100066497314844) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 7516717084) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 116011228856382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 882798996190953514) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773257) (lf 900827140340645946) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339638464533) (lf 6442975272) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 6789149491433807593480) (lf 44535523156041) (lf 44535523156041)) (node (lf 1908921) (lf 8560090981101837107236) (lf 1908921) (lf 1908921))) (node (node (lf 10330573028832560971784) (lf 79171280175120) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228341811) (lf 100063880544310) (lf 4228341811) (lf 4228341811)) (node (lf 118761350283414) (lf 792724803277864972) (lf 118761350283414) (lf 118761350283414)) (node (lf 3359007) (lf 8560226092389193351210) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 113254932480028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 950352989393338382) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9002749779680795328532) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 116561319460892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210703) (lf 116554675683356) (lf 4228210703) (lf 4228210703)) (node (lf 59928820162629) (lf 1098994319904112696) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 936846589766008882) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 13087014976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 918828887084367916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843385361) (lf 1062946278210371592) (lf 62127843385361) (lf 62127843385361)) (node (lf 14020088513050675347548) (lf 9002947946860493013028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161576596) (lf 918817891967795224) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 102262903799866) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 1071953477733564428) (lf 761883) (lf 761883)) (node (lf 3260715) (lf 1071957878195994680) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 1062953977476120638) (lf 90117)) (node (lf 2080612379) (lf 83571205439512) (lf 2080612379) (lf 2080612379)) (node (lf 4362559541) (lf 109958679560256) (lf 4362559541) (lf 4362559541)) (node (lf 1810635) (lf 8560172032700990390284) (lf 1810635) (lf 1810635))) (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 810742494416699420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 950352989795991572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 8707610881700160389140) (lf 16443580645) (lf 16443580645))) (node (node (lf 2080514063) (lf 7516479516) (lf 2080514063) (lf 2080514063)) (node (lf 7449403407) (lf 8322416668) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939109294114947140) (lf 1098994320709419076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211051) (lf 1062950677867495480) (lf 7584211051) (lf 7584211051))) (node (node (lf 46730922074117) (lf 8322048064) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930803) (lf 94566322012204) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912724066449) (lf 8560090965708674318344) (lf 114912724066449) (lf 114912724066449)) (node (lf 16779165886) (lf 9003074047650059616292) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 1335435) (lf 3408193) (lf 1099008063262589036) (lf 1335435)) (node (lf 10551960982613777399830) (lf 819738699360550936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389042221) (lf 8322416704) (lf 8389042221) (lf 8389042221)) (node (lf 8389369941) (lf 936836692953399310) (lf 8389369941) (lf 8389369941))) (node (node (lf 900799099506311300) (lf 878285499884830736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999369) (lf 927840484519739420) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 116011631378500) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8781713109969049321492) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 107212987924510) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100617462112403) (lf 918821190502973470) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306155323533) (lf 8707502788712033533960) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 1099005863165591656) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813074) (lf 819734300642738192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 100617327796375) (lf 927840484519837748) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 8707800026287440527368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8707908145663846449220) (lf 9463472261)) (node (lf 855771900802154638) (lf 83571205734424) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341791) (lf 14161412191) (lf 4228341791) (lf 4228341791)) (node (lf 876645) (lf 1071953477867782158) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 107212584779800) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 918836583665713180) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 950357389318963242) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 855775199403425830) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 900827140072210486) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 98964368425000) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967751) (lf 6272631650169745866760) (lf 131405666967751) (lf 131405666967751)) (node (lf 134706483601589) (lf 801737501701455908) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546503) (lf 774698309066784784) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 918834384642506806) (lf 35737953443865) (lf 35737953443865)) (node (lf 974931) (lf 96767761809420) (lf 974931) (lf 974931)) (node (lf 3227925) (lf 828759099868381226) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 954849988058529820) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 950340894631034892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 936836693356052500) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136196747268) (lf 4295254044) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 109957605818396) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 129756533489772) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 97868347342898) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674566190327676371080) (lf 102262903431226) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 112158508154920) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 792727002032717832) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389615675) (lf 8560118002699601379364) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349911) (lf 954842294161932304) (lf 101715631349911) (lf 101715631349911)) (node (lf 8254873651) (lf 102261024358458) (lf 8254873651) (lf 8254873651)) (node (lf 6510288969) (lf 792727002301153292) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 9003074050948594499626) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 1044942877501489220) (lf 155659)) (node (lf 3959676955) (lf 7822131139562495524888) (lf 3959676955) (lf 3959676955)) (node (lf 3959857181) (lf 112156629106752) (lf 3959857181) (lf 3959857181)) (node (lf 2056403) (lf 8781587004781436207116) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869319544422404) (lf 3178869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 126455045701766) (lf 900814488306286620) (lf 126455045701766) (lf 126455045701766)) (node (lf 1630279) (lf 950367283447365652) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 801737500627714068) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497671) (lf 10939760668) (lf 2080497671) (lf 2080497671)) (node (lf 1360147564766478350) (lf 774706005648179230) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100344827939109294114897932) (lf 1062977069569114216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 1062953976402378814) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 109964249923656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 954857687324721196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912656949392) (lf 7674674271766769500168) (lf 114912656949392) (lf 114912656949392)) (node (lf 3227907) (lf 801737501835673638) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8707718987882426777656) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 819738703387082776) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126495391788) (lf 918844282663174216) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 8389369885) (lf 8560027918612425900046) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 878301992559493136) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 98964368424988) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485877828) (lf 129756533358700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071984270166769830) (lf 96768030408740) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9346855575561) (lf 116561319460904) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602810945683) (lf 86868935311390) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306960629901) (lf 8707529810309797806088) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846315699) (lf 792724804888477732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 918813493921284112) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 98964368523316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134705007206597) (lf 8781695088973470040072) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195149) (lf 9002866883166711824422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 8707908152260916215888) (lf 10000375941)) (node (lf 88521290481808) (lf 954846692208443416) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819325111) (lf 950349690455752712) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 8560226076996030562318) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 107212987154460) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 102262098051100) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 950373881993625642) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1062940782262845478) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 100063880069155) (lf 114910844559503) (lf 114910844559503)) (node (lf 3557187605) (lf 100063880069160) (lf 3557187605) (lf 3557187605)) (node (lf 131405532684431) (lf 7674584199774221926408) (lf 131405532684431) (lf 131405532684431)) (node (lf 134705544077493) (lf 936845490522816548) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 819734301314039824) (lf 1253401) (lf 1253401)) (node (lf 11511056563710483300376) (lf 100063074844726) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038938879508502) (lf 1062937482385784844) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3408153) (lf 1044931881982558250) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 94560953106460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 116010289037324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1098966279941685268) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 109964249595932) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 954875276826345500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 950363986925699122) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 114361021759568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 112161125400640) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 810742495222071340) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 8560054936911655288840) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056379) (lf 8707718976887310499876) (lf 2056379) (lf 2056379))) (node (node (lf 101715094446217) (lf 83565568294936) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 900822188377571386) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777877) (lf 801737500090843148) (lf 1777877) (lf 1777877)) (node (lf 3326245) (lf 1062947380406353970) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1044949474571255888) (lf 1204357)) (node (lf 12550627475) (lf 954846689523728408) (lf 12550627475) (lf 12550627475)) (node (lf 8389091357) (lf 113256140750912) (lf 8389091357) (lf 8389091357)) (node (lf 2056347) (lf 8781713105571002810380) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 94564442800156) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 1098994317488193556) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1062946279015677972) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 878301993499017246) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450128) (lf 810734802667208734) (lf 1450128) (lf 1450128)) (node (lf 130305886871749) (lf 6789032397843495747592) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 1062957274937262148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 684626310076760080) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 7822239241346715402292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 9002839845076273135624) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 1044931881714122790) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 105014166282391) (lf 7822257240352062128152) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244535) (lf 954875279510765644) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 7674611224670521081870) (lf 778319) (lf 778319))) (node (node (lf 5033271307) (lf 107212048302096) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 918834384642424860) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 950352990869733412) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 936838893184614436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023080250851340) (lf 107213927448620) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 133603213598867) (lf 954849989938020382) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854109071898132620) (lf 96767761776648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329300565) (lf 8560036937906308562980) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080563207) (lf 79172353622032) (lf 2080563207) (lf 2080563207)) (node (lf 31339772813353) (lf 954862085371232308) (lf 31339772813353) (lf 31339772813353)) (node (lf 8117540287063797563540) (lf 792711609138135052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326221) (lf 8781587019075087368230) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 9003083079038570184784) (lf 13221666949)) (node (lf 303139) (lf 774706000279355420) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 950360685572194312) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 8781695092272004923406) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 107213926793244) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318390292645) (lf 113254932676636) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 1098994318964588586) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 801734202898137130) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 102258876825635) (lf 97317584773261) (lf 97317584773261)) (node (lf 3825639461) (lf 112155286831144) (lf 3825639461) (lf 3825639461)) (node (lf 1071971074416623758) (lf 6272640657369000624136) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007225) (lf 1098975077108449316) (lf 2007225) (lf 2007225))) (node (node (lf 10330573028832560988180) (lf 900799095143661584) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 927841587118587958) (lf 12416622745) (lf 12416622745)) (node (lf 1728711) (lf 7674584201973245181964) (lf 1728711) (lf 1728711)) (node (lf 3522841) (lf 7674728333653995716650) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 4295295004) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 950373879980359692) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7674584206371291693076) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 116553869975580) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 113256140750876) (lf 4228210727) (lf 4228210727)) (node (lf 59928551710789) (lf 950367285863284792) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 134152231059572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 116559171977280) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 837764092986343468) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 882802293115224072) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389615725) (lf 8560226089090658467876) (lf 8389615725) (lf 8389615725))) (node (node (lf 119309428072601) (lf 837753097467166744) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816351084699) (lf 954865382027067450) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777817) (lf 936845488912203788) (lf 1777817) (lf 1777817)) (node (lf 3457321) (lf 882806693846089784) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1062977067220303976) (lf 1204359)) (node (lf 1946329101) (lf 774702707113295896) (lf 1946329101) (lf 1946329101)) (node (lf 4362444829) (lf 116555749425216) (lf 4362444829) (lf 4362444829)) (node (lf 6510321741) (lf 747685508603494414) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 837768490630152220) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 14161412256) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8707745989688981749780) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319406406334308386) (lf 819742001921966110) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306155323589) (lf 720654014831771656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171728) (lf 1071971071261786192) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117110136316053) (lf 711647907975233552) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 837768493180338228) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 7674728314962298044424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 8560090982201348735014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 9002947961154144174142) (lf 4630618117)) (node (lf 105014031999119) (lf 927825091357048856) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 116556554829908) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 882802293517877262) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 100063074762780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 116010289250342) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1098968479770247204) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520417992845) (lf 100059853537315) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061900174174208146) (lf 837764092583575592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929465414) (lf 1044923083607834632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676543674628493180980) (lf 792727003911766052) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893319) (lf 79169132494864) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 7527109351664846848054) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 8707529812508821061644) (lf 729159) (lf 729159)) (node (lf 3457297) (lf 9003056034351061729318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 86865713807388) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 936823495659749384) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 765699907515662356) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 100060054863900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8322023452) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 116011631509572) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 936842191719497770) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 918841538850160698) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864357) (lf 7516717096) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 7674593206973476683784) (lf 53331750412365) (lf 53331750412365)) (node (lf 1777849) (lf 8707664933691781955620) (lf 1777849) (lf 1777849))) (node (node (lf 88520954929301) (lf 79172353916944) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341803) (lf 900822184887844922) (lf 4228341803) (lf 4228341803)) (node (lf 1777753) (lf 7674593209172499939340) (lf 1777753) (lf 1777753)) (node (lf 3440927) (lf 8707800044979138199594) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (node (lf 1026919682161262724) (lf 116553870016540) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 116010289053710) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 792724803814735892) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 6442737692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600043) (lf 116555749425180) (lf 7449600043) (lf 7449600043)) (node (lf 44535388872717) (lf 950373883335802942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1098976176351641650) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 10939662400) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 927836086473326636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 62128917192721) (lf 1071953477465128968) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056431) (lf 8707908128071660404772) (lf 2056431) (lf 2056431))) (node (node (lf 7969822186296669536392) (lf 927825091356753944) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 918844280247222336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 1098975075497836556) (lf 614427) (lf 614427)) (node (lf 3359023) (lf 1098979475960266808) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 1071961176730878014) (lf 155653)) (node (lf 3959660571) (lf 6641539518842936737816) (lf 3959660571) (lf 3959660571)) (node (lf 4362559533) (lf 109959484866624) (lf 4362559533) (lf 4362559533)) (node (lf 2056413) (lf 8707745985290935238668) (lf 2056413) (lf 2056413))) (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 819749693805658140) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 116010289102868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8781397857995132813332) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 10939662364) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600015) (lf 86865713889310) (lf 7449600015) (lf 7449600015)) (node (lf 100344827885064449117683724) (lf 1044951125986181200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1098979474886524984) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801155093) (lf 13087244352) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 7822320301741961707564) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912791199944) (lf 8707664918298619166728) (lf 114912791199944) (lf 114912791199944)) (node (lf 3162371) (lf 792727004045983782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3440961) (lf 9002839868166017318962) (lf 1597579)) (node (lf 10551960982613777399822) (lf 7379517368183718068248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389042205) (lf 7600977402648716738632) (lf 8389042205) (lf 8389042205)) (node (lf 6241820701) (lf 1044923084010487822) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803497552822404) (lf 107212047613968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440740) (lf 954862082686615580) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120437257) (lf 116012436684880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764486) (lf 102265520603176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945179827) (lf 927828389891932190) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960629957) (lf 720657313366704136) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332403) (lf 1099008062188847212) (lf 8255332403) (lf 8255332403))) (node (node (lf 7822230218758660702340) (lf 837748699420655632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855785096552530086) (lf 954862082686713908) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 102762974726248130400632852) (lf 8781587002582412951560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293449) (lf 8707691956389057855526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 9003056050843736145988) (lf 10000343173)) (node (lf 855771350710796430) (lf 7822320290746845429784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 950336496316022792) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 7674674275065304383502) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 954870333587488792) (lf 11476885643) (lf 11476885643)) (node (lf 3020251149) (lf 927843783054671900) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906181) (lf 950360687853895722) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 882796797167697958) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059465) (lf 918841538581725238) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 837769590141796392) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 792723703497785352) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443547861) (lf 828759099465728036) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282224791) (lf 6715425569931664982032) (lf 12282224791) (lf 12282224791)) (node (lf 94298575369917379513745432) (lf 927841584031465526) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974919) (lf 828750301762093068) (lf 974919) (lf 974919)) (node (lf 3277077) (lf 855780697632653354) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 86867861291036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 116009215295500) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 1044923084413141012) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098436) (lf 10939269148) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 109958679560220) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 130856045117550) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930661) (lf 101166882226232) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674638247921714299016) (lf 107214866972730) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 116556554731560) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 6789167505832317108232) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332411) (lf 8707691955289546227748) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462601) (lf 79173159485456) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959775259) (lf 102262098100282) (lf 3959775259) (lf 3959775259)) (node (lf 6510288921) (lf 7674611223571009454092) (lf 6510288921) (lf 6510288921)) (node (lf 3227941) (lf 828760199782662194) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1062957276011003972) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 711652312329994264) (lf 10671579283) (lf 10671579283)) (node (lf 8389091381) (lf 112157702848576) (lf 8389091381) (lf 8389091381)) (node (lf 1728667) (lf 8707908114877520871436) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3228021) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 918828887084204060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 950373880517230612) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 828759098391986196) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301854223) (lf 13087244316) (lf 5301854223) (lf 5301854223)) (node (lf 1450156) (lf 810734798640676894) (lf 1450156) (lf 1450156)) (node (lf 114912724082885) (lf 1099005866588143720) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877774) (lf 1098982773421408318) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83418980840616371454885892) (lf 112163273179212) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 94566322274348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 828759099599945766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9002866893062316474424) (lf 1089541)) (node (lf 88521357615247) (lf 837753097870065688) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900732827557789724) (lf 927851480844189768) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 14832804045) (lf 8707601871202370748430) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 878304191582781456) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 837769590141796380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527523827993837576) (lf 130856044986478) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 801730904363253796) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 10939531304) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619585683) (lf 86869740617758) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132676) (lf 738678308946083848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126034063570387122) (lf 6567788577942053109796) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 2080579607) (lf 927820693310242832) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 918833288352202804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 9003056017858387312648) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 8707745999584586399782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 9003056057440805912656) (lf 11074117765)) (node (lf 10805821592) (lf 83571205996568) (lf 10805821592) (lf 10805821592)) (node (lf 12819325087) (lf 950352988990685192) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 8707800029585975410702) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 10939072540) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234853) (lf 102262903357468) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906121) (lf 1044951123436044330) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 1071947981517602854) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 100066497888310) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171315) (lf 102258876825640) (lf 7852171315) (lf 7852171315)) (node (lf 1071971074416656582) (lf 8560027915313891016712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1103514964915290292) (lf 1044931881579905060) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 819734305340571664) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 100063880151094) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777875) (lf 1098966279404814348) (lf 1777875) (lf 1777875)) (node (lf 3424537) (lf 1062946280492073002) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 98959536488476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 950357387305697292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 792723704303091732) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 112161125400604) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 112156629106716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634004080183119200394) (lf 950367285460631602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 127555161292904) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 112163272884288) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 810742499248603180) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 801737499822407688) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315707) (lf 9002866882067200196644) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280490633) (lf 774702701744455704) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610995) (lf 7600977394952135344186) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 828759097855115276) (lf 14564368537) (lf 14564368537)) (node (lf 3162407) (lf 1071954579661111346) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 1062963873080770640) (lf 1335429)) (node (lf 12550627467) (lf 83569326489624) (lf 12550627467) (lf 12550627467)) (node (lf 4362510381) (lf 113257214492736) (lf 4362510381) (lf 4362510381)) (node (lf 1126020867216195738) (lf 9003074034455920082956) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 94565516541980) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 116009483894820) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 6789203541226405904404) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431687) (lf 878304192522305566) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879678096) (lf 6863008537417445982238) (lf 11879678096) (lf 11879678096)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 1098986071956291652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 684626312492679184) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 819754096549871668) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 7231979435594699227144) (lf 1990867) (lf 1990867)) (node (lf 3318163) (lf 1062946280223637542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 7674728344649111994430) (lf 4630585349)) (node (lf 105014166282383) (lf 837753101896597528) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 112158508318796) (lf 4362592315) (lf 4362592315)) (node (lf 778271) (lf 8560054940210190172174) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 107212048400400) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 927841584031383580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 116010289233956) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 1044925284241702948) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1225023080250851336) (lf 98966985769012) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 6863008549520194945170) (lf 954849990743326750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854107422429315212) (lf 828750301493657608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 8707610890496253411364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 79173158928400) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 98964368785460) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 8559928838321111941132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375377) (lf 9002947947960004640806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 9003074085033454960744) (lf 13221798021)) (node (lf 319523) (lf 810734797835190300) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 950367282642059272) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 8781713106670514438158) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 98966985670684) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292621) (lf 116553870213148) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 116010423550002) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 828755800662409258) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 102265520652346) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825639445) (lf 113254932676648) (lf 3825639445) (lf 3825639445)) (node (lf 1071970524325265550) (lf 792724803009429512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443580601) (lf 6789203550022498926628) (lf 16443580601) (lf 16443580601))) (node (node (lf 84628054252196339615170568) (lf 927820693310537744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717040857240) (lf 954863184882860086) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728663) (lf 8560027917512914272268) (lf 1728663) (lf 1728663)) (node (lf 3391773) (lf 8560172049193664806954) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 810742502000967812) (lf 109955994943516) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1062965519932293132) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 8560027921910960783380) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 113257214492700) (lf 2886000655) (lf 2886000655)) (node (lf 42336231399437) (lf 950373882933149752) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 828760198708920370) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 116561319460928) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 837764097012875308) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 936845488643768328) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566573) (lf 8707800041680603316260) (lf 8389566573) (lf 8389566573))) (node (node (lf 6789122479188201341064) (lf 83567178907672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 954865383906115642) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 1044931879969292300) (lf 761931) (lf 761931)) (node (lf 3162411) (lf 936849889374634040) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1071984266475061352) (lf 1335431)) (node (lf 10478164980977407000588) (lf 810731500105793560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389140525) (lf 116556554731584) (lf 8389140525) (lf 8389140525)) (node (lf 8389402717) (lf 96767761825806) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 98960341893148) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 116010423418930) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 8707800032884510294036) (lf 7449927719) (lf 7449927719))) (node (node (lf 711647915559436422) (lf 918841536971112478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 837756396404949022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 792711608869699592) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 1098992669026058320) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117110136283269) (lf 79167521783824) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 837768495059386420) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 8707745983091911983112) (lf 51132995510293) (lf 51132995510293)) (node (lf 3547567) (lf 8707664934791293583398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 8707908142365311565886) (lf 2483200005)) (node (lf 720663361889681550) (lf 954846689523925016) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362592287) (lf 116556554960980) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 936845489046421518) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 100063880069148) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 950367284655325222) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 765703206855852070) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 100066497396790) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273685835922) (lf 94562295316520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 1062937482117349384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936101521842143284) (lf 7674611236765148987428) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282175639) (lf 954842291477217296) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542185) (lf 837769592691966006) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 738678309214519308) (lf 974937) (lf 974937)) (node (lf 3490065) (lf 9003074048749571244070) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 900806791724777500) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1044951121154342920) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 96767761874964) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 107214597963804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 918844280247222300) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 116012436815952) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1044928582776586282) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 107214866874426) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557072917) (lf 8322023464) (lf 3557072917) (lf 3557072917)) (node (lf 62127843434573) (lf 8560036922513145774088) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638143161) (lf 9002812838871671652388) (lf 15638143161) (lf 15638143161))) (node (node (lf 84122774184073) (lf 79173159223312) (lf 84122774184073) (lf 84122774184073)) (node (lf 8254906427) (lf 918836583665762362) (lf 8254906427) (lf 8254906427)) (node (lf 6510288981) (lf 8560036924712169029644) (lf 6510288981) (lf 6510288981)) (node (lf 3473695) (lf 8781587021274110623786) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 6442778652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 116009215361044) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 6789149498030877360148) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 10939531292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 116556554731548) (lf 7449436175) (lf 7449436175)) (node (lf 59928820162573) (lf 1062965523287736382) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833036972) (lf 855785095008075832) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46730922074131) (lf 13087146048) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098977826827436180) (lf 954857684640202796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858317001) (lf 1098975075229401096) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056383) (lf 8781695104366632828964) (lf 2056383) (lf 2056383))) (node (node (lf 7969822190145161576584) (lf 954846689523630104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 927851479636181056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 8560090967907697573900) (lf 1007643) (lf 1007643)) (node (lf 3457327) (lf 882809992380973118) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 1098982774495150142) (lf 90119)) (node (lf 2080595987) (lf 6862900447727854010392) (lf 2080595987) (lf 2080595987)) (node (lf 4362559517) (lf 927853678659469376) (lf 4362559517) (lf 4362559517)) (node (lf 1810587) (lf 8560226075896518934540) (lf 1810587) (lf 1810587))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100066766635142) (lf 837764092583575580) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670170696942895236) (lf 950357387842568212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 792727002838024212) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301739535) (lf 7516741660) (lf 5301739535) (lf 5301739535)) (node (lf 1360147563424301070) (lf 86869740421150) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 100344827939109294114947084) (lf 1062965524495695952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 936853186835775550) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 900814491796176940) (lf 65424767508531) (lf 65424767508531)) (node (lf 114912791199888) (lf 7010591485112017682440) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 8560054953404329705510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3473729) (lf 8707746006181656166450) (lf 1335443)) (node (lf 10551960982613777367054) (lf 7527091320773662916632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8388976669) (lf 7822338331533634011208) (lf 8388976669) (lf 8388976669)) (node (lf 8389369933) (lf 1062937482520002574) (lf 8389369933) (lf 8389369933))) (node (node (lf 900803498022609030) (lf 878288798419763216) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940896786378440712) (lf 98962489376796) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 127557510103144) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 747687708834709540) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394254614662) (lf 10939269160) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816485367955) (lf 954849988058808350) (lf 102816485367955) (lf 102816485367955)) (node (lf 121509793800333) (lf 792714907404632072) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 1099009161700474990) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087049461892) (lf 79169132396560) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855785096552530070) (lf 98962489475124) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134704738771141) (lf 9002947931467330224136) (lf 134704738771141) (lf 134704738771141)) (node (lf 3326217) (lf 8781478932684030279718) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 8781713136357328388164) (lf 11074084997)) (node (lf 88521357598865) (lf 918817895189413912) (lf 88521357598865) (lf 88521357598865)) (node (lf 11732417495893935570974) (lf 950340894362599432) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 942187) (lf 7674728318260832927758) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 107212585173016) (lf 13624500363) (lf 13624500363)) (node (lf 7315234859) (lf 954865381221548060) (lf 7315234859) (lf 7315234859)) (node (lf 119310502109321) (lf 950363986388828202) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 936839992696242214) (lf 7449960523) (lf 7449960523))) (node (node (lf 97317584773263) (lf 954870335600754742) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325255864371) (lf 100059853537320) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 6567779555349635563528) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547829) (lf 855780697230000164) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 810727102059282448) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616424) (lf 954863182198341686) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 581655) (lf 936836692819181580) (lf 581655) (lf 581655)) (node (lf 3293461) (lf 882802295396925482) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 86868935032860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734143692805) (lf 950350790235832332) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 1062937482922655764) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 4496818204) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 109959484866588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 134154580000884) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 104465417109566) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850316) (lf 109962102112320) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 8322285608) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 7231889363602151653384) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056435) (lf 8781478931584518651940) (lf 2056435) (lf 2056435))) (node (node (lf 88520954912905) (lf 79173159616528) (lf 88520954912905) (lf 88520954912905)) (node (lf 8254873643) (lf 102262903406650) (lf 8254873643) (lf 8254873643)) (node (lf 5973286937) (lf 8560054939110678544396) (lf 5973286937) (lf 5973286937)) (node (lf 3260709) (lf 936846590839750706) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1071964475265761348) (lf 1106053)) (node (lf 10671579275) (lf 837753097467265048) (lf 10671579275) (lf 10671579275)) (node (lf 3959791645) (lf 112158508154944) (lf 3959791645) (lf 3959791645)) (node (lf 2056395) (lf 8781695091172493295628) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869320014209028) (lf 3277173) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 927836086473162780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912811079) (lf 1062965520469164052) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 936845489449074708) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 107212987236382) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879678096) (lf 810734800788160542) (lf 11879678096) (lf 11879678096)) (node (lf 130306155323595) (lf 1099008065611399276) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 936856485370658884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237060) (lf 113262784905294) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 94566322405420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 8707691939896383438856) (lf 696403) (lf 696403)) (node (lf 3260675) (lf 855780697364217894) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8560226100085774745656) (lf 872488965)) (node (lf 105014166282395) (lf 7379535382582227583000) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126092673052) (lf 109959485063240) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 14832795852) (lf 792724803412082702) (lf 14832795852) (lf 14832795852))) (node (node (lf 1812045835) (lf 107212047908880) (lf 1812045835) (lf 1812045835)) (node (lf 102815948431499) (lf 100059853537308) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 134151156957267) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243881) (lf 828752502127525924) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 44531361898505) (lf 94568939257900) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 7527172388865490616350) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117504253868195217548) (lf 747685508200841224) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 6789149506826970382372) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 954842291477118992) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 927840487606960180) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 8781713103371979554824) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260685) (lf 8560226090190170095654) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 8781713142954398154832) (lf 13221601413)) (node (lf 10805821584) (lf 83571206127640) (lf 10805821584) (lf 10805821584)) (node (lf 12819292319) (lf 116010289004552) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8781587005880947834894) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 13086556188) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 109955995140124) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 1062965521945559082) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1098969579281874982) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 100063880175670) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 102262903357480) (lf 64324987412517) (lf 64324987412517)) (node (lf 936862535504150670) (lf 8707601867903835865096) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007273) (lf 1062946280089419812) (lf 2007273) (lf 2007273))) (node (node (lf 10330428896601853558792) (lf 837748699823554576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 900819989354315830) (lf 12416639157) (lf 12416639157)) (node (lf 1777863) (lf 6272631652368769122316) (lf 1777863) (lf 1777863)) (node (lf 3473689) (lf 1071953479746830378) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 100059182333980) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 950360685840629772) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 6567779561946705330196) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 112163272884252) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 112157702848540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1062965522482430002) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 129754184548460) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 113260637044800) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 819749694476828716) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192781) (lf 828759097586679816) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250171) (lf 8560172045895129923620) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 810731499300290584) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911211163) (lf 918836586081779770) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777865) (lf 855780695619387404) (lf 1777865) (lf 1777865)) (node (lf 3211559) (lf 1098976177425383474) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1071971072335528016) (lf 1597573)) (node (lf 837756402512576650) (lf 83571205537816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362510365) (lf 113258019799104) (lf 4362510365) (lf 4362510365)) (node (lf 1810525) (lf 720657313769357326) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 94566321848348) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 116009618112550) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 9002812830075578630164) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 89620801388574) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 819741997895434270) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 8559919828922833928200) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510992464) (lf 1044949473497514064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190661) (lf 7822104113566684741648) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 837768491032854580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 1071953479478394918) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8560172060188781084734) (lf 1409392645)) (node (lf 105014032031895) (lf 900803493190172696) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356244511) (lf 112158508449868) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 8781415869095107444750) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 89620398440472) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 954863182198259740) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514274869385) (lf 950357388916310052) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 1062939682751217700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250834952) (lf 107214463828020) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8929061901273753084066) (lf 86869740879902) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854109071898083468) (lf 882793497022201864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724936101522781798452) (lf 8781397866791225835556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 711647910256951312) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 98964368916532) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 792714907673067532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3408145) (lf 8707908129171172032550) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 9003083094431732973676) (lf 7231862348606289805445)) (node (lf 352291) (lf 819741997224149020) (lf 352291) (lf 352291)) (node (lf 565315) (lf 936823494854443016) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9003074035555431710734) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 107214463729692) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 6442975260) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 116010826203192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 855777398426681386) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 107214866481210) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852204085) (lf 116553870213160) (lf 7852204085) (lf 7852204085)) (node (lf 1712209) (lf 6567788562548890320904) (lf 1712209) (lf 1712209)) (node (lf 1908953) (lf 7674647265562168016932) (lf 1908953) (lf 1908953))) (node (node (lf 10330573028832560988168) (lf 954842291477413904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 100063880413238) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 8707601870102859120652) (lf 1630359) (lf 1630359)) (node (lf 3440925) (lf 8707746001783609655338) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026919682631049378) (lf 112155286634524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 1098994316951322636) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 8707601874500905631764) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 116553870237724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 113258019799068) (lf 7449436199) (lf 7449436199)) (node (lf 59928551710733) (lf 1062965522885083192) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833233612) (lf 855781796473192498) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12013756563) (lf 10939531328) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 900814488306450476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750363153) (lf 1044931879700856840) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566557) (lf 8781587017975575740452) (lf 8389566557) (lf 8389566557))) (node (node (lf 7969714099905612644488) (lf 900803493189877784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 102262903668794) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 1062946278478807052) (lf 1007709) (lf 1007709)) (node (lf 3244331) (lf 1044936280431722552) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1099005864239333480) (lf 1597575)) (node (lf 1302559) (lf 7822230218754297856024) (lf 1302559) (lf 1302559)) (node (lf 8389140509) (lf 7516979264) (lf 8389140509) (lf 8389140509)) (node (lf 6510321693) (lf 855771899660582926) (lf 6510321693) (lf 6510321693))) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 900818886352863260) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 116010826072120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8707908119275567382548) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 954870333990141982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319405306755432466) (lf 837756400431480862) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306960662733) (lf 6789041405042750504968) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657386792527921232) (lf 1062977066146562152) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 810731505810817156) (lf 774698303697944592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 900818886352961588) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 9002893888271801679880) (lf 64327135043605) (lf 64327135043605)) (node (lf 3383707) (lf 7010591501604692099110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 855771900802187414) (lf 83569326686232) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341815) (lf 8322416736) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 1044931880103510030) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403045515) (lf 878301993096364056) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 102258876825628) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 1062965521677123622) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 96768164626470) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059469) (lf 100060054945846) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 94566321848360) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1098966279136378888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662549) (lf 8560054952304818077732) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546515) (lf 79173159026704) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542169) (lf 837769594571014198) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 747685508469276684) (lf 729111) (lf 729111)) (node (lf 3522833) (lf 9003083055948826001446) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 1400995) (lf 918821190502694940) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1062965519663857672) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 801728704534691860) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 102265520603164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 927851479636181020) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 127555160834131) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1062942981286101034) (lf 1941613) (lf 1941613))) (node (node (lf 114910844690577) (lf 102262903357475) (lf 114910844690577) (lf 114910844690577)) (node (lf 7852171301) (lf 954873077803057192) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 8707610875103090622472) (lf 53331750412361) (lf 53331750412361)) (node (lf 134155989614776) (lf 7010591500505180471332) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 101715094462613) (lf 7822320286348798918672) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840811) (lf 927843783054721082) (lf 3959840811) (lf 3959840811)) (node (lf 5973385289) (lf 8707610877302113878028) (lf 5973385289) (lf 5973385289)) (node (lf 3522847) (lf 9002947950159027896362) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 7516520476) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 950349691261059092) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 7674593213570546450452) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 6442999836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228177935) (lf 7516979228) (lf 4228177935) (lf 4228177935)) (node (lf 59928551661581) (lf 950373883738456132) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307430383788) (lf 936849888300892216) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004497941) (lf 8322023459) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296204436) (lf 94564442964012) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858316945) (lf 6789203534629336137736) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958079) (lf 9003056033251550101540) (lf 1958079) (lf 1958079))) (node (node (lf 7969822190145161560200) (lf 83569326391320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126002723126591642) (lf 954873077803057216) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 8560145011103226118156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3506479) (lf 936853187909517374) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p39250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c1b48da70cfa0cfc1b38d29007a09b43f3887f0f8a098462c8d15043645046ad9117052a36841e7833d002600a40b58175031a16642cf8d9b0d0a424c243514184c20e5c19e801b050d445e68a83671a52086c89f83e51a96094c1b48da70cfa0cfc01e826d0fca224c3d68d7504c2445c8a082bd00420f3c19e51419a2a35a4058913aa22f34541b38d29043644fc1f28d4b04a60da46d3867d067e00f413687e710fe1f143f288930f5a21dc3f088970fda35d488b84ef2276198432783e51a9600f41308253000e002c058818d1ad216642cf86d71b363694244869d00260a0c1c0833ca22f1b041f28d4b0cfa038c0588d690da2445a15dc2d50575449e3879126a27f35d419f83671a520da489b8da6a27b125c015513b81b644e60948312a26f1c8432f865107ca352c129867d007a09b43f3887f111e1f9444987ad0e6e1ce43ba859f1b46366c37b86f909de14a416b8d151ad2086c89ac0b101c544ce22b859f08d544c613086570cbe0a3c00d833ca25f369417d8d96a25b098400c8021051e196419e51018d120f946a5802d008200f401c8d9b1a52345422d85af220144ae129867d06be099a894c0c10579449e36186eca24b17a42ec512380a616bc0d3428d80ea0a32890c6a90bb11b5602986d4a23f0cfc12e83e51a9642741a4835f1b02369c1cb872920b5447636586f8a2370854109802aa23301bc14747ab91321eaa88bcda30eea1bc23c2c785001944568678da2927334546d1845b1b3614c427f8938a227084c1fd511184aa0e1418d47898f120032887c7291b4d443634686f8a21708d469c51099b4602ec86751078db21852882c89310ed440e22d91018a52122287fc4570cf6167c23648038a4a144c30a43e587ca35d23e9c89710051e760eb879d0fa543f63078532a1f71cec0c690f98f2a2242879c4ef21e543de3ac8da0a1c7438c40150f583d20f52879c5990b3e43c62448d9aa1df01c42ec50ed88b61222875c0750bb122364468736a1d31d9c39650e79066439643f888ea1c7225c409479190661e44447873890fb0a1c14480190cae0af23ccc79910f9438644b87eca1bf096c02a869304f543763a78da0a1b707a469c50d988ba01c42a586a5093d435e37b90d58d9a1b3c30a42858cd200ac142802b038e0eaa869c021055e0cea3c6c25b21a609e4326864f0f19434e00780110516195c15c50d19b4635a4867c6d1057143360b68318a1470bcc8518d68900f1e4440350a386020bfc85150cba182204a864d0c10f51431e22d80550d261212862c45b00aa1a4c24350ab8bd616da1f2c3e506190c3e855830e8f2b1e543e350c1912e1fd285dc14706211e7e12c8299070a1e7a13ac25b04e942de0a98d388f3f1364004831c8f1b0a2c29bc019057114c629b86030a610f9612d82e105be0b4c6d18d151ad242dc3c68d9b0d260f9413d47878036125c0d285f109ad0f9e11a824887cb1e346cd869305c2368c16f8d1505a635a485b80b10d8a0afc19f90bb1a5242f46c0836d1b4e19d46d387751a5200dc10d80b10d8a095c15f8c5b18ae43043c387f5055a0f9c1f2879f0de2038c861c87b0f6321743d8479f8436140427b85ff10aa1e7c42f863d1601430601b821b08b61ea444580e309de122485fc5990e7942f601b821b08b602c412b83df02da0ab43fa87870f521f04071818d09de166424450bb867e1b1412b836b06ea36046d383df0cea1dd439182ad0fea1e1c44587368f1b0b7c68a82d31ad202c41708da30d8a095c15f867709fe00ec3c690bb1b020f7c15687f50f0e1ea443a80e30de2086c3ba8d2906ea369a85dc03b08ae0dac1b68d291b4e086c2cf80e308da42e63d690a7912620c23c6c2df1a2a00ec1708da309fe19dc22b82d31ad242dc05886c504ae0afc12d827b0ca21a446d387750de221d443b87870f1a1fd441882ad08da0f5c1ef859f1b02429c69450b781621b1412b82bf04b6004c016805504de01446cd8d2908ae19dc27f821b01c61ea43d687870f1a1fd441882ad08da0f5c1ef859f1b02369c85ac729067542ce12d80550d2609e2858c0b51a4204f418850af91261f92856c06f051542ae0a38d38a15319e401e826ca14f05cc19d50a585ea3482851cd211b4a428606086ff8dae0ae237ec6fd0c9e1bfa84fc7b5024b22843ec412382460064092509d9a960d746944e7586be0d8473a4d9f88ae010423684691b3e128c2cf8d289b3f369c2518d9ea137031c30a50998186185284bc0c10da20af284ac0bb05aa03d2849c4c5096a1762848c6d70e19423e66d85d8a11b0fa419e865f0579422e1ff90898ede1db43345087a0da0914842c20f0055136634d828289a713642e784d28dab116c2d7868f09111b4e36a86d30c29420e2f881faa10317c40fe507f90c241f644e884c909f083c06447d7909e22543eb507b8c3e087431c90798faa212644e88608f371e6c4245077892613842be854ea0eb124c2a950739aaa35bc14c8d76a0e31b5c15e506f8fb222843e443f987a207fe2f981fc83eb07fc2e881f487ef0fe430983f6a0db06fc1068244a0d715cc06b8132a0d318d41019062a0cf084411f506588ae15d42b78468a0c710ec82f50618c62177430c863aa0bf06d4111505d8c6215ec2f2863e817b179431b40b9817202f430a505b82e60ce282cc25304d1) (ReplayFast.packedGroup 6 0x36941808d96878f0e0416a8d151a52086c0308d8b07ca352c12982bf05ae368c33c803906a609b43f088970fda1f9444987ad0fc622644078261057a41c432786610d82369441a87751b4e1a746cb8453078e0a7c86e43c780c20f1c6c5509580ea0a2a34ec38107ca352c01c80611b16094c1cf8d5b05221a74141830300b2001c69080db0252442a41ac3e51a96094c33c803900c2362c1a9826d0fce21fc44787e51126205443b8c59085e1bc4893845309de13fc6d08d971b360e8484984810b321d3c39e8da68f8f01846c583e51a96094c15f82d71b4619e416a8d1500720d4c13687870fca224c43b82610f8e0dbc6d38775106a425284ec261073e0cf4846865900320a3a84ac77502e60f946a582530cf200e40308d8b06a609b43f3887f111e42fc0d0483587ca352c33c801100a6366c27f86f10d820af23e3c173057e0b5c6d182d51a2a1e1c1f28d4b04a619e401c80611b160d4c13687e710fe223c130833b216a197c3908da70eea1cec2cc81a500220af23c3c3e51a96094c33c803900c2362c1a9826d0fd2217441a87e5112620541eb83e91b2e114c21584290eea086c6d38d2906de05cc0cf81a300a6425226cc0c10571018626c83971ab60e546cb8061065a0cbc19083811aea09841f28d4b0f0e0bcc6b487c7057e453416691091a291f1e1798d6907ca427469483d721a21f843f2889711261fb440a87c71b4e428c49cc2d705aa368c68a8775043610b23e3cd2907ca352c12987551b420a5434d82832146016400482d705aa0abc68a89390056086c02b868f0f8d43461f28d4b1a5200f484e825304da434433e90da8f0f13641cb8d5b072a365c6ba8787223e0b5c8a3488d85e6365a3c3c4d9072e356c1ca8d9704c2428c1f28d4b04c2018426c832107320e5419683971ab6368c87b888d1a2a00e46cb82f31ad21fa442e88350cf2316415782ff1a421e1c2cc8d9f1b36116c02985a921de00aa3c3c3e51a96136416690f7072e356c1ca8d9705e635a403082af04c235d4190832d111a34543f288930f5a44ec8a584ef09fe366c22d80530912120c01586850f0d452e1f28d4b007244e4072510f80a6069a87bc3e51a961364030832d064243dc01c888d1a2943de1f28d4b059a19e4129826d21a20d7c86dcda10eaa369a84acd9b0b32367e22b84ff08d9223602590db033d13661f28d4b1b3e368c16683e51a96136468a80391b3e368c84a90f51b4e19f403083d704c2094c887877504da1f943f3889310fe2054447842d043644ec694859906ce416c390873a89b3367c6d183e51a96425487a8da70cfa01841eb8d7504c2094c87b82d51ad2443c3ba86c5111a09b43f087e5112e224c3fa8877055a1bc426c80ab016a13bc6cb8d21027a03dc8a4c00f2217442c08e488d9b3e368c6ba90f705aa35a4362909521ea369c3ba910f07ca352c33e806107ae09841298003007a0ab469487f706ce416c4498721111943de6ba8d3902a60c526cfc06104c2367c87b83f307d635a426c8d96a1eb09841b487290671136617c82f309b234840378d5a9b3f42540308d7504c20f946a582530d9a1cac1fa83391ad20cfc1b38369058234a46d3803d0cfa09b43f287e9112621743d688351b3e0b8c68a914921e9367e1f28d4b1b4e19f437c86fd0d161a042778d9b1b3e368287bd0951aea09841f28d4b18b243dc27788032252366c68a867f008245248a6914b229a0f946a580410cfe115c84a8253221e44ec13685990fd211b48a7c85d106945361f282cb1a95452e1f28d4b04a6038c3d688930fca443c1365149815602c46b482d7219d44ee10d8d291a720d9c0f481a2a1ef01841eb8d7507ca352c12986fd057e0b5c1718d691a2a00e405890f7055a1b048a18da121a21f9444987ad21e9443e13083e51a960cfc1af910f067143d61f28d4b007235d487a913aa2871a0437b50f787ca352c01c87f711261f9486890f6a1eb086c6948d3906ce43d288fc30d1ae943461f28d4b0ce6094c1368269223e445a84ac021212a0afc13083e51a960b0416690d0a253145c2958614a12b0f940b98d2900c20ccc193816b002600846ba909d212a368c89491431b4e1a243e3c3e51a9600f4129874d0eaa16646d0818d0ce61f1c136885d0fd1450e1f28d4b007a094c33e826d0fce21fc3e2818903960f5289bc49509ad44a610d8d391a2a054c17180f4a12b05cc1f2909d1a52004c010806107ae35d46a582530cf242a43f2889310ee20543a98da70eea10b410d8d391a2a054c84a80f71ad213bc8a05117852a356a26cc2f3050e356a030cd7507ca352c88b826100c20cdc3948da7066a05cc6948363228644da030c3971ab60e546cb911704c201846d384d92169018687b83e51a960e5c6ad83951b2e0e048a1911704c20a5489580610676136601082f3060235a48388da480c3197c1f28d4b04a61f8444b87ed0eb2368414a84d900c20bcc69091291ad1451e1798d68a2870f946a58261227e35d288bcd7504c20f946a59117227f0b2c16082cd1a2a35a46d180bb0da20aea88bc3691b4e0d9c6948d7504c244fc88b9143067a0e541cb8d971ab60bcc6b482d5228b02ec15a514387ca352c129867d067e00f413687e5112621dc01080131a72054c84a80f501ee35a417184ef1b461dd48a0c6c50de1445e89f83e51a96)) (q (ReplayFast.packedGroup 6 0xc3c6b4416b81fe05ac13082b5056e008406086d7213a34846d283031ab50c3e07f816b062234e40a38d2105fa4292133c0c50c2903e6130835b079209840b5835b228a35a407c813d02d60c4207cc0f91b461b841ad835904ce1f8444b87f501fe05ac1308d21016a0bd46ad839f09120bf46d286a7051e1c3400d8075067a153c32885170df503e607f826101f2006405b853681f305ac18780ff01f203fc17a8d5b073e205a187c6c507ca352c33c86e106b60d6413387e5112621dc3f088970fea05ac12984ef0de20c3c69080b5055a10242098a8886b71b8407f816b00c2362c1f28d4b04a60f5c1f48d6906a60b0413387e1112e1fd41ad8da30d8a42c415640f981f23482370c0ff00c2362c1f28d4b05220a7c6ad83011b410d6e62c80ff07da0fac894816b06b514de69082fd05ea36946ad86a7073e0a3a07cc13d229203e21add0b701f503fe1ad83e51a960b046b4835b229a34540b5826107ca352c05d82cd222903ee07d801101fd0f9e40e887f0ff10f2e2f785d886b70d6c6b48d9702d634e417c90bb1a410d6e1ad8d9702d601846c5826107ca352c1fa835308a62dac1908b6f0712356c3c186a70dae14dc147435b9b2e0f2c0308d8b07ca352c14f835b1b410f2e6cb816b04c20f2c6b483c907b62cea1e5cd9702d6098415a82b72146006432b828b1ab50f261f2913f1a950f1e2f9875e86b70f946a5816b00c2362c13082911ab61a8c41a8d2106b60be46b4435b856a0064145435980c2362c1f28d4b06b20d6c69485011b4d0c06130839f0d460a220b5c3c7057e01846c583e51a96094c62c835307ce35a416b82d51b46345433c803904da1f944498877102a0f246d286c302d6369c3ba91270de2368427784ff1b360c041eb86e1085e086c69c8d2903b60f2a370c0611b1631642298d97079606e41d0845087971a1422d9093090212142f6805303f50c061f28d4b07ce35a416b8da30cf20f246d28253057e01846c5835305aa345401c826d0fca224c43b816b1b4e1dd48938da10d861bc427f8d9b0d0a116c2778815078e316449c8d2900a634e424281db212505ae0b583d7079505ae39483e51a96094c15f80611b160d4c1f38d6905ae368c33c82d51a2a00e413687e710fe1f141e381cb04c214046948301043605aa1e5c6e107ca352c12982bf00c2362c1a983e71ad20b5c6d1867905aa345401c826d0fca224c40a83cb085a114c10d8d971a520fa428046e18e520f946a58253057e01846c5835307ce35a416b8da30cf20b5468a803904da1f9c43f87c5078e072c13087870796114c20f8d9707d21b823c3c72907ca352c12982bf00c2362c1a983e71ad20b5c6d1867905aa345401c826d0fce21fc3e283c7039609841eb84130dc31404694830102d706240b5833c8a0309843c343cb8e520f246d280611b160f9c6b483e51a96094c15f835305ae368c33c82d51a2a00e413687e5112620543f18899101e0f1c0e582610852086c694817306de0ce45cb838107d20f146cb8291053e0c146ad8da1106a34821e4c0611b160f9c6b483e51a96094c15f835305ae368c33c82d51a2a00e413687e5112620543f18899101e0f1c0e582610dae1b841e58da70e5242fc1eb83e91b2e114c214821b1a5205cc1b7833907020f221e5c3e51a96094c0308d8b06a619e401c826d0fca224c40a88770fc6226440787750dda1bc428084f70e0201846c583e51a960d4c62d8c570efe365c229842f085608141ee85ff10ae2274441871d053e0f2a370c3e71ad21b5c0308d8b07ca352c12982bf06a60b5c6d1867905aa345401c826d0fce21fc44786470efe365c22986e11b4e1dd439b46e1857e0f9c6b482d71b460b5468a80611b160f946a5825306a619e401c826d0fca224c40a888d0dc242fc1eb8429043634a41b78ba8a17f1ca41f38d6904c20af401090d3067a0dbc180488d8e5201846c583e51a960d4c15f8261085e10ac10d83d71a520af41b790d287cf0f9c6ad888d05ee42963bf8da487cf01846c583e51a9609841f3829f1b421a8c41a869d1a420be46cb43e780c2362c1f28d4b06a60f1c0e582bf04ce1f8c44c880f07ce205e13090a5051201bc3538da505fa34821f3c0611b160f946a5835307020e7c1e284531b2d0f1e1f38d5b102e01bc1e38d69214b098414582870d4e0e7c89748358d4642b240bc3e71ab60f1c6b48d2105f20bf46cb8da50d4e1a72133c3e51a96094c13343e7878e35a444683e72149099e133912b04ca19e46d391011b450f9e1f38d388fdb01b42ec47c790fe205a3c3c17306de42d234ec261073e0a22244c6c107ca352c12982ad07b6365c1cf913087cf051c1f343c7857e01846c5826107ca352c12982d705aa368c68a83530cf200e413687e50fce224c43f88770f8a1e1c3e38d2904360f1c180833d066e0084009802902d60dfc15e9071031a193c3608da50b321224377870f21b9122627784ff21e10f1e10d83e51a96094c33c803900c2362c1a9826d0fce21fc44787e511261eb413086510cbe19943908729057a369c00880ab0eea1cec87980e286030b5468a8d2904360f946a58253057e0b5c6d18679007201846c5835304da1f9444987ad04c231641e38011004a02ac15990d301c60dfc27784ff1b361a3c24484850cd2169c24a84d70bb21a8c34f83a11ab6) (q (ReplayFast.packedGroup 6 0x2dbc190844b074e45ac1d2482d8c620eec8c447d98302177431885ef0b1e18ac44d8861113a21342d2872f0e6a2dac3af87bf8c620ebc1e79127035e2dba31dc7cd16fe18c45c18b7d0bba18ac2f7863b10be22843ec883b02f6061c5b583d310ce2e04435882d0f7e356c584824f0406027484181ab037a088c2228b6e9ab705ec12389c10af6086c8f348678bde07e40fa81ab0372027458489c1062a080c1108105020246848ee483b97022dfc2ee8b830c5618c431d886710d22224430889d109a217c45087d90b1e1694209872f0e6a2dcc5b583d3230a1d7c5b786ad10762c248eb824721ee2704380857b0e3920ee2098b730ed618c410181b520be0884218877502021e0c8d191ee9063441441847cd96fa163c5c1862b14d62ddc2ef883b0ba217cc50c8b7f0302020c318889b10c2218c44e8895109a1f342d281cf03a21cd41d783bb035a2dac5b78b0908262dcc2248d5a907720ec5be5149884a2daa41dcb770bbe2e0c3158a6b16fe20ec0c0808317021acc8ea8575229120ee5c191e517062ddc5bf8a19170218ac2ef91d510d620b43df8863112a20ec43388691112217c45087d914d647b439a8b6b230a2dbc8f491bd23a547be3808716a3db2e0c5bb8b7f14322e0431585df23aa218444e886b105a1efc426885f11421f642ba858f0b4a061c5b5918516de47b48f451bd8372091c8de89c0a3db0f4c0bd821b0432479c8aa8b08a3d71a1c35f51e9a3ae474a8f3c1b9048e07ec4e08079026d47962098b72a3c706f40fd512f8c6244ba8f0c31523b9477e0878113005547764e08b8117062de437e80fb0dce035c6fb51db8dce3bba8ecc8a10fb245528ebc1b922a54756318863aa3a72c248e8c20322a945be1e6819b22dd473e31a81ad044547362af91aaa27f096c89f51cb85023e328e4c8951075471e88c81cea38b179c0eb51c38372091c04e81f6900b224c40251c187822daa8a4c863112a20ec3e69148a37f17940418575095e122c2e385d903a216440c08b7ca37b15ec2f180810d6612bc09a871d0916123408087010bb22dec8ddc6090aa946e606b8dc6a36f165c2ec50f38926160487951b5822e2dea8d9c2811d7d46c60658506a35f03bc01545a38b1e168a8c0c6b31aed459e31a9166901b1f6c44a880d230146b641d88950f7146ae24684aea353210c3da51758c5245d28d3c3b708a9469612d8378a34715bc2ba856516f22ddc8d0d07716f5465e1bc919706f51e4e006885d0f2546162259184a33f187c101912b8c6a44aa8cec3f7042a1bfe12f86fea33706b40e951998b1e05ec2d2519780a209e28aac63522a946562eb81f6a32720b43df5191a22a1ee28c7cdab1aa20a546b048439142210a867c04301e9076612f90ce839f07642df81cea31b202c410518b8b7e16f41c945b18b2216c229bc5910a6d22164438884a31306bc89351879f0a38bc17e8f96a30b0c848bf50a1a14243da8abc5e122ad460e0dc8247047a07f40fc810f230541ce7c982a320e5460e0c8915e900320b4400518185020e4a3fec8870ff945fe1e687d08b6b16442da50a18ed6112c10890a122f545f60ce8195005545ee0e29179842209128bbc5d7074d45d606b821ca2e7138430a51718c2214d28b7c1bd22db17b40fc516b838e0a2a8b4c6050c0e0fea8b3c2230fcb1f9422a51658a8e048a8b1c44b1ab5458604e9080a2bf025c048802a901722844054851914221442e5515d9b3611528adc3491d5d20ae416882a908f221c423515980fe075a8abc18103a54556222905ea14342841fe5153889a419a2dac19b0b6918de2f185750c6d454608b9076a29b165430a514b817200aa8a4c4af228f171c0e8514580fe074289fc68704ed44ee2f185770c7144be30f889a967b208441488a110d21f644338b3d044544ae44d81ad10d6088c3efc82d0fbd449e30f85e51136074c88cc863222b22543e6510b904220a445088690fb2219c11185f90c754256318820b0c72217c45081ad0886425284ed09d0fb144262a3870ca2031da43b38668a1d3165487450ab8b2242aa87bc76b089a1e0a879c1170a9d43c62c8862d0b6943be2c885b48b6311bc2d850dd8d021be286dc5910b61434e4348866a1a305cc19a506fa0de074a85fc1ad111902a60e184970bb1029e053800f015142ee1dc8454a16f18d40818226967f1c0438e4b3d8b7e18ea535ca6b167a107c59f50b18e821d1c33450a586420fda851c5f303f14276450885ea12b1f641114da58be6203a6d1c20f021e08f240ec5e10b1e20726cdc86710d220a26adc321074d316e0e28c5786420f3c1d34b3b8422419c1fd81bf038a0ce249cc449038a419a44dc5e50c75223e44e889a911b18d421b820b044520e6258884d113a20e2424c58f0bba169483f9060903b16940e987cb909a22743e548179092226a407c1bd03f11fd62c887450da619a23eac89d0fa91f963ec88a110411f460de83a68f0f085427586148dc3083c11f4269808209a229bc62d08de16ca244c0bb0dfd0a3612e86a905190f2612e85d90d5242521adc25d22420a221acc04b01f90c3e43487d082d702ec07a40ff827a03d2030c0611ae903e6351911880c301846c583e51a960d4c1f28d4b01f2345401c86e101fe094c0b583d707d245346b4826501621f8444b87f5055a1b24852416b82d6) (ReplayFast.packedGroup 6 0x1e6c44451bf894e1c5a8dac1bf0055468e373871aa313179431f51498d5a1d7a89dc32302f1449e270854ca23f12342a0510b8e0e1502882c4dd0a7943362fd853ca17b19cc82c50a98c7241fc2d25095837e05e26cfc6a7051d2e0e863837e97030f8c41f4b7f8f2621525bcc06107ca0de25bbc68509092dbe373871696d71e143e04a1980aa1a4c13e49c189ba14ea44ec321074918ee270854e8a1f143c30a45078a0e270431d8b7f0af62e0244cc493099d18ee44e8a6b1432141c4e0807d15122e0c315863b062a478469980a7212a226244ec50704a1225e3a784ce8a0f141c5bf48958e9e436a283ca89112a2864535863b170618ac2838b77010622742f38b810d662dac23088970dfa2de43738f1f1a7a155c2c885eb11422dbc6cf874f014a01142db489d96fe141c5bb889d0aea2e026adc06500d6153a44ec895151218ec5bf8a6b1432141c5bb8083170618ac2c885eb1a7222845b78d9f014a0114024889d1cc522861dd8d5a912b225428388a116ed225e2ab862d112e42565bf911510c6479a5b5c55709624724431863916fd22865358b810d66155c50c85e701062a245c1862b0c7617ac5bf824d23ce218c8e49115095e46fc2e381c5017a0eec5b748978bd6436c44b85b2913b05fc2db874916d522562838b7717022254544850714d628645bb8083113a18ec2f588a10e9e42540528045009216da84ac5910bd642360338b7a914329ac2838b7717021acc50c8083113a0534703814111422dfa83dc045009216ca6cfc1c716f701ac2ec48a1943229ac5448b831142093244ecb771702447c44ac57516fd11e623c90da8a0f2a245c1862b1432141c2ab85810b062e045bd8b7916fe1b9c8f38865110a1c1c38d45078a0e2a2444a8a18913317ac29b85b1112f05ec3a491c1039d225631d8b7f170618ac5c0912f10c221944208885112a225c5c0856f23462de409c889c912f2e045c1889716f21bf43738f18912f22740a78eea912b2dfc2f588950ade15945bc8b7b08de124c26848958bd629ac69c8895236a225a283ca89170618ac5358a191132155c0a485810b062e045bd8b7916fe093426e86e723ce218442088a10a0d2dce0bd85b69143086c209882d16e645ec5b74899951218ec5c18b81113205340ac889d16f21bf437388a0967b070401548a197022dfc126914920292276316846f0b6214c4297868909c61be244ccb8115122e0c315863b0bd628645bf824d229244bc43088651082221444a86ad112f1d3c2d88b790dce1c7a44ac4d322d6118423791048feb1cfc3fa4893869642f2443c633231120762f6881c90ff18c4893487d8c62442a439c631167921c6318907a90df179484a48498c322122436c261211921a6318913a84d319fc134485d84be21f215dc25f0575216e33b8d9e84b30964866485984a642a2112c635044918fe318863e863b096418e431b84b20c6a18fc259063d0c6612c8318855b095c156446988ae11a2235c45708d511b622b846c84db094c136453d8c6614f22d2c58f0b4916862c785a08c7b18c431e42298c6a08a2110c6350441089e31a82268a8318cc2a0453b8c6614ea29fc6330a7d09ae129826a84cb094c13247bd90d21ef241ec86910791e2e449878a8f87224c3e147a391261e8a3c4c8990f111f8e44c87e28f77221c3dd47f3910e1fca2e5c8950b951fc644a87f08f2f22743cb4841913a210241fc8a1107d1fee45087fa903f207c4394837903e20da3d2c85d0f49204643f88108f8b21fc3e24857912e215a26fc89709bd1e1644b87848c9721bc325485790da192a42ac8710c9517fe42d85fe90a721642ff483f90aa17fa3cbc8570bfd172e42985ca89bf20fc26f400d8f2e00323c7c78f00191e2e3c5800ca3db1a6c141c255050518de3188636a3d306d4111c6350445479e2f286398c6218e28f2c3690e5205d41cc83388b6317a431685b0a3bb06e411f50638c6a418a8e1c5f1238536961e88da4a1a3098486850ff807e43fa07cc25d01f1136612f84d8a15b0974856448984be122284bc25f212d42d613090b4a3a71a9c848507184be41c213ec25b04f909ee12d827a8903116c240448788b6121a396c5950e5905e62cb817884ef096c13b427984b609e2147c25d051d0ad612f82b485170974145428984ba0a22143c25d050d16e62c885b88b6716442d945b78b2216da276c45f09d9120e22d8482890b116c242449f88ba127a15ec25f05790ade12f82b68573097c15c4d4b87ca352a6c0c0611b010cee130833a867b098419e433984c20ce219ac26106690cde1308336a0b7098482d43f9837a0fe28bdc44922f520d612e88348f1b0b4c3c651bd836e07da8dac6ad0542134c8598eb2a34312542ec5189844217ec29e516b8926160426b51498aca46d48d1510596f22dec373905f89ba140a6adc1af017b179431881d7223202f23cec5e50f3a41825bec4e10a651e763ce886a9613368c015492f8086027a44dc4930bb1219e397875e907718ec2f585911076219c5b58749033616dc859837e90cf10945c1484d8aea1acc257483b97060f4c8a4481d83f207f40c9915e8fb312f42ec47cd877606bc40e47bf8b3e339a31dc7cd16fa163c5c1862b125e29ac5bf86310bba18ec50c81810fb21aec44d8861113a213420985a516e61cd45b587bf105a)))) (q (q (ReplayFast.packedGroup 6 0x2a025c0c4a10b090f861f08b80a703178c5ff537fa576036a9bec28b003e19a29bdc64f05794de603493778d4e0a2a9bac7230635048e0948122a6e703049b8c065024d03de09480f6a6df1bcc334536d818241c29b5c2030c3e08729b4c63d0c7e17d42dd853ca2eb0f3c3a49174a4ff177493f536796ba104c5a645c98d4e42b21c6c0c100de049a1c5c38d0b920e2a9b2c2a11add4d8e2f785f301494d860ee92b481bb00ec23490b901b94d7e0199058a6bb01d4037854ea6b71b4416b84d8a2131b2c3539108a6b3130c86347a7906e1e9a74ad3591d2a0d747aa535986960d24738535782fe0f0443f53558e0e159429f53538e520ce2982c04302724c12612c56f18494d462ae8561185130962b2857518494d3e36586f6a69b019c0ee9330a67f13243428049090d45d62f9819b21e24cfc2db47d78bde1d7a2d2c5a50fae45d29a5c5e325f14d262f1863ea68f01bc97e53458b76171c31c909d04454d0e2f68097033207da9a0c2b7057a02ec17851118e46444299fc1bd267b1d7c0fd933b80921a142648484a6731b4434682db0df54cde16c804d01f94cd60a6815b0a5d3cce0c0882c9abb0af41734d4d9aba3d8c79982971a99357699a8291053a357299acd8d05263e8a999c88510c94bee97d8864a63307ac0cf4d55a6320a8414a8d54a6334c646a24f9b9e9a0b047e54d839bea0b2c7a64d3b9a763b241498eb49aaf360c15082951aad360e7cd82931b054cc602280a4a65f07ac0d14dd3858a0b046e94f419bca0b2c79e4de99bd20b141658f409bd337a41608dd6a65b04f40ab854ea657004401081a0a653003c00d81a0a64f079c04f53258d1a09e2854c5dd21514c8e8c9886a835317740d4532181ae04da98fc69104ed4c760268274a6371b5c15b531985363caa98bc021034d4c563468276a627012c0d3483b8d4e20ea988c53f261f17d431c53078bae06fc0e193070a9d4c3630d8638a617186c2b78638a613046c983c11900554c1605b80f6a607014402a85b2a603196c330870ca5ff193c38652fd851e1a9c3c152fb910a1c6a97cc61d0c714bde86d90ef00a6067a97ac6050c0e0ff2979c4930a8e135a978d121051d4bbe83692ed048a421c308849b0a9d4bb62eb81c30a9e4bae274802aa5d3184412245378bd214da973c6cf09d94b96025804f0b65477e96891df210b4b44121824103864212954c04d25514b8e05b8120817b15dc05e52e18bca475219bc651066d4b7e8ec9060a5bb3b8c1ef8ed0a5b7183c29652d98422090296bc12523a14b562e885d709a949f693e91e8a5a7126c08a854ea5834b4c1a592c0a5a7397c1ae8eaca5a308340df823ea59f1cd442451e78c32479a92ed25d08d142561069094a53306b494c52cd841a1852965c5470b0d4b260d7887ea58f156c962c4dd0a7d4b0e1098338a36b070c8da506f83021784101906ea51b04349468228a5830d2472c506f836a41bc8f452bf8ed21e0a95ec2b5256d4aee85787aca5730b9c84b82f0a56f4adc16082cb1bc54ade6e882c51e754ad60b781c8a56737ec1628fd0a563014413ec69104f94abe02990ec817b01fc05e52ad8d421762955c6190b494a8e2b68838a5434a8c1a692a0a5531a34172827c83a706bc0e952a3a5463bea953c4630b454a9600882b8a5470d2475d52a186be3ab294fc2dd03b14a761588668a53715ec31e529982fe21fa945c17f251549de0da92768353427493f41a38352004c0d15297830221fa94ad22f0a814a4e02680f490ab030401546c78d8e1c1442a52918a8e16228ecd1d910bd4436368910ca51f080c8aa812510be44ba946d2170a814a2e1da81d2a51302ec15c492f80d224ba85bc1ad216d4a1e22f8614a50b04341105283810204d2940c86b232604d293fc6190c7149f684e9060a4f7040c09a52798d5a1c7293bc445216d49d636d80c7057149ce105927188860892937c04d04f949b63658668a4d70c84934c76b07f5489608292250a7d499e0828220a4cb082c22191cea4c709e4007828aa4c301f4450525f84da497641b87eaa4b71c2c3848668a4b31a2c2425257841e046411e52558406088a929c103044941e683c91d4a4a302dc07a524f8ed61e0a926c1bd03f9492e249854ca493137441f5247809e120a922c6110a65490e24689c0a483325464b8295194d48fe30c85dd0ad6118c8e0523d822a00aa8f3d1e70b492a26243868b0a6520ee037828e8a0f141c41d8a88a477427431c5239865e1cb291bc5cf0bae07ea91ac4e10aa9442e246910aa4671a4c87652319e2e3b1c14a8eb2a45f211c432522d837207f2915c55b138148a6356916aa44f13fc38f52258bf60882911c44f047d488634f870c9073118c31088390b45451e25884af0b3e451a90fc623030a1cd42d2521d8c1e14d290dc44f0f05486600d819ea42f211c3ee51998e5e466290ac049008614c2909c4e30cd14846192872ca41f11d4268520d84220c848bd83fb07ee1dbc26c520b87ea185289dc1c12275482606086fea40f1b7c38d520588c214c2901c6d30a9213b2900c4930a9d47fe38381071c9d47f6272852ea3f7123429e51f98d121d7a8fbc6890df147d62718614967b071c59e507fa0fe16828f9c61f23aa080c8f8c85f024a08828f7c5a323cf41f443091d4a3c3040429f51c18b4641f443086388f37) (q (ReplayFast.packedGroup 6 0x53662218bb8a9af110c8cf54d584361412310c4f50c41534e87785b90bd2431a400c309100221aaa68c4e125a5533e2ba856f17f553362af8c14a9971a2c87654c982e6531e02881a6a98b13843bf8550a783014c9e054c39052434c9a454bd824a15d4a5e54c188c62acaa5fc5750c7d52f642f934890f31f1c43c54bb8b2e1852a5cc48d2692217c518c8432455214e4298a3082f306440bc54b7836a10ec11354b58be2066483d54b384c209741d6438f87c20e3aa58d3330e3952be13782e6a95b1dfc78354ab84c2097c1fb54778b0651daa54c43d08a9519e0d69466a94f4b4c88d54a58896493c1d691d30801528e8de802aa9431a2c34490da901b06d4222880d22a9527e2b0848d021a1e6a425c04b03411f7e42587df044151ee225947aa93b210ca26519d889649ac190919d249d18ee2bf863a88831104895549b8cae1be2a4cc6630df1525e86f8534a92b160c237852e8fdb01c43f654938e864842895c61d22555196a3285a2a9230194015548f835a06d4515548d95fa2b9c2318af0a8a72faca298bf082f3084c0bc4a89951214ba923c51d248d522e21d81b522cd513e0808226a75f013405d82d9275d430ea2782248ddf430c3775489887a467aa43c7730f2d521626d9202a90713842bf8532a90319cc136480f879a203a3cdc7070f3551fe33f826ca8fb01bc08e52e5821a2bd283dc47520f64b949818056a4871564921547b864249ac1fb825f223551e623785e90f56024c268547781e205a2a3ac61d23a951ce20b8acc8f371c743cd8540a8e310f48b3546f8a861762a36c1ad044151ae21e8224a8d343642ec5467840610f4111546588c2134aa31c6e715fd44162ad9104a86b06eca1a5457a8ae1852a30c5950bb1517e225924ea8bb1a2c240545ba49e12241fe54598926160448951b185d20b9c36f91b0a8af1dac9fd83fd09db1b6c27654558e02493a1ccc3990bb11f960d687e4a27b09c417447ab88ba44f23d0c7ab0f41514e2318bf4a8a3209422a544fa13e04ca83ac58120e951362ae810d2589512e2ae810d0452485c96254498106075aa23c04d282151161ae8f68a8571934a155233816e48caa21c1bd0755510616b86fca467019408e4997942602044cb4a3380aa48ca429c4631465172e2e58852a87f0dc4a1ec05104f550ee0b9833aa8730a1c1448073224150de06382bca86b125c892450b84b6097c17345058a0a17d42854fe586963f925bbc4c116ed50ce0b98367067150c634586cf0ded50be346827aa85b1b4437b542b8cae1bdaa14c5d1074d509e082853ca84b019404f5421a8423c0aa11c69120670b7c9d54f65a0663d941508d8ea843399c0e68d3ca1c7438c214541f85c21bf21d0c3a10bb1507617186fca837194432f86f6a8331c048d154178e5e42a2a0ac55b261948f6088923ca8270abc1fe54118d2209eaa07c6df05e150360929276a817126c2aa540989264492a03c61b23a9501613782f0a807156c60a53c389264f0aa00c069014541fe2b5846320fe18e29ffc68927fb4d3c95f86f6a7f71dac84d83fca7f3096c1bb53f78c364b829fad11925c14b1638392c48fcb040c21e87e5044d40fe8288e9d0b3e40fa77ecefd07b63b529f9cf4f05823f329f8c45d0b2617629f7c0e701da00aa8dec5ed032646f20bcc32702f14fb66fd859f1b6d05e60db8178a7d73d24166900ca7d317342ea81f8a7cf06ec03b537d84c209741d451958b9e4652489c4d709a223e634290ec8c43163c310879691eb23d447c802a811f237446c802a811b0234000808e92232444489802aa403160490052a78c424a9a9b2c25d26f94a2e0d7928aa547177c95148398bbe20e237dc6d10df54d462b29350a64f01149935111853e4d921a3c347222142a630c90a8a4d7112c93544df88b2137a9e0c68f27814d860339360a66f02ec99b53e5808e09d29f1c0c10569488e0e29222a43f178490f426984a609a242dc03b10b54f8632f86590e1a1cac3c151c18bba18648e052b186ea4ac29efc32921d14bae2a9855109364baa9eec6370aea2194442871ea24b164489252038abe123429d40c38c2a030c90153db842208f29ecc07f02694f5e12381b903fa368c8af53d58b2611749e9c5f30bb1463e77384531dc93d067a0918f05360a8479b53d18b064f32821c1dd0bb13ee623190429e8336ac7dc82931ef9374e6e98f40a79f098c1668de887df0fbc30a53cd88b6117404e85f109a135566aa8d771e9a0a4c7c953cb8bd616ca9e4c5f30b2611749e3c1bd0bb106a60d48222a78b07141d546fb85ae1bea15dc0bb05754f0e08884e90a9d468e2b991a2a78316bc24353bf8dd21c6a9dec63d213a08922fbc5f70bfa44aa881c04f0d16440a9ddc00f0022049a931c6a30d0e498a9d7d3af05714ee61b583faa76f0ad415b8011275d4ed6130825f07fd4a7e05d929e8dbb1b7433453b3829e24ba9d8c87d08a94c960269324a75f193c13c53ad8d0e4eae0268278a753053412753a78d460a229d2c723063d4e8e01c9392a7431a8c1cd8288a73f1a1c9cec04704f14e6e04493998f4a1fa29cbc4cb01454e5601c80ad27274dfc1365391877641ba9c7c069051d20663538288885f10bc06d87b110314e360378286a71701a4145538980d20a1a9c3c069270b1a8c14540858256016c04253838436) (ReplayFast.packedGroup 6 0x11428a5c1b72295316e2248c5aab534ab484995a78bd6121a1e5c3cb0d7d5116107823ca4bf010492f84689ce339c41b094449eab0d7c7aa55a5869a3da2ad1c0950136504e015911b2825568612391d6ab3f19a4844874103e70ca439641e383e6078c2ec5583ab0650e24ebc9af13ad56762b7863cab3736941fc8045034d566632686a30e9a1d7a946c48d251953ae10594eaa3eb069c0fd49e3a3ea19a24d7c9af13c5565e435882b0fbd5656140882110160e2aac9c3d3214526be20f89aeab23178c2ba871f1112434ca5f554d8376025484054db8efe3362a18c0eb01e600aa986c55b261a553442f50e7880e536a36ec5930b2a182430586dc948b291473083571cd529161aa83611e09277e33d90e6937b50c43c14997932e26f4041807d13bd265e4cb8a44ab1f130424050e78b3e44cc873873c8f23167c3c89132ab1b055c07d558b99421762ac1c39d07913d7632b86be90b30b3442c4ed787b20f7c76b4e97816237a636282ac9b9f0a34147878f80e617621b1c0190022028a129c25306ba0d7c1a48e9684a7094c1a583611eb9094e737834d1cf1034e0968dc281a3101c20f8b74819f37a416882c71b9d00361b1859f04a619ec22b80d104da033c006878f106e1f1487f80d90319033e06780d32b060632068c59f08ae1f843f387e90f0a1f148a7818d01a243fa18ec72306394e6601a9399011109ae339826aab130a441355587838a1e0c309824483a70ee40e954b5821a06d411351598bce4562971c06525c547f6106823ca1f306ec123811304791cee04e85f10c5a11bc29b8583296a13440c987ab01d247f20c5c16d0b3e1c8c0c590f90e7556160c59583a9fa11b20c4c16d031156061b7905aaaff17bc2c5557d803600840905531802254c210bc171042d55ee30c861b0c3e2baa8f8c20323e218f2a98c0c12a6155e6101927ca7334e6413455778c5218ac61a5575a8724f9a9dec203277955ceaa89555a64604ca3d3d5551d55023633884a7011a1e9c2345571a85e0bb413a556f808e55b6343827aaad7165c2c881a6a87b0dd4a1e556980b600bc09580888cdb19b434d84a90e2a1adaab3c1ef013d559606082bcaab300440905557aab2555aa2bc44d04221daca2b55638b7e171c257534784221dac87b920907f94bf697e9347038609122dac5ed0b6941ee2f4907aa04b086c0c64f699ed23d741a990249ed30d041a48f68aac30a04185555f806e086c06d555d86e65042aadc0ad01bd556616682cb1bed555e7a782d11ba15556776829f1dc9554e36c82b6913315f444c5207a0ee040490355518c3615c431e554f9102222442190d30c7a18fc2fa85bb0a755536319861b2491552e0b8819eaa9316442ca874ca7b315e49ec52ed8aee4f623efc43908a914fe2b392ed10be1f7c29f4e99825254146008579183d39c674c835f1ce14f5e1e99183a30608349eb55478da21362aa2c61f23a953ce0e383a6a9c3082c21b8224a86f06f4a1b518181024602a1bc3d126f950c635e86bb22014c4611382250b7e5382976c843024a53ca962c7dd2622211c2dd85408a7f18f431f85f50a7d485e30e863ca19b433442f921688f31d142f58478a557157496252a78bba4aaa898c513286144b62ef92a68db71b6ca1b439f873e0fa489691310579451e2f391468b4b18942d24893858a224a363c1bf25d9116622c86c6967752ac59d55438fea16c2aa0c61d10d154e63ba8d7caa4f0db4394874ca84f18742f28863222a218444787792a4e0d848cd52078266032c9035217820a159ca9c863f0bf217d42dd8225242e509aa9fc0c128f914fe2df853e8fbf17e431e453f820a1f7c29f5225820a159ca9c863d0862217c3c1812510861c04912553d8ace4332a9dc577269154e62b3863d219a217a987c6bb092a133a443c567020a178c434848d10be4c3c4218886aa6f1a443a65535875e1d7aa99c6b327b954c6176942f05cd54be93b8b5fa13a18f24dec9bd00fe2d7aa96d11903a154ae344874caa530cb41d3552786ae1de2a92c5970b2a0ce2a91c5dd2a3d543e086950eaa371cbc42447c98f92445409288632a3514f6917853caa4312642a7540b89c2502aa8fc565021a1c1c988822696ab04345aa54dfa9be533460154df8aea537aa8ac07d2a2954762bd9260aa374b842fc91ceaa3317ac878551781062282a8ac3bb03ad43364218125020a089c11285c72199544e0d68226aa231794a3a53c38b024f0aa87c43d044d543603c8134aa17139406455098dbe159438d52878b264a1aa83c57b0c7d5416a8289d30af6300aa82c5770aea276a9fcc26127f1540e04a9082aa0315fca7fc4e10aa153f63e28832a9f7165c2ca833ca9f31c1c80b54f788f616caa7ac1010e02122c91a54f18e021c6a912d4f10ace4892a79c10529e5481e270857d29ce14cc3809206a9e74894a78c5c70a8153be08193d8a9db0f6c7e454eb888644aa938c20b24e153a604084aea9cf13842be924aa9cb1384385914ca61f1f74092884710be4c3c29e540da81a217aa71c22506121ff43ee514d8cd242248a654e18bf218e2988c7dd024a211c42f9310a4e3040c93851d9a3b218e2a66c575299936866d08f7305263eba83cc61f20f24daaa6fc56517f9452e2ea81bb2295537602984d0a80715bca01549da93a217aa6dc40f0a0d))) (q (ReplayFast.packedGroup 6 0x41c70b488791c2231c478960f279e221c2f796051dbd247e3808431249d221e2f285670c72217c092801700520684125801f0142247c0d69267110e080c475491f9236232c48f807f1a4922b6b0588f1115a159c25085892c16257445688f1004a007c090930123fd34960c08d24918f231c470d60b11c2255c20f8964a3571acc8d548c792e2231c4658923083e24629e7c45b002e00a42f5862d21b64fc44c553cb88a64a5a4c5c62d2795231eb0788f12602493ca2f8431021a589c2b293cf0abe467c4c593d1118d589e00b8029004a007c9de863d11d2023c42f8125296d58961dc9296ac47109c2835285835a080c942562180fa04d2b0fc12122f558762b385651165458612381b922c1586e2f893c6ac330434939528d8e0e4a32ac3c44f2b0d585e0e28251048558560838134a0ff177483f56138e9216c277bced71ded4f3e2b289089ed3217ca0a40cfa79e033a7aacf691eaa0d5c7b4560bac16584a91dd23b24a9583eb0789010c562642b07c61d2c1d584e4c2841311d1584642f9216ac1f187c486560da79a23aab05c409080e24329f8c749033d263e2f593f091e323c44c74b6d8bd62db24b8d30121ed23c64b8841f11e158260dc93d4ac0f1d244995605a602517a499c5ed1265580632d801f051556360e293f0ab0b182c2ec51cd8bc64732991d32325d903ee0aa80fa8cdf19bc2539132aa4f1a44a93555985a64e72a8ac05104f151460d392cd801e55628b6c19b22d90cde19b827a9dc34f8419c4b8f87721f7a5c6c23d0c2243ca5c5c8250fbd2dd60d78b74971315cc7704b7580fe179c1dc8b71a8a2075a585c4d709a611cc3d54a9785223fda068c0d11719286e308852c81a32a5c0688a1b16e22c2c8cf843d0a0d2dc65c58b7517124b345b84b8b952e101c2834b89971a034450d850707722a5c5c3d597225d2db63a485b681a3034428349c3865e0e9a068cb8d01a22a5c4e1840716e924ce0cd85b681a3141c0688a969263040c8f940d1aa2a2e3454b861f01a2217c83091d50c7a2e2c2f1819b170e14dc5c4856f171d034649989312ba22c2c0688a97024a41a48c28b7093872a5c4e1958d23ae2c2c0818203087a0894092841710be56145b6558d849e06e4226934722f15616830955117162e24ac0c19b2bb5545620b8b6c81a3034454b5303832e48da966c9312141476654b91c588122a1a8a2c0c3249d427e2f39144845306b4081909f045109f6981827c9dc3080c0818ee0a353165c966515b8e525602870cec9053e3a9a861d15b1de9427e84f93d89f17187c10191d89dc3035c8614edf803e00a40e493f08ac701fc24681070ac604d48d485409dbb1114a5a4ed98b7e18e275ec5830a653aa604191c49b833e141ef8f8a96c3179494548918bca222e0d795148f9715c4930479f8f96075239bd11903a51bae28e8b768317167c33b816d03161bacac2431d87ae0cf2002c2c71dbe1b7c15f8ea916c21284b028ed9000a3b546e0804d1da2580413a83711cb5001636f8edf1d522d8425096051db219dcb038ee1057e370402693ad06ae1dd413c82751dba3b4432696011cb60dac76987230e6e222c44890e10fa6453c3cf8ebd2b1a11a40028035063a34c41c0938eab1b1b7cb028ed9057e370476884ef09f2563476d5601807e5802b03c2bf0d2209e40268dc0a26700fc89956059dbe3aa4afec2bf21652d8676f8ea90dbe0afc5b08edd275a37025b0d5fd1a623b7c75482bf21663b64253960500a24ac413a8ee106e23b543ba82a316c15816afe8d311dbe3aa415f90b31db2129c01a8ed10dbe396cb008dc0ac07017434d829b050558068598ed90cee0134a1182751dc20cfc2cf9133106643943ba873cabfb3b4476f8ea9057e011c36f8dc1029e57f2a7ed0ff007e167ca7e4edf8dbe3b7aafec36301e94e960b693a481ff02dc07f4dc1abfa37041638dca9e27167c7894edf859a0b0476f55ff857e1bf2afec2d1058a3b7aafdc2bf01f553f6a7e818ea1f7167c01f816d0e460d4487d52538406494aafcd0b30b6d57de75f8eab052634caafac06f024157ce9f0833aabe3488c309921aabdf094412781b922f141be21d83b920dd57b68da85d8abd712342b18540a987530c22a55e999ae33541c28cbaabcf338caf2c77519cd578e0c085a2abc3124c2c095df8bde1342905c3f3241516960c085e10b4957762f590daabb71d24a8c55d98c4a060410e5375869a4dd2aebd17d21dd57560bd95d38be60f4c0fd55d18be64f5aae7c7490b69555695686be97b3157c7754bcbaaaa18f255dcbd91796107c55d5253887a494aa28d11528a157362df9474ab97082c89555c98bde226aaa5c1b7214551e6ae386110c0e160c29b94950e7605c4aa580e928f245f2ae3c6110c0e160c23980ef0a5d57162f784d6a87b1a44a1e55c386d64342ae0c26104ba0e927d9c2110ed611341fe46458c8a0a0a725cfdd05ea3eca723ce471e620a6c6d04e4784c60a846d04d219c9634842538e469fa73f4c2538d68ab7f20643c155bd8c5a11bc29655bb8e0e0c2aadcc1b70322564a8e3d1c723a9522e101948aab6f139409055b5a576038aad9c26104be1002ad8c59506751e6e083879aab5f370c0958d32962b10f421c8435162956b685c80e296f706ec5bd5393859e19e49c9549b8c9a526aad5c1bd0372) (q (ReplayFast.packedGroup 6 0xf16365870c8013000465c826b19a24de4626829d00661a9c1a982630c1a182c2ca85970e1a1dfc3658cc707fa4d1c22982650fce20449238507067a0bbc1c083c503960734004535f82960c4a135c353000232e41358ccd0d464e2c1458313061a3134007805902520afc019829d04ca1fa43d28c990112057c0a984a1199600f42528cc884d732641898699053e05640af826b0e26332a992c15f193109ae1a98c4d006609ac3f5881f0ce61ad2923ccc708a60ebc2ea8cc3074e0f641c18bb8a3db128425384a91992491c6654a89999e1c3c35a47e38b9a1d7a320c04b2ad50d0e1898cc08003000464c8cc124d231e41818342807b18242c8860100790d0e3bf8cd0850704ac63c8c9924d2330201eca89090500269928c828003000433e867319a61d3c666400180021fbc3f183af0baa09fc1d583432b1200b4019803d189a320c9af8c9880030ebc2ea827f07560d0c66383890522164400487d30fc200048f68283199a1904ac480410066332499f8c4c80030a442c8800100ba56241358c4d0cfe1916666933f19910d0e19f83432a4a330a004ccc707120ebc2ea827f07560a44306860b0b2a165c1a983fd067a330c1ec83190636002432253a5a2b61d7a9c9c0430b26165c05b9490a6bf16442cb81e703414d1e16682c1199d4c962c8859710954c0664281cd189d4bb631685329bc74bb416882c71bc54bb66fb82c51f9949a60a38235049d33fe27f8cfea4cf13f46804f55980a118c60e4e79ab4a3d52738ce7106aa0d4c1ab8e78a4bb1e6437852598c860ab21f8c4a124b10fbe1f883eea4a300bc0988088a48705cc0d0523ba7da37c291cc21124d148ce08092eca3ff129c23551f1816e04fc2a395f493bf00fc4ef400d807a00328f3c039272545662269346a04b00dc812408d806a02328abc0b72a6144ce30f91f084d301041344085805e0212458c5dd116143ee33d90fa8f97186c3e5510d8bc2578a866c1592acd41fe30d907ea13f0b6c886435186a24e92839c6cb21b93da609c923290b30d7442c4f638cf644ca797c61f2aed3b7e023955c9c9f0b7c9d64e1785ca4c92276c0c709d911e631684789b3742b432b84d89a531daca2d4d258e125392142d5c105092a5e3b594a4935f08549fd49918bc652fa4c7c5e5233526363169494930f1c74999927e92e3187c91d495d8ae255ca4adc7b50f760494432931092b3010c92849478eda48e24a2c0430176054407a49438d8a02c4417914f106e430443d87b3055a1bc420980e284d319fc92e8268925701441b8827492473d8c14d8f2e924311d4239862e923f18b4a7b491d9f223d2c14a90128f2319ec3c8491b923641cc7c6891b923635bc14d8ff692370a6414b8d76922b246c48a8f4505323d3248dcf2b1f1a0a7c7c94915852a2a5a488c6150baa08fa487c25f00220094060908491e33c6427f8f0e91c319e49af48c79de23bbc3878eec918b17c404d81f6917f37646fc83031b6522f67ca90210606390245dc7751e4d127e250849e916b187c9de48b3821a51aa2d9d0db06ea16ca2dcc36b06da16e2458c18123cd22b6af792d891570434727422584060892082c105110f221c4bc48a7800a3bba443c991083e2402082c8870209196e2f28b8f1b364c2a125c55b0c3616f42e28639245e2702082c1050496196c45388f1131a1594b05895b0e0e4c04086945f249e251421888ac914f092c08288a7115522b696294b4915723c42ad861b0cb6582c4ae897d0c7a217c092930128be0434a5b8aba9153027484148a791e2156c30d865b293a18f232dc92111e21c1c32d88f1123a2484454855b08b61174a5c954f12361c5c2f786ad1dbe027426a465b8cc2196cb0589150e1a517a428c29f1a89047e2f1924310863da2082c24b114e161c00f8025023e23c442885672c16198432986f7020a1dac0838e4d115624844c6861b244922ae2b388a9219a247c29f48a9923a1b9c49141058ca6198437b895b12ca24544ae81050dce3932453c24b2c16116c00b845d003e161c4b888ad12b217bc2689609013d228e2f784d490a322cc47888b10ab619843298587116a1bdc3738f19049e5824128424b8496231c45a88c710a2229c478861d115e043421e88a52c3a4ef2428c8e1118e22bcb0488a30bca22d422d947510c2218c83e911510a222ac0d781d3077205ec4c589d722ae2292428c1c5131e26bc62d921f1151092e463824b2c12093c00f88c7004a582408f88f1002e00a432d810727920a3c70d93d5035621444888281121d214647881070ace214400b8029004a007cb0791f1011d21462b384452199092e428824b110f25c4470424b91e2159c9e788c524fe217c09280170052068445c88e1118e009400f811f1176092c082953d0406385c2189267030e06ac0da88bd18ae22fa428c92b118e007c4708887004a587c2f288f10ace583c31c886b2326218c88a885f002e00a49e781a1118e007c05086330b12250c0d789870b1e251c475848d00fe456442883871b01261e4c3807f2c29251e0d78863222a060484f81d312d1250e00b8029004a007c4a1808f128e01fc0c08d28925724ac46382509257221c2f7958d0bca23c42b388c7002e00a4012801f2c1e4f3c31c81a110c64454692892b011e2244467492b8302251c448892a9a4b009400f812111e2) (ReplayFast.packedGroup 6 0x320e2cb95b098f30d5c1aa88488f5f1ebc67f8d0698d30f340fd4c4d846a05241274c2787ae425a5d6c6852b1d2e666478d0f0b3e34025c2c7751a192a2630485910c0228cc86284c10a65284e1cb8818932f1ec440448db807200dc63f48118b22174c2e694cb28ba012426b47af89f6499a3d2cd070eea342235bc3650b251ad633e826c8d3708d412646978f860622322c00119810e0e1c183d921c609622c9c36d0ebd10be2c8859703410d0e10d81cd13d50c560a0942485072c0c13ac4091595098e2c885d30b9a135426b851d1465062e2c88597298d00060008cb30c1a182c2ca859704c6062c1b2833b067206961ca83fc8317098c0008cb303160b8466782df18d20694626860d0c1618242c8860119860ffc13a837106e6320c669821b0eea2b3487d83d91992331c51990c5050614cc2c189b484eb0004659818b198609d4305860d07fe0b8466782df18d2182430090df199214d427f8b991742180430490df0a6a101c5504275800232cc1a5834d190650f46694263800232cc0c582e1199e0b7c63481a5189a183430586090c0233141318cd306ae1dd413a8b43062a0dac66183ff169e0f646638283137e32640af8ccb0a6613f45b1431584ea0004659818b05c2333c1318cd30eea0b7c6349383190509d60008cb303160b84667826319a61dd46628357034a313416f8c69005e0afc12d85d5052e0a8c65c8ccd106a1a8c3438c790dba04ac05693a70516003c13d877f198e0e9c229836b085e086c6414263998a069462680011966062c16f8c69005e0afc2ea85cd287a320c0fd8355043607344f789eb06da0a5c1518cc3197233340c488350f8a31e43d7812b04c5062e0d28c4d000232cc2ea85cd03164ac46419423263e31a41b9821b198a07ec0e6834313d5062e669818b000232cc02885cd125609e4343875e83170004659860d0c1616446418593198a42cc664859f031633349d6913f18d20d9466183ff043643ec56384111521062e64180011966164c66290b31992167c0d28c4d006216442e985d50b9a1ab425384d5170a19140e581f7062a31a40268e1704ea333c19f83650316330a18ac591170a182430080cb0d2e309c297815f06291a5e06c8ae08c8b174c2e681a50d5a13546268cc9094e18242c88601132e32640a9815f18d2332c29784fb184d164e0d28c830baa17341d781fb034a31340e68001196616448598cc90b3e284c1a1c297054632e49318ccc834b000465985cd034a1a5c1a181a500ca000465980470286027c2c993e924d2331c641825b272631a4662860d0c1617541fe821b0c8a50441b68cc3074e0e0c1ec8aac8c8b0d0c0d28065000232cc0238143013e164c9f49269198e33142298c8304b64e4c634821b05c2333c669877515b5164e1a1806502864c9c64c4343834a000465985cd0c8a50f41a1939f0ebd0d0e0008cb30c8a50f466981a5198a011c12d860d0c12164c2c885970c020b7c17080c9199e00ac1ab877500d20d0c65c8ccf18d233140008cb30c1217543008cc90a6a13fc5d6836b0752330c1c28bd08c8b31e40d28cc5000232cc023825b0c1a18242c985910b2e1754641869b057e0b7c1708c690192333c0568037043600ac02c806919720954322941106da0ea4661838502da29bc46d878b05321eb466680e3267e13fc6644645999e1644669877515022bf414c859f0c891a6e0d280011966173434bd39d273e19b6348875e834b000465980470c1a182c2c8955d19a60694641866d273a4f94859868d06ca33246678cc307fe167c3ba90fb17ea103c068466d800232cc0d28c83008e557466986090b22180416f82e118d2333c3ba821b15fa167c6648343946643142618532834b011c2c8859706e207ac0d2408b8092532a000ccc10686022c0004263815a557a045c1591931021625080a6800300046628759189a00cc6668673054249b43f487eb0f4a207c54481290116128425491ed00fe332c6348085268e31e466782630d6a1a5c34d90ad1971098e38785890a8e3342045cccd189a00cc150926d0fd6207c33982631996022c66886990d71098e5448c4d00660a8493687eb103e19cc6608811026204bc6348c7905c6333c38a866d0d6e32e434b90ac811733345448129189a00cc150926d0fd21e941318c7900b6022c64c81cb04a1098e6668a8902523134150881104c6174c2e68547259616249d984d50a360bba544cc4d00660a8493687eb103e1fa43d287b10ce6330440882bf277a332c5448cd1264a022402d805d18f2172465c5325989a12848f68c69264a13bc06f80ad18f24a460a59290a64b1284992858a951331340198cc10ce60a8493687e90f4a1fac40f93bd19961a649e8934715114f469de8ccb0112016c9af8c78a77b12a4044805b00ba31e465c90ad0b921a5c66887130d6d4ece40882bf09de14741348cc8a68f164425084a71992146ca2e526d90220afc0008cc520b219f43398cd30eaa3332004c69f001147b62c891eca48f164c2cb825d00d200ac30686092766027c0a180c8a3f30e6c9c44811861a3302000c001198100262ca85930d0249b2000c0090c12174c00084531932331c934854f04d7057c1894001800232e41358cd10d4e09741d785950b26173440886cb0cd21a048fc48118ba618240048263268e141c177932d0625))))) (q (q (q (ReplayFast.packedGroup 6 0x40ca6c8c10aa07287c897885f024a5394a7bd46729e7107c59a54e5983a10945d254d98c76275a50fca3d083e292a479ca1f172623cca5acbf5158e107c5f048f395d623cc8d7cbd5156e107c5e348f391e62bf456a919b8bca51d45c3c86b10562e3a5b5c0e9235d23ce5b5841f11e61134108876b25fa306c3b5897512e644bc431911510be1fec10881af0bca2d5c1dd88910502075c4eb807901062ffc87b85830e022e1c18680f107fa0aa415782d7060e14c40808473236a45e25c3c5ef1f1a3e443ac856522d630425b5cc1d11ef0ee45c348f3835e179419f94b511e623dc57e8ad514c651d41dc843b0f92217c8cd81d7225604940188207041252dc0c6805b16d552d6897885f024a52d48e8841f164d52fe2eb9178a973147417854b5a3a22cd25c9ca4b13fa107c51e4a1f943e2a9457e841915a9287e50f94b517aa10945c954b5a25e218c88a8b6118672ecc20f8ba498134b5c42f4a1f93fa292c2128a1e95d72bac6198c08a94b15940bf8e8ea28b11343b582110bae174c8a291789867107c619549d813a48e2a4bd5292b35525614a8d58a357179c04191aa92c3524446fc8df12c2107c4aa5491a922242c2038980a923102420988e49a133264a484cc7809a55b2659c4191965326664c8cc715552886510841f13dd0616684818513e952465cb8bab08262a729a4c56b269151ce20f80d0a8d717948e3545d8c0e0ffaa2dcfc905823d2aa28c2c11f8d36de6db8d11039a37b29fdc6030c0e03229f9cfcb058a37d29f8cdf1058a3f1a9f6ceab05823b429f4c45d08be15340824f3ba7d23d3c1638f3aa7d30b349f953d194ca04345795113864e444a952d2a504f1214e4298a2e9f0b0b047c24fe5802a009c0d093f89d1b05fc5d84e8b9fca3a2c7464fe59fca3a2e1aa83411d15410e333802b06621cb20f6c1ed2ad6410a9dec01b001e069a9d9c56d08c614129c1c0c5047909f613e90daa68f06b49ab531780224c5a98fc045033d43862ea83a69e030dcc98f4d2f9a5e43847604d2f9a5e3c041488eb49a5f0a5414c8eae9a5b34b414a8d2e92e306b42f28970a50315ec93d505d8af64a0482e4e699cce39a43878e64a19710ac8658de8a18717cca1c4efb85520c2276bced707493bd644e945f06423b5e3538ed69d5b57c42e482429cc315ec38f4e5fa2424e2a522ce5f148a4c942809326948b291472fce610682397c1a983571d5a50f477d4e619dea430c1a5834d1cc250f47824e5f9dea0d5472f5327a64e3abc1ae8e60a64f0d4c1aa8e58a64b4c941af83571d5d4c9678283531d753bde308860705be525a76bc28929e60a2a522ced7148a42d40098c4a9daf0144a1d865104f53b4e77b8ed707b63b4a991c1bb2a0549b631695dca4cf3fdc14e8f4ca4c7574c0a690a2a4a3104c20f8b4c8113181c302839b011148e62f8916aa43355f4a2851f78c22181c077857f022e14bc024816296df15bc5b74ed983ea06e412747b58f6a1eec09288651db20882418c677188e20c43784cc58e223bba656c1a324860de2650cb15194210fc2228b1c9943536458b42b7856e26bc15c4b8b8772074c88a8b8a98bb113491c4c4b86da5042623c677007611a2597c0c1024110be699812f1c3902261cb8400800317648fb8b2f028e17640a5813d028602240008053007a135c21788db8eb207f2000c14b027a1824300853300021e8617090b28003051c300813d02961824299935b0c8a13bc0a18129000220d43d088db0162329c64a82c3198a244e33982a120b11e8646d80b11896311c62e82c301be1eb4857835d290100060a381431892236c0a38601027a052c304853326b6191405884ef02523284489803d0942325c02e8147029604a46528c9500020a4c3d0491391b64d6c32280b109de00540048c9700ba329464a8001194e0a4c25487a181be1e849284089965e051c2ec814b027a050c48980150112329427e8cab26b6204432288350012328664b82f7195930ae4ff856f140127ee64784fd19190b3e500870713f502260a385d9165e164451980890003325416182cf00024d6c6554089828e04f40a581431226014c016812901121eb4072821b18f902260a3813d0296050c489802d0b2228cc09490af0f46312461584810c9a42b40444c2b8b2228cc26b88350113325c0448c9492271644489803c81130174149808920b2128433584809853003c8764b2f828e052c2ec8ca50bb247dc09e814b0c121804297814309a2051c3048c491946129427d8c2b17f630a4612854d022e2cbc21e877f194147de09e814718c90cae195872ca3db18b48b950fb8bd6176287cc62d16f923c64788dc6a1c7003c90c4cd18afe1532662d2bb01bd32e66688cc5082632e2686c6e7183d34260c3817f14792c2687c8b08997332e43b58b97198a1094668ccc519721dac668840d157d33fe2ba951699a756a435f479d81061e72668ccb9153906160c28ad48883082c2204817902e1de2667c10715ed33166628cb915b533362f185751f1533166628cb90ed6332e2058be6931b2634ade85b101e247da664cabb0af62732434d32310d1331665c8baa90d3187c4344cb999723314555876b198f101c5ce4cc58ed6326465cc4191971330e028956c998310f421a8b1e99731dac65947d187a21f42659c40328e5326620f84091535) (ReplayFast.packedGroup 6 0x60412885990ed6113487b893920ce4b645ce81ab2b7a151c44c81f30346398caee887f138a0ee455d49c590fe15ec1dc83bf138922660c0841f185e21fc1dc845319923c1a0f9d0f70a8e175c2e881f3002e116ca1284d083e708443b585d522e6138487b87090e16174422695b3260e42c449081f32b122262617cbd713ca30bc21c8b74ab7b113483381c325b22cbc7d9527997ee587c5df4b8b8cbe1c32502c6bb0e190a9650282a5171649e42ee862523aa5426435882b083e28ac21c9467a34e285a943c1172a0149e65028b8b2be92e761089067048217540614b8b854a17840c08b9d1716471e8978863222a101c0e98bbd883e2efa5c5c1810bc2101c5c58bbc973b06042f082a50c4a166487b8701173a44bc458886110c62194397907d222a221488681d308c22aec20f92790c5e2f448a2923f179e17bcade86ad09aa1d7c03c83af238d49e620f8625225e218483e910d08c206042f08863222a074c432888521ee1c04226927922f2419c08b813b02922f4ca848530a4f344bc432888511621cbc2e881ab0bae4a5c31d83af17a61d7c2b292788c77045c31d4b9d83021784152841f17162f5a4b2c6b30e390a964b282a52c3925961528c5b14410a962cc818112ca0bacac78407083e0a9420b8b9c854b107c4588625225e218483e910d0cf6101c43191150fe21cbc0c0844f038a0cfc1e783ab04fe2d3c1e181cf083600d4041846917d6453c3eb87e90d5a09b415251ab8e1a1b2c2984bf98ac246aa59fc407083e2fc2175c44f038a52cc62d82110ed645e483390f72142068c09d8117028e044c0878149020a2a5c196802b190a030c4fd870d21221b2c17580550a6127ee35286a70bb21d6c1d540c38c5e030a4b2c1810b3213bc31789fb12ca281e203841f17f125962778181089e0714a5985992b1e44bc458856f10ca1cbc8e08885080e107c4b29453082e2e741e787d70d5a2cfc4de49fb89de113c0e294b318b608443b5917920ce43dc85081a3250e04ec0898141021e0524061859718c627ec01593fd0d96450c408827300ad2816ae38a052aee57d42ee954510be0494834841f14552816ae39467141a109450295ef140d293e20f8a4ea8cf519cb0ec41f146b101c51a5467abea1774aa2885f024a519aafac41f1499571eae395f52c39587e0d79624ac3b06042f08b19225e582e431911503a6107c58d56058e0e480a58cc1810bc22e2c58c55f5ab8e57d45894b11967210945884b13882e107c5894b0f966e109458755f5ab8e101cab995ef879e5702ae3d3cb2bba571c83755eb883e30fa837d06f2bc7107c5eb55dd882e107c5da55c7879e563cae0c44b1de94f2e0d693cb233d56f62b7871cab6315bc38d4a07880e281aad2c41f080e2c7aac7c407083e2fdaac4c6bd24b5519ea33843d20d249540d5841f1456112c62b8a21882e2882abbc41f141955ce20f8b1ea90f18aca435567a4ae046c015553d8e0e041caf54bf5880e2fd2a98c101115954be0898076aa5311344565507a95a3c6aa81d5c7223551662f8809d28b153de356949c9f570a047d5495d820225725c4c445171153ce32e86630e19539606b895ca9b3183c30883faa94b15bc3739477860a1c6a3cdc48d0f3550162bd952e91e70274a3b430b91e60c2a94dc44f037252cc123929b0486045c08248f3880e23ca9d2c5f307a21d7c0fd938707554a6e227824723be025c1fc52858c3e4a6a84ec42718393bee302860f0a5d30e62bf853096cb027435f48f388263072185c8f306162d92619c21f087a040c127895b026a01e41fc4b65958e2d9456a8afd230a52925b2cab715aa10e457d8b6513ae15ec6198a6303722bf490b885f0ff611348bc924f02021c0477d8fb2986715ec93b812510be485c57e4b65956e2b5421c95a114c606d453d8281076e469c410887d1016462a4b9d277213a541a185c30b1871111e086910a861723cc5b2830a87cf03cca02430b92e60c2c619917686170f44a1b81bd0702187c5938c1b183a24e48bd8449048e04041d589d704fe15eca2f90a1242e2f2c38082bf10be219406687fb110a0c2c183871b088e0f9c6f44c3398b653ca4b9cc3312e64a144eb861f083e2f5459a8c3d0872113487b8fb3253622b438082a910be04043fd8308a50b5684a79497387a617cc4b98975164e306c60e95d1037211344eb924f115a15ec3808101242e21ac4329193110a04d438e80790d5a31749d295d2a47310e414083b7234e2084414880b21a6462c8ea4b6591e62d94575466d8d0e19b25b2cc33230a2d92608d43d0ebd2d966198c11087a107c101861f10e62f548d38b649823187c4b98975178e474460d812510be18f431b857b0aca2ffc4eb8c11013a48e4a73869f0d7a1c24acf51f585164e2c00791f4a2ef105c9424c33a2ee30caa57c071024d45de20b8425183944f633486f52279287e07994ae91e723cc50f8ac715aa2bf48bb8c5b294b1064552517793fa2b1c56a8afd14c6517c2259177154a3b5e19083cf1dad45de2f2947510d620ac1df94a8943f287c61ccbe117eb107c5fa4a1f943e23cc8bb893922f6316c1288147022e05240d194e518b6107c5d98c3d294a30e2942c41f176545de4798a1f15d6540c1e79177225e217c09294f6a2ef44bc42f812506421794593844b035a47cc8bb8101250a)) (q (ReplayFast.packedGroup 6 0x25462f595db02f63a342c881c507922542746d58f0bca471a524c07b0616101c5f946d3a1aa1be2175c21109de01ec226876b21ee56cc837810505d629242c885eb0c5a419436990e10e1a1a942ec81c3236a247c8be8a2094930c2c52442eb89de01ec20d82eb0bd6107c3fa42eba1c21134837810504221dacad990f709de0bac20f8fb318ba42449f086a50fea16442ec81c3037e46d419c917d123d1fd61858c3a85d71134837810504221dacad990f709de49ac0e28a97065a0bac2c8862d25ee27ec3fa42eb86163a3417550e181e2043c27282af109d41be08b94bf0c7541963b582110b2218b430a92751f6518ce3199248960f2c1c1bc4fa3864242941d2942921c20ac489093649f3f065c13783769deb0f241d54b37883e2cda660ccd90bb126260dc92572ace26240154c338c1a0912617c3b705023e7a20dc41b28e52fae45892970e5e54d25e9c303230d2ede0de93a4973b0c4c7734b8b85520fa4a98830896d30f241d44b65832e09bc1bf4b1f838a08fa4c4c98916f52c564dc85310a6611c49094b118ae6177c04086b308c64c848d684b0960f46641bb4a29a2921c7a50ac3d1037a315ca4b49c9961e2da24dfc82b160d26e637a936e92c753dc38f4951838a113c43f83670759111e2b08446929f10f4773494d82b2050c96c48ad822e4ba4879487f889e4f12200c44d04221002434cebf1dda0a6c6994867a0e24db49c147038a22148430a465d85d2331c17642a58912555a05ec1af017907ce51483b71429042632c8b8a80f707cc03d8109054a19745038703049e16644a688691575197603d81f302120a94381865d140d1c0e4a78a070bba189422690f7115a316c38081011576475442f87fb10fe3eca152c10900f607cc433824f054a16643818da52b3605cc3e8844b12492536acd844b065a1f42152c951054a15ec203841f129a30cc58f49518bba18948ea885f024a46144a88963083e494c58d49638bba18948ea885f024a21ac415841f160d25465889069083e26e2433c10900f607cc4a889250bba18948ea8865110a17cc22690f7115a1c0408089bf0af61c745e586ad12c6105c20f821b172a21241e8886692c706e44b149bf882e107c4e4494b92961d7a4b1d0f7089a0e044b18c5c92a307cc084807b0be60f4c4df8b15080e107c5df844f0372254258ac625080e107c91c8b4e92a325441d549bf87a606e42ee862523aa2194442886b232620ac2f9844d21ee22b43808101137e15ec38e81350d5a01e43af894b2ba526fe62d89bf1623107c4e649bf883e26fc587c3b70fbd042608495dc904f0c243fe882692c754942ec854b2afa3b82084c07b03e6258c08483d32bc6093c1898ee5076e107c5b341098212258e8c2958e92a3254490d95870c16257e89090ac92a3113c0dc86a70b920a2c12280750c1a4f1a084c1092b1d1e1603c95d28213578c22688ad020243dc380841f1f660aa421c83090ff620848d38b6680f701ec0848785129f105c496c41f176d21a6588843d2af11e160f98a072b4219768c28abb0bba18948ea885f024a41a44344109abd601ee0f9892d00f6197449285dd0c4a475442f8125025217cc1e98407129a06f420d841f1982257c58f8963040608941118109021606c43c2817b043636940fd92631152056c0ac8beb0aea37ca3c2c5dd0c4a4754432888510c241f43ea88490b464dac397867b00761d7c3c286ad0f5220bc06f9065244d253658a841f161d197603d96090cba24924a5c17b2a35249620b8d088cbb091c2f983d3230648b432a865d04ba096c5b28d2f080e249203dd5a10be6166403d870307a206f422587d107560cb4197959923e91c0e2ee862523aa217c0928703083e105c5ca4703a0d22c4a03dd5a10bba18948ea886b1056218c8e4885f024a17cc1e9918500f61cbc3a38741109205ec20f821927f22c1c5a58b1b12a222cc21e8bd3044a088c92d8101035641d40fd8bcf00f215d4359956280f746141e995a10bba18948ea8865110a21ac41588632392217c09285f30ebe4f7c356841b083e2c1c5a58b1b1296253c10188b3087a2f4c11282230202042408585c70362253483a8bcf0aea4f74ab184ab0e3a01ec23284630e061e2c43b86f0929b25444a686ad0e02496c38e86bd0aea2f3a583c43920d2469c58349898c1a08f2496d5dd03e624b4203841f17ee2cdc8c28bd7291625261db8b66925b0f4c2f996092536460c8b086550cba09744a4892d13121afc1db82810d663e8a58cc3d30be6091cb04918322c2195432e825d04b624b435f8d2e961f2c7cabc8bbe93a3061c96742a5880e107c4e841f3854a07cc58795f50bba18948ea885f024a2c6492995769633107c4cc4b0f83e60a941288b0f12725872587d5f504a258742ee862523aa217c3fd844d21ee4b643808101083e3ecc515887f855210e418441f3854a07ca434c41f167107ce43481f3161e4f2c20395732796112c43f8b12961f563c225945f0e022c3c101841f2bba42944f282a9087a040ca714b0f88962c3c43fc3cf1de921a60f981810bc221a489793cb2c1521a68378b1883e709440f9887f038a113caf8922304861b84968860d020227ec4e2854b0bb217bc203841f17ee2fac43489d0938b0484386806f0cbe0eb41d583cf06752266083935490ff101c20f927883e7) (q (ReplayFast.packedGroup 6 0x47f2490c45d08be248293cc07b182528860098334807b132402486bf007a4d3451052638baa07ea929c687079524be0f7892e87971a8c9c280750795492615f82b891c3238402e939aa48b02ec16c9292a45b18541f780c520e1489e16f9292a44312842c5521d936601ec4ed506b808e504207ac2bf01e9286e3038a1a99a7011c83584cb0b12028c669940aa42717ac2f790c4a1fb181487e52058c0a48728ffc1851439280603d8a00a3f7181c92251f58372091253fcb5b00f629fa57fcc1f00f62bfa8e3c25104810f2e03983caa37313849ae51ad8162343287dc59121f5466636b9220a31b2a041408abca31713fc686518383e207842ec51778dae42449e182bca29346d4122472b818208ec09343f587ea1cac19e40e5967a0ea2070c0e100060392883d3e309b251f41089106890b1284242411d82520472863c1cd03110b0e16190c6a26b02c416480e2a21b1b5c84950c7807244d2849c2d52511334e0328cd2a0d7132c664506980664dfc48950658982431a797d3332615391e0218151272d369e34682e127393496056812d01b9343601d95ad08d1334e0a280a299931a7c8f540dd894613ec33880dc98d3432406d4c47815a04ac06d4c3f97920a045ac4c3d8a8e424261dc5ef015130de0838ad2986b30d455f843f155d30d621a8439155930c636c9564985b4d44616856d18612fd636886db04ce0af25decbbd18412fce59186e716592f5e36d910697ab2c04a318aec977b34346054b958b3e38125c5c2bf06212d8e2bf84e1294e45ca1a7cd4b1b4e0d3c6c04b35a1122cd25afc0cb24092d2659e940892a313842bf92d312a12d0e9a194a2967343c48634a25944a118c51346298c4a18a45754b37937214c259ad29d07f92cce90284aa8f2300fc3c84b31a7d24baa58dccb319312c6633891fe88031dac20049138066244a589c4ff188d256609c8958949b189488649c98bda2722375c04f0dd5292ea5595a2946b1964acc4a218c9a56a2506c57929dd282e03c8e4693cf56bc70e49e58eda524a4f0c1bd18d127360808308923f067448f495196d60592492c5450bb10bae26e82ea91ef051c8bd4873a126334a3fad23d20e915661e985f30e92066cac09607139a07d220fc3670ebd105e2f191d485d715648fd41f3969207ca03dc2eb00f61fd447b8951082e252449244179626080c30f8417083e2e5421e8873161e2d0a4e4c199123d26fe1fb92c307f925463fa95dc92930f442f58591037a112c77a48f78fea0bacaee8b13291228823fac07b05d61fd447b91752b0225740d58949083e080c30f843d10e6088c092885f0c7a254455d856f17a125464e491a70ade2d8a4a4d1752b02187c20f8b1b16722cc42b7863d10be21ac09289be91ef0bac3fa88f71292107ca448a34929357bc101861f083e5224515843b10e6519a47bd5a52bde107c50688f716351fd603d87f512a245d44ae81ab040610f420f916712922f5a4a8d58f2bde080c20f8a4d17ae523c1dc94708feb0bac59b407b80f645dc03d8bf500f60bac3fa895128be461438089e1083e522452549e186162cd45998a0b0ade1b9c97d912e8feb107c59a8c3b0fea2f5461e861f0ade2d7c83449c5aafa41b23ffc2f71de11f7e2f587492bad101e03e83c303ad0bae3ef87ff05d6563c20381b912ba2492203c9c513c2101c5de49e191ee58724aec5eb0e92066cb0383d312b9273699d875e938b17ac2c881c50bb2113c12895f104864b4437089fb0a9627124aed58126791ffe3ef807b17e91f7e03d82eb12ba107c2f585912a5243dc7d981010fbe187c4cc85d9038606e40e28231165e1ffc4e68cc91632151c5e58bd1019646e24ccc0710a962cba3ffd529020243dc1288b1925961ffca7289990cb6279a3ffc9e1186e15ec21c94ac8fbf107c87b87012a52040462e8fb32bba279461f8c5b17ae10e45c587ff0ff61ef4410906b0fbe30d41dc958114992ec62c884790c5a278e84489e28837156c20d92c696cf1a942ec4b6188ea16da58cc44d20ce070c108876b2b6643dc9e78b189697159494a863c967f18b4aa14b1988f218b44888d252b6d25764eb841f18761fd4a9480d712b9293e1e7875e940f46348c5492d8ad6545a40ed43727920f4440e441ba45e18f2175c2eb1632106c49285eb0b2224b40e283cf079221fa496ca07125a5872503c1b9048e066cac9492dab1e2cfc20f8a070cb6101c5df441b96320bacad0841b149e24b45104a4f889a43dc2c881c522f627ec08b8a47a1223eca496d5dd1762291c8978863222a2aec5b0892c948f107c20b865b172924862a78104883756847978c5b16ce106c4908a4f2b4215bca84863c9243568420f8a4688371dac2268c5b04221d249ef90f70e0256cc897886b10562ec420f841b1f66317415783271242272455d4921883e44bc43288850e9217ac2c8856f0e3a1ab43af943321de16dc22d865b16961acc5e780a9124200aa5b9c46116e52ec6897886b1056107c5c78bd096cf316cad0841f18ba2f5c526831708720ee422a959516cd2d261dc83c316912c66175807b17ea45dcad08aeb18b6254420f8c3d17aa196c5254a498dce56c24a8c41f18750bae03d82eb09de56844a8958112492546ad0830b17e62c642058bb085d70bacb0e84ef149225444924d5d8de63572746c583261d) (ReplayFast.packedGroup 6 0x2614611936b16ba0a049648307054e05ec0808b611809170e10883d700f610042268c5d062e3ecc15482af21ee1c043eb85eb0e9244bc432888510c221044948b5b0b862d4c2b786e716de1ab43af83af06ce4b242db846129a91f5e2f58749035e44bc432888510c6445442f880b0ff6179403d882d077605ec0eb95db21de16dc041860308b60a041c887d7181a300c12590f318291f5e524830717f604045b04761854a02a41f183d700f6100462d8c5d06523ecc15890f70e02247c8978865110a1d843eb8c1b14920c2a3ebc1af030220b48978181252e0ebc458872f0e022194442807b16b628ec4b58b6f247e1ab43eb8b50947701ec494912f10c241f452684610bca218c88a818103a21c040788a3b17d61a7c38689b9187128ee03d8b5b225e218483e8a4d1162219444285cf0bde18eca6f8b510eea46fa061c0c309de0c2a48fd12f10ca221443191152392218483e807b12822f3455d8b4714922f0c07885c3178e22c4526914708c22f047468583166d0f8e05483e300f626541288fb32a5243dc8a98a4100da2cbc2bd854710e70c4c77543e3815201ec46188c1054a187c52183e30b8628e487b8a410e0215bc31e87df90ca221452445c38bd61d242c8821121c2546448f8d9b22fa1274af643e380f6290c51e906110ca221403d80a918b6288c1528a41089a3ecc87b82a9055e1c045088a49147228ec432888510be1fec46188c104220a04183871d02021acc8bc9149146e175c2c1809925d50f760a0825087271a1443940a9a39601ec1ee839317ca2f9c8978865110a0f8c2f587490b2201ec5dc895512ae187c67f8b4d0b6202a4a8e8bdd164229243ef870717bd0f8e03d8f328727472c1ee841300f62f34611861f0ec20e4c4ee951d16b90e4e897820500f6308c42f880b164e303c2f58591179a10fc0d78985130217949b58b5d050224b41c9838b180a170c1f180a9261a1f7c60b4b278e9201ec5e6861f0b6230142ba951716b91d8603d8bcd035e30749b5929687bb0f3c0e291cb225e218c88a91c910c241f43ea885f0bca0a9430f863100f62c9c6118be7040a113c43f920d183a22c40c085a32bb21cbc1ee8c0f2892094475643dd983a163c1e7887f089e07149be84ff09ea3d5441f85ef0ec20f7452783c92436002467e5449a0fa187c0c085e50b4611841e7832500f626149be8b5f180a451c5ae4b5f8b063a344dc8b5e964f472c8978865110a01ec2098be5241a2f844588775164e09444e795f10af653c2593c8b100f644bc432888510c644548e49449164e2d32a39c0f128e52c9e397914717b61c7c2f78b26a41b0f3c43f81c52749472e03d8a2d00f6104c5214d9b8e921644316847927be278a37ec44924190e9e611841317c90ae603d842729110a96152807b0a0e51f4207844d17cd0a9603d85070c3e0c341d38d9b28fa308c5ae948b241a2f34a8e89dd0ed631747d982b90f060d9437e82a49b370c341d3807b28fa2d74a458d9b28ce2f349b591ca9b3742948bd8d9b1139522e03d85072913103c5f3547d80f6588a15cd0f722b23ecc36b917909120ae42eb80110c764244326949b04f2555a1d3c07b0a0e109c5214325864a0e9a5afd07d0faa57645af8a4ca5df15c499050438cd244043c186d70d960ba21c1c34507051b1e49086c69f0b2484977492f829a24ba623c02f188d1cae036872a9d1b17bc7464ead889e3ab240ec1bd103907b602281ec8707114c1c1498d8b0626324a1c2c91285106e30d841a8f3715e43cd46658cca410a795cf851e553bde1708ef6906313fc4184ead838a3ab2522c33f14892d865b09148a8e726e41785467a71a0a1c0e19178a8c713842bf92d322e6083c10691f70055273638089cc93fb17742f289fca70717c49c15449a89215d45ed54498aca15bc5ef915117b950a65e4807b157150964aa89572ba12996594807b14c945c63039170a82301ec5334a0194022902153c6b301060a9a9e7c15f23f60912615cc2b13f122a6454824ea7973a4c806859f20454e062ee9380a78b167c774440184c2097c2008954a77f097c42a9086a28f020c2ba86b3228d4e962c885eb07911f7e87993c30c061f7a9cdd27f26664efa51dc5750aca28dc8a88a3aa42345445694f3397722d347998be099ff2ee45a68cff17b5261e2b28707130d1b86843802b021e094437047418e8248429cbc6e90e312dce2588b7303a144660dc85f126460f24145860b0d4e486a0eac1d5223218e25b0c5e916c14e0e1e681bd032e026c0fd536f877651229b5cb5d07762f32863c031218d47fe2cc807b030247fa9b2c1bd07a20ea29aec20b157d4d4657b807b182d4d36611807b160529a6596807b14d14cf693b8aba964f1ab4527496b97860eec5a948ed92d601ec4764a63964e01ec5314a5980f62962590c9cf00f626924cdc9b700f6266a52ecb2100f629724d4c9d300f626a2987cb6b0a614c1e1018b1ca5f73374627813118d54bde6998eed05423aaa5a4d3c316914786a2f917b0e024782975c4732bbd478e1e891e2a5d334cc77484a71dd94b8e0988db2922700cc15084a92736244a967c2db21654a260d685e523e524b630d892ca45b01ec5724c2d873a176258cc035163123f694488fc827304e497147818f0248b2612cc2518594b0e023827aa51301ec4bb51fd837e)))) (q (q (ReplayFast.packedGroup 6 0xc844f2896f06ee0de40ce81950e960a124b7d0a5055e52ac1378271167a3e8a4b5c52d253e14ba4abc56f1812485a4aad1d11575252e2b78b6f2666485a498c08316e521c62f281ad12611e5e23785b11d1a160c39f8b148ecb52c48ea4761ab0a1e0a382c047008a0dfa200d07728b104de51a828a81531d943cb8129015206e409b952921ee43ec4cc8fb2826f1d943cb8129026e02a403d952908021e6c38280a90f2e04a43b2952921ee17cc0dc857b0ec2152c2a388708ec301ec3b28797025254a4080857b250a21ac8c980a9026e10043cd844d0372252c90c813500f2420c1e8876118b9252e3cb87650af602a4094952921ee17cc0dc90d90b1221c62ec831319b91e6e87b81b927aa05e41e98c5d1f664564194879b2612496c0cb826f10af1d1c1bf479b87a617cc8488b2f0d3e01943af836f2ba51d9609b807b015206e43b28be112ba1e6a3b2c13700f62f9c3cb80a90be606e45f2857b250a27444358865172e464c44283d310ae21c45ef849311361d9430490770aaa50645ee48718af617ccb0a898700f21ab44a5908290af1e5c03d813717ca4a1442f884317b6215c03d81370f2e21c45a6476592aa06e40808765026a06443c24871a50a21ac8c98863239215ec2ee81370c3e01ec0408b110d66258409a8bdd29ea12ba42bcbdb17ca54f45ef4797815204dc42b87970372187c03d95a12a5243dc87d89db02021c042a5848b1696275242bc0a90be606e409b807b0f2e4f5422695a12a521dac20090f710ae275c4ee89d1138e05e41e98c5d1f66456452582b12106065c1b79309140a1d7a42bc07b270202a409b87970be606e430f93d52b4254a420090f713ba274ca8281010e0243648ea84250bb2217c4e385970b2a210c1e9911f13aa496c98488318cda1d1c0cb837e8f2f01ec5f389cf284a1e5a3f8c1b9048e2c223cdcbe70f2f10945cb476592ae06e4080811b023200ac0cb950d2ba51c1660d8ba913a2308a280d11910fd137e0cd83d30e92581cac08b8288cb104c4ee43258ade15944b7873b180d0876a6d8554826f1fc451d80a9037217cc10283d700f60f4c4ae8137094208740bd82b9082615249a689dd0bba4184424857b10ca1cbc43891c1110a1d7c356871d0e3e1b0c418421d815206e409b895d07ae01ecae98079082615249a689dd20c215ec4359193264204d40e8810120ee585460b4137815206e44ae83d30be608141eb861f00f654149c0863910c22194442813702f6104c43882b9054a15249a689dd12fe260c06b80cd0b1e21248e0872f08ca1d7c35686310f36398438e86c30de21c1443a84df10ae1d943cb41378c3e01eca8280a9037225749c0863910d6464c10e83d72ba601e44b5872f0826277460e8849043604da10eca3b01520f442f9943703724f5422783d710fe1f44192821d223214041b58a4f21ce0c4c35e86bb2085087605485f3089e0f5c3e882050c3e01eca82863d10c221ac43287d52326221451e817b0a020dac209821d149e4d3487380cb0d5a0c4ca07871e947b17cc4f08079089e06e41e88325286e4f5403d8bb70e8e104c4ee81350202041cac3925b182d28ee1eb840b1a11271613091a492d70f4c2f995d306fe0dec02380a300360cf42ca8b7a92c318dc2ba86b32961247e3ac85d9051a355c7ac8f2d0536351a448c11717191fc605483d700f62584209840b0be62eac4c293d68faf32541488c968b871c3c80b448d8db61852054c5c30bca1234054807b0fe1170e03d87d701511236054848d00f6094449c85c2815302a4246807b123e2e444e38a1d225e218c88a88911681247e24682511272247a488c07d20b9225e2c891ec8ec3271477046e190be1fec183448d8dc2123403d87610bca1fc68978863222a4a2c488476180f61f5c24646e18dc245ec08b8939027605240808211015232e490d844f038a52cc2468a9721420cbc3f887610b2227ec5234761a25e218483e817f020a1c0403d81a30ec2106c1858425149a303c9a684610aca14c464689fb13711b86246807b0b8514ee3738baa891b01ec0548a1d225e2194442891f21ee2eac5d48701091a29245d0448d815201ec2468b91123e43dc3808ba9089a084465c853b20de2e8a29dc07b143a44bc42f88430aca1b845d285910bd618b430a84db240614ec5cf848b0b0616c423788968dc301ec50e91ff105a2d02246c91f21ee1c04054807b175211341088a1d225e217c4218861126a24dc0e290a122f60404089811717462a5c20d856526aa0cb41978ba10a8217ec370848b091a43ec5cf8ba508e62d7a48fc0a91a1124462128bcc8fe301ec3ebc42514851d8603d8425182d170e205842517cd152603d8c1d08262f821f1c07b26cd0a9603d8bdb082630120e8c07b181e104c5ee40c380f62ee42098bcc81530a940548fb3055e3174194876b18b6084422692fd07ae01ec20083e3225e219444285c304a254a487b915300da2cbc4cc85490e0217440d585d50a8e24443b081d101861d2431687d70b6e45f44be896d149226123ebc45b236a11fc92d41d1a25e218c88a886120fa179403d8181149a4a5c0e8846100f2577ca8294ad07123b1a3b0c9cb157615ec43945c381520a947d982af055231741948c5b042211341eb807b08020f8c89788630fe2217c3fd90f70e02247c3b087490b86) (q (ReplayFast.packedGroup 6 0x25a42ba91328143221c00b8105005215fc9f4892108ba18ec22d807b1212232c21e80a1028e050ca5695df0aea23aa050c88727d21dfc7738fff0aea58341264029910e00a49e496090142221c4be896d11d2261448c89571281028603d890911de243446588dd0ade485c21e886b1056469c46740298ca6198437b8887002e041422d845f08ba00a40e789210202045c3ef807b01422424477932d0ade23c23efc7df110d073e01488872c1e005c0828581039e04040a5811701421f7e48c88c3251223a20e7c887020a117c22e85550e021f7c03d890911d623bc0e7890c8fbf25f44b68969130a073e3ef86368143194c33086f700f6242447791db121900a632986610dee221c00b810508b6117c22e824d21e6045c05485551242242447588ef121a1c040ad815f0dce252c012cd79094e403200bc8d1002e230c03d88b8803f128c6cc401791a2116c00b8029004a007c45281cf02f622bc46b88f5125217bc12880a111d601fc69b87510b3e34fa494c8a5039e22bc0bd890911ae00a400f8017004a23d42f088e912de218c4359115105624a446581ad080e233a494d58d171e237246bc8e908b617ac2db890d0e92106446b48af82f6116c03d818102fe25d45b68936914b229403d88ae839f24a44748909119e0f0c03e81cf222a218c4b7c8872c1e17942bd8638925301ec494807d110e583c054896f1231253e6f182ed85da0342480c73520fd234eabd863c91a34f2400b8029004a007cb04960f11a201ec48088a51212023ca0288ca91a322bc4be8979123250144a0481797c22f6c2318bdc85df01ec21e8a54819f0bbc06780d08f3b1d1c336837e8a7f0f0c3ce45078bba186440b4401933e1de21dacf5f06be40b2068c0d100f6141a10ec3b5253103460688507043a10f4529421d8a0e034429f843915090346549850723b2141c0688557043a234c468876b129e2a3c54a856f0aea10045468a8b14a613842f7924b20ee4b4c535830d0e124824a8194db131a0ff444d8a91089606ac2ee8a8513db21f48d3494f8aca2a52200c21d0aca15bc2ba8a8f151a454454540d18a0e10042f2863f10d620ac4f68a85129e0344541494f929e467454349eda176141a068c41901a1100606885071d5a034490b886b1056100454291a714d5267e3978775145110064f680d1230a4712188d383080108761888a85133e2a4c10e8a8b0aee234474a8a870a0e54ec21c8b751dc2217c4f68a83024a49dc529879b8f3654a2770c3b129853a56283894f88120342188c31114a614fe28388d101a242848e24311843a2a2c4cf8a930a0e54ec42f8125043e49c41278310843b267c2838e9510be049410e8a53049e49dc9388a850623253c543421d8a0e17bc29f84931dc206e42ec86090622326c7968a850872336411a821c9e5b17bc5498e9510d6464c43288850a7e3b8424981b90bb22a544cf86010af6481c1888cdd0c1a561490d92cb089e0912770c5ef0a0e3a54435882b0a7e124c4f68251171e2a140e285d90622326a74aca93133e3a542bd8a94929f112c188894e9d5b10645414b0ba42a2c2a74ad21701a114fe547899f15263a54529853f0e0e2a5274ac5071d2a54a48ec4e9581a245648e24e8d904220a442190d326d12a46283807b152139be25b84c70bb1396e03d934d08322aa2454c1bd11523692192c3251b972bb42ae8dbda4f22bca576cc0b00f62bb2192c565064a15bc6d0c07b15d1366e4bb80a911c925ee4bd807b1209235649a807b11a9249e03a8c2c919b249c03d88cc9aff097c94e4d5d8e261c447bd8fb7052636a2528cb0500f629426abc5c32026406c388901c8b87170c38a87132041170e2e190149a8f057c2c54d319416368488b8d4a99ff33fc16682cb1b9533fe6de82d11d6d33461628e870b3e3f1a64bced51cb607346984c8da0163a442cf901e98733aac1668eee98130b147e2416baaae05ac79d4bfb8eea412a13eca1904f92fde2f285e313ed2fae2f3936e8f2f03c4316879697af1a9c2e4938b02c12ede2f292f88fab2b2c2b78ac28c4341f43ea95d90c4229325dac083095d2e6e39f8946972311bc7464b5f8e9249b2584cd5d05e107062cb81c106462da2525cb5f14962c223fac7f5020a16049f44b8d89c233425c1ce9506a60d541a08e6e96f7040c0838a60967319dc8c5495b9afe0d246a44183820615ec4ad8b3882fb060c0be878a96c33e84817829b1b15205e373881726152d7e5258b0096b72f5c15e4b4b9cf24344738496ba9b225ac1fb4b35a112446c01583fb06662cd259cc57b02692cde2f791a0965f15ec90b4b27875633641e44b15a8be17248bd4b118af24a0a3ecc7d92aa928863b5911b07f91fce14c8ebe83ab18742f281d4866f288419b47cf8fe61f3a584cac9081a2a9a54bd00107b23fa2525ca4b17ee102c5da4a4b884a104c5cd4a478c22181c29782e50a5929061b894d2947b146ca5c4a3b85120a1c32c801b0671263e9fa898e940b11147d549e5804a0064008802112fd0e46140839093b715942bd89ac93a7189c3bc474b82f2066c2f685b512660dfc1bd860508b609bc3a5932312fd0e960cd85ed0e920dfc1d2837a930734fc3ba8d3c92ff52aca09496f8bca06b4a9692e08e970dac59c85b68e871d0c9ef43a586d657e2142c321074a580485282b1055e) (ReplayFast.packedGroup 6 0x31748bd8338a1771bfc7d982b8952b096c3bf906d152a1dec86c8011041e542c36b90910c9a440482e90baa20344048a4cb0115ae1024564510180f6440286cc57f022e138431d92d30bae1dec3bf82450c0e43628a3c07b17c6104c61050d9841e43628a0c68d214144fe3cb89fca27b19dc8a0511f8a6214bc34684e30df1447654f86b314d9446e88d8af30ac22b8a88dc5750aca2b7a88cc71f266618fa88bca8f0479441e3468278a203433c2098be2a1cf03a4870c20f2a1543763558668a19f01ec0548c2085730ae48678abf08222b6a86cd1a904b600ac54a80550a5d43461b883652129433e20e8405159942ee226897ea1671c0418450b18cda1d1c1bc4deba14a0abc52f407180e200aa15fc2bf1bd509f615f827c9e030afc7804919857e2462850c2bf223925a615f8968a1330afc98e4957857e255a068c2bf2579005e00b80d091e723cc06847978f2e0342584cb0901a105ae15f816a966b2cd40684a47948e0342845d2b901a10e9615f83a4977b2ef406843e787ce03425d8cbb101a128f651e80d093cb2794068497f92fe03423a5c74b01a10a1614280d08dfb0afc37e4b6b96d60342844c2bf2935421e15f90cea10b0afc9d55073857e441a7cfcf9f01a141be87080d0937326e406846d3857e1b4a5b2cb6501a1076615f81d8a0bb0afc952465d8cba034250fca1f01a1416e15f92929def3bdc0684959857e256215bc2bf056d410e15f90dc92570afc4954945857e251207dc2bf01f540be15f9546a05b0afc83940ff857e03fa7fdc2bf2739286615f8a189f8f0afc8cb4fc5a36203427e0c2bf227d3ede15f926e9f5f0afc8ac4fab857e554a7d3d15701a13e8e15f92749a530afc6944f79857e4672535ca6b01a13db615f939e9ebf0afc9d64f59857e4eda79dc2bf26353cde15f92088dff0afc37f4f33857e4f92797c2bf26293cb615f93e29e270afc95844d9857e13621acc2bf06b1122615f84888de71bcc06842e585ca0342170c2e101a109be13780d085b30b6406842df85be0342171c2e301a10b7616e80d081e703cc06842db85b60342169c2d301a10b5e16b80d085ab0b5406842b185620342159c2b301a103ae07580d084ef0afc13b4279857e09e2186c2bf06190ad615f82b481fb0afc07e42f185e2034237ac6f501a109ce13980d084e309c406842e785ce034237cc2bf0df1039e07380d081db03b406842af855e0342770c1c52341306e57d807b18353ab603d827481e303c40684905920a1f249a649059cb62b623cdc79b120a2cac74cc0a915fd1f2621287c8920b2b643cdc07b14ce396c74c934d00f624143cd82749d334d3403d95a104e93a56a22802a9d0f06440154e678c8a0b0465a4deb829e433a2d9c37106e616da13ec5b304f9378e19083789b6f37ac1628fc09b3335fc6db82c51f8607347434d7f9a220b146b14d3f9a7e406a6b0cf251e26399a668d2b319a248ea5b0cb61052e0a8c7d74d3f858e3f2a69bc0ef1451307e871933097ab1b5c3344017802e35fa3cbc0170f2d2cd600b8b348fe3005c3f84bbd802e50c25d8c01722792ea600b9308967f005c59f497f802e25fa5bac017277d2db600b946296d7005ca394b49802e2d225b1c01716c5039600b80e49697005caf64b43802e452259ec0171685254600b895093c7005c4f14989802e26224dcc01713712c8e00b8bb09553005ca814a95802e2daa549c01724792a4600b9478951f005c8da4a8d802e5742545c017229526f600b89bc950f005cacf4a85802e4532541c01728f529ae00b93ee94bf005c59e4a53802e446a514c01723bd288600b908493db005c92d498d802e42c24c2c01722bd25f600b917c92f3005c8804975802e42224b7c017210d25b600b908a8cd3005c334402b802e00aa4b4c6552931255e3369514928317342ea81fc926f005c51049359e9a0b3480d48dda0360b446fa476d802e4c3a35fc33f1cf239c482d88f100a61afc3b681b911ba068a494cffb06be3d1246ec5d121b618b4a0d476d9ce223c400788dd25691afe73888dd0ba21d7c19f8b4b1ce223c402580cf002239e482d876d07d21e0c48c82f127c224a400786590ca24ad418990f30d7d24a619f86031ce223c402985d121b623740d149218846105456d48f1867e39c473c817311e2067a48cc6ff019d24361a983571ef1242655d8bcd0dce2f0a478c8dd1ce123be591807b14bd23ae5ea807b177923a625086be91c3005c2ea806d2236426401548dd83b64c921dac3b506ae0d4c7b648d9a9be30046098561183d235e89083a891ab005c2ec95ed0462213a1d9c8d514e60ecc55748d5877a0ec453748d1aa0a3a644ec47bf99b61efc64248cf85be42ca465c03305262382464c2d11b8d230e02294dc9173001478c485590aa260449a842511c9023e01380150046007445b9437011d215642a88d4915f01ec464485580f62152452c75304a5221e03d88d890ab1064485450b84be096c28592b701a10ba61748f3b01a11f7e55487c980f62ea2330c64d25fd194e4108829024a434cae6822688bf181496d445d802e097c42a445b893604549f341cf9ac23e9c14e8f36820b06d421d85dd13d902862f281ad08760ee43e481d680533cbc5244017802e0414014857f1242040422e863b110e02844be88e912321f7c9ea93cd0356))) (q (ReplayFast.packedGroup 6 0x210c4e085c70b820e3a4c3c09d10aa160c39d8aa50bba186493f898710c21ab483e9464a23b1c1c54f90b31102222442190d32c0a17d431b50b3a23a1c724e6c07b154e15ec094823f153210e45558b1b242e11347d9952910be493c15481010ff642ca47bd52921ee0aa44e646e1837201ec1238891154e45f454f423f963645ec080823f00f623dc4d087df1972486c7d9870105522a9c128857b07a22aac43f921704fe1b8211fc1c5089e08fc3098939085a4b44121807b11ee26843ef843524364db4553857b1e0e3b4c2a395f291ef07148fb8d0911ee454a8fbccb924361f7c0e2807b1a12454c8bd8fb3022e0524553909115461a7c2b2901319ba2cdc88e51ed8c3656728bed25710aa01eca9d934913422a8408b857f09c208f48fe92d323ee00aa5b0d17b07ba24e2333c66722f9255e03c8b60925724ac4ab510baae20b9a7c9d34105d124860978f92884310844904beb835e2faa863c56122150d161a290c6a3bf0104a3f4bd584be2f5222dc09108b50e961e983a49fcb3f9442a42e7a56e0b9a4e2c9c510a9476e9fc8854a3b30984394866896e7558c5b95073818241ca7e3c9c51f8d0bc6aab82f097fb1814a2e4adf97fa01ec56f4b0b80222c2a8e2c645058e338a8dfc1a106f92c2e00a8013161546d609492cca36301ec2138421175546a6573807b1809469603b802aa343363c1638d64a29732d41668ce2970b182c3048b85229537b66f68e39025a3fd28cecacf084a30128cbc06508b9034e77580d31c3910be2178eeaa2ef23548bb83e4a2fb26349ef51779f2634728acceeb1dde13e47744f45a2b2405246ac8d51e89457e6bc82cd1a8945661668f4aa2af370c1658eaa8c8f02a45394319a1821f4c18c831b0016191c156514d94a60ffa622cc450c29452e6858614a293338430a4be38b9a498a5eac69f17a92c8e5c88be315222c8a5e4cbc901522aba89fc9d90152269a88dcfa30a6500f6342803ca20b371c1658eb2908f049442f87dd108e50542dd9104a203043420d50e9a87a41ac0fd40a589420292873d3630ebd43660f38250a0df25e43c15059922a35540f583d49f2704b468848d5825e23527a2d2e31c793cee9bf905894770e5c51d4ef7a4ce0a847a24ee1a3720a3a737c03b21fe167c41b87b301c60c2e03d830b1831368687489b88a1f147c2874d378ba6165435589b8999324740a28d5497af15bc2b28da117ad27564ea8c130ad227624eac57b0aca27525fbc8d900f6446a5f1c73f0b612f5ea018565180d2b2657f94031819292e5948b250aca2caa518c94b13f1064e0c9802a9453434c5db49518b2218b444b8615290a2a8a479c5bb14622202246c44d0efa1232132d1cb13e900ce0198264885b2a6c03d8b96885710b403d842a91ab38f40958df28fe32f8c03d8ac88edb1a3437c424184821dfc3f8876d1e6e3cec69b8c5c8fe31dfc3bd824104b61db479b86d724923cec8bc820f18ba4ee42e8836d06ca1d7c3ce869f150d1db6120877f0fe2096c18691410eda253c836908512a219823f8c25b008e28a40ac814d04f21a344a7424181e21fc416982e1048209bc3bf825b11aa2a3c3b693cf1451235608790e684831fc417080f121be3bdc298815f02961dfc12047f181e2096c3f88211089a41bc46a88f30a6215fc0848c5d149634dc1378b4291e70b6c7d948d5889a1dac108825b00aa437c5a191131f66044c22e47f181e22354054870104b623cc176936d0dae0af436d80110042083c3f890d917ae2b6c56c89f50c3a2584567858322ee3af483b853102ca180456984c700f2159477088a1155d2f5e12d88d5015203c447982ed0dae0af4107801100421fc45fb90d90db62f5c9a68acd140610d41e184551052434c4c891d515ce185c75e4bd791aa02a407888f305da1b5c15e90d900324ddc13a88d50c3a096c05480f105da1b5c15e820f002200843f88bf70db64db43808961227e160c8bb8ebd0a62059c0b2869f0c0251d42638e6f10d63b84119882b186a3e3c800829908a923ce46a80a901e21c0410f86df2202091c94d88f317ae332486c879b1f262b6c30e91489f273e4c30e8961227f10245604f93a69a2b9c8c686b31f25440646a80a921b21b7c46a870104b6440489f514995b254cc567513f815227cc5658acd2a2218744328961110a2b0438d856522a22b12880c0a917ee44049a68adb140610d41e184551052434c4c8906115ce1e5c57e4bf7a27e2fda880c61d015251d44328409110a2b6438d89610aca484456750d994e62a042048a70a177408c80c8715203d34de8bd917920da175c19c863b02112cee38a9000887f10e421f8be2952b451c8a448d58efe23540878a950dfe45043b6c76d0276051c4a7476d8226096c69b8a2925a201544a7814b0ed92a5646a90d902124404525c0f1021e044c3bf877b04b63ecc84f90910d4a292c514802b151e05242cb85d9242614c2525c11304b6004c02a826f0eda052459d48d58efe4364084825b20da235430884e5048a2d0c0e290bb04de440419c8c5c91ab1dfc86c810904b6292c0078019038628845a191790c0e183483882b90386003c12d80f1152a452c4dc86a52a5e23549099334a29703c4176815f0a652a56007825b0d4e01d44dc88d5242614d2525c77f20da4364084825b152a00ac85d826f1496) (q (ReplayFast.packedGroup 6 0x1efc16986448a5b14b45528b99153e0b4463b4aa58b222bf420e8ad48a5b2ce42968a9f97320b44320cc630b3e31c2296c59100f642720c5ca9f20d614b4320818b15492ce6649821b18ed2a7e2e685d309aa1d3c0c58b390b9a174c26a87590b220d5411f8a9f17492ce62e685d309aa1d3c0c58b3917661b841aacc9919260d5467c4c9986ae0d846444bb38316175459c908319320932552c591190a31ac3df8ce706c2086c5524b398b9a174c3ac84d48c8316442cb94c70a5a174c2e6864109aa13447e082d305c209ae322826b143f12844a8cc651956328c63e80b104362ce2320c52d0942174c2e680472ade369c79984cf05a609ec0ae86450cd619041288c651956328c63e80b10436462a320c04704f6173404a8641219a19b2320cf330a5a369c83582d30c8a31946558ca309fe2542296c5d30b9a19042968e4f05be3ccc26a452da552511c2c88c8519c657943df8ce706c22eca1c1c3830a5a160c3048601143e14d45c5868d10ee1914368905c943f14b429183830b062e2c9d791c490f7191443bc2c518d50e0e43d818b0c12180443b85350b22165443d952b07060b6c32284ef12a316446328ca3196231f40588e6e90f70e0c304860110ee14d4170825b0b2a26e416d852d0b0612842e985d50b9a287c43d95930d76254426a487b8b22165c2ea85cd03420dc41ba81fd19a60f1a1c1c6090c0221dc29a825b0b2a26e429685830ba617341c190d90d7613521c1c52d0b0609440e586090c0221dc29a82e104b616544dc82db09de16441c1952b10f5326603d80a9184231462128ba690f7321466d8ce718d60d8410d94fc8707093c128825b0c1a18242c885970b9a287c1e986bb26461d7c0159527019208d46428cd518d6335c66c821b070521de27784a104b6165c2e985d50b9a01345de887b012a135443b95d32ad921de16c864505be0b942c885970ba617542e6931306ea0dac671908f0cee1b1464c887510ee43048538469000600d415683df18a13266af2913c90f70b6432282e50a5a160c27784a10b22165c2e985cd04a2212c4a88cab194631f462484d50cee00c4234914f10f644f43ba874f196125461288ca30b22165c0238cd30342329c63e867112a2326416f8c9a9933328c27786090c0214d463282db0c8a086c8d6452d8c12174c30085cd0a5a14bc26884cf1eda0b9250ec23f14392cf66328c9f18fa086c1aa86e092a32e2c64d400592a2001434690331935254659e895119312cf659e8005a48a00146554c99a53e19124d5c56f0af626aa64acb950e260b2c7a84b9585963d2a5c8c36728752146151885096db1c4c7e782c11ea10fb61f683eb22512cfe1908376967b32ac1668c9495e738dc71a87131c652a7625484a51c05276e54e89db0ad22bca597c00528412aae5ca8dba954f0daca1d4aa3a05640f414c8fa8954317ac3af490fa0ce243c5474a9f994631f42cf8cb0953b276c4d84a9b9db60b047594a999e063b2c14b8d3c95231dd47824a559d660b3478c49ef8baa174c2cb91a4939b173c2e880769343268416382cd1e7926867ed82c11ee9261e70482c51fb525461608c94908f1a3402882788f573e8c1f782668e6f52ec01542679f463eac13382b48dc308fc54e40f5825203d231fca5f236e00aa2adc55b20bd10062f287372a2102f630e83b901790e3e27692e705d10c261e18ea885df0ee48ae424b89ba156c21e810d108e089c98885c70a7908fe3ef8c99071e517c225807b0496268411f8a5502060bbc553824f06110e3e03d8aab0496268411f8a55153249dc092885f165e2a9a184c57b1e0e459470f424b8fbe01ec553807b155608fc177807b071e1004435882b0f562a6c20e83090896092c54c4309847e01ec52a838f080221ac415885f024a1b84550863f154a1eac54d94a9075e18643fd870112a20aa41848101021a2a8c83b8a9f12c229b24a8ccb900f603c411f8a5510aa4bd41fe82010c1a418c11188b3153206ac55189c313f626e4a4147ab87ae3422370c07b071e100443288850e022924555463f80f60e3c2008865110a1c04555863f14922a8231fc07b15560e3c11f840110be210c09287011972295431f8a9f12a208048318a9908122a6c4a482ef225627ba31fc85516461e5c208842c88032154830899123da2a9454f8aa115222e4459f438f80f608fc52a8855080204045538aab08122a6c20e945f153252dc092885f20c226448f6838e880301ec553807b047e0bbc52a8aab0c3a102454d945f153206d431f8aa10ade47b432d86e710be2184435886513de0494447882b110a17cc8aa94a90bfa0ebc200463f8c7e2a7c2f1951f2a022a8a31fc85520ea2c8c551952315490e3e5528a9f0f2e2a82125d1a714d908fe3ef807b047e2a6412589ef154e17941c78b870c7d0e3e2b7857b0aea1594550838f1341170622692d8849701ec553807b139a2684125856f0aea1594550838f953e4544551424b80f632e40dc89cd1342091c6d1885504962a8c370811711222184432823d23fa2a7c83e88850c0e1834308898521662db43808aa10aaa465424d817b167a44b4552424b80f627344d095a1085a18c40dc82471b4608fc54c843910aa1c1c88e85f1013a45848e183af02f6261c550861b04960e3c93f8aa50b224d0c8de87ab16950e3e26e885f1016) (ReplayFast.packedGroup 6 0x1304ab6837106ca57f42d286410c8a0ffc18a8cd50b3a035a18ac05f2bfa169432284c10c820154349825b15120024176ccd5190a31ac67286c91125092602f95fd00be062c17684c30c82437c1e98ce10b22017c519805509864d342e583150c82096c30685970baa1a5c88182db2a1600ac03480931a6e09243bf82448d2f337438a8ce28c83164451986090c021e8416f85328b973294653871519361e8465542ed80be1a4c2c88a330ba617542e6826309ae160c86f943f2ba6094463e8c4918ca086c54089b500fa280a0c5c7e30b22017c519825b0b2a062c17686408317017c5448e4f0b9a165c0c585950b961a5c19d8591267e2a9c4f08cd72602472c501469780be0c8486f45cb8316164402f85d52a4a0dac3f1933f21060bb42e587a105be2a22320c6bb1371172e66b9301142e28ac1db8a428b4b0b6416d8a888b3b01ec2e542edabfa017a0c5c05f05da57f4306860b0316339c66b8cd519c60d5c16d859c831717343d0818a85db017cafe86df05da182c02f860d0b4a33543f18a8905b219141ff85cb87be2f9a2d2c05f0b9a062e16f818a85db180436f805f0b2228cc30482ed05be0e0e75e831285db01ec02f85cd19aa035c0c5ca890ebd035e306860b05b219141ff806387be2b3202fc60d0c160e0c0c5833f00be0dc41ba836b00c6035c1768cd719b63354af2846b09fe31ac16c859d8c8a0ffc1ef8be7169e10ac1db8319102511ae607807b15e10c6e3ba8c6085db035c03182ed08d61912176c18b00be0dac176838101ae018c1388375067e0e0c6738cd519c61c8c1ef82e5063631ac40380b10ff2166e15686c10ded0bb606b80630b36191417682e519c5166e06b806308d70b6c67142ed8706062c02f837106d6018c06b846b05520bb42e985cd274e1354a15938e870f0e1c66a40c381862ab2235ccd50c16183415483ff070f0f7c1c3807b2bd22ab21c3d5e91771035e0c5806304e2017c1b5837506e201441c184a104b6183430585d505be0b4c170864507fe035c1c383a9043233dc6778c75197e0f7c1c28bbb168a1ebc14b84cb18bd0e1e2c885970ba6173435186dd26f20c4c9d384d102be49340d042198baa0ea410c83870eea16341358c6d08d6319a2c6cced197a11ae1ef8385177d0e1e681826b18ed0866637826b19e5035e2e985cd099e2a9426a40638b9a062c02f837106ea0dac3af86871f8d017e06b869100c64214031838300be31ac43b82d10c8a4ce4671405f80c6035c02f85cd0ba6134434883831716057c63282d10df632aa0c7c2c7058a31d2031c18b01ae0dcc2ea805f21060db419f860d0c16018c0c794230c8a0ffc66b8c8519aa313c98083df145a283c03d83b70c820d12031c18b01ae0dcc2ea805f21060e0c03182d305b6335c6428cdb19c631ac98084ff043627e2031c60d0316035c1b985d500be420c2e685d309a20db4305864507fe018c1708a1f02be0942031ccd7190a3354635930107be086c4f9405f8316035c1b9836d067e1834305805f1b4e335c6428cdb19aa00fc03182db05ca19141ff8c6b03130f7c10d87c080c7035c3488ffa80bf035c3488ffb0316035c1b9836d067e0e0c250805f0c8a0b4c0c78cd7190a336c66a8ce318d6086c01b84ff162629dc568883307861f140c4405f8942062c06b804706e60db4397833f0706096c306860b0b1a095c15483ff0b4a508c9c98cd7190a310c66d8cd519c631ec0b6803f08ae0f7c33b80b51bd21fdc40290a70f16096418f846b08d2018c02f83870e4a16742cd84f30b9608643e045a58c16183415483ff067e12844a7869718da31bc6208c6318e231d41ef803f0f8201ec10c8bdd12a213e427985a502b22c822d2c59100f62f8403c858d0b2e16945169321012a1edc01594870156432a34bc60d0c160aa41ff833f016220dc6458d0119e633b410d80370d8a0f7c1568abf14e21fdc1e18696906f183430582a907fe0cfc01d826b1962323c67b8cef105f0f7c3e0cabf14e20f0c1db81890c830c643e0426b807619dc27f89431625035e06b826b19cd035e06b83830ba6173472782df09aa053cafd426b81ae063c3df826b1c2e4712135c59105ca2a7c671418f87064cda06bc18b0942035c320826b189e31ac673833f0b2200bc6428cdb1ec6086c419883715aa20bc3e287b3158e40940c784050016557c03e8a7a84d70e0c2c8864115d617342e980d709aa1a1c1358d0318ee13fc37d8d0e84d719042e685d301ae134426a8383156e09ac34386fa956f507c2c88c75153f1dd457e807b183919062e685d301ae1354343838309422a7c32083830b9a174c06b84d50d0e13443df86fb04d714b4169826a953f1efc63b86fb0a5a2a7c5cc46fb8df60b84162864481af062c25080d71b4e2e943df859115aa2adc563840915f92ade6d3882f87ae164456a833f18d6339c6428cdb1ec600dc41788330fa61f141a8818f19aa0d941908cd707722ada5d2c0d71b4e31ac10d8c8481af0e0c2c88ba500f62ce46588775183a303c320859100f630743df80d70f5e05744ee4cb198ea086c6474ba5870616445d28aeb15fa326463a87af154a338a64ccbb309fe324e3ba8d0297671dd463b4ba58a5a12845cc8a9f0c820e0c5cc84a10a5a2a7c3ba8af10f5e1efc552c15d06252a7e6818c7700762c4c33b84ff1286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc1eb8321043231dc67c8b391a0613fc0e642198d8a164402f90c50eea19d421591a91026206c86087991bd21bc4058846318e1063e06c825b009a0b7c16386450f1a02ec0c78ffb13de04f4922418f81761e3416f804d04b6193c26c82bf13dd062e06c818b05be3edc32782c7212619120c5c0d90b22017c86280d70316549c01f418b8c02182429a8355047e1f7c29d8ba08313167c63b40d9807e164402f90c501b2549c5cc40d98b22165c031c05106d6069a01fc03f19de035c67b859100be431468086090c02062c29a85d500c619143c683a9197e0e1406c8cb129822ac206cc2d30b9a24aa031ccef01ae33dc63a859100be431468086090c0214d4306860b0ba60aa41ef83ff102e114c67e8cab1a8e49a43d7854f1a0e2fa45f6856117dd00fe0c580d9007e50f406b805f0fc61a8c8f5403f8f1a19140c7860b0c1a0ffc30486010b22017c862853501ae018c0c4803f18e106262c8805f218a06240d28c8b19da33cc01b882e834b1b1433b803b09fe44d45688ac30f66102492e41898b22017c862807b0436322c64383df102d018e0318691067e552206cc18901b21824300859100be43140c585350c1a182c0d282d30c8a0ffc124821918e231b45d983df28a5092602885910b2e0dd40d342198c16183416983ff0c8a175406b83a90c1218042c8805f218a14d410c82490b1a33ca124c03b09fe092210cc59100be431430486010a6a326418d8c93005e182c30682d307fe092432241a581b2175406b83a90c1218042c8805f218a062c29a81a505760c54789838505a2164402f90c518e22ecc5e88463179d062606c86090c02164402f90c5031614d42e6892b01ae0624a1e859100be4314306860b05a619141ff821908ce118c1248c6d17660f7c5f842498162074489a87a90f6643043cc8de9227a0f7c3ba8cf0831350f403c817b0baa0ea42c8805f218a31c46768d03197a33cc3f18775070a1ab42358bcf09fa20e206cc6090c02164402f90c5031614d406b860d0c160364031869120d63fecaac833f0c8a0ffc1248c71191633b467980370311092601f84ff0baa0ea41a18c8919d2086c1244343839a01ec10d8bc319020e1464341cd94ee2b441db8ab2807f16446378c6318da00fc1ef881700f61f0206cc6090c02164402f90c5031614d406b860d0c162f8c06c82d30c8a0ffc1a18c7118de318c6368c4507be0734429434383161824300859100be431429a80d900c61cbc306860b05a60ffc32280d70baa0ea41a18387191631540e68cf2870f0b4c32280d709fe09ac2c8838714ee2b445598083076e314a1c3c07b0c5206045e187cd16a50d0e3008be30c12164402f90c50a6a0d0c27f838393f201ec51c434399da315465e8cf307be0a5c50740d981ae2f8c2ea83a90c1a182c3048601034a0aec18a838501b20b4463181cd188903662c8805f218a27c45138a2501b231c218ac2d118dd0aee1688c6c834b0b44633418b834a0b7c026825b0c1a182c2cb85d30baa0ffc0c5878d0176193c0158ffb01fe01da0d2c2df1c9e035c2e681a51e261d7a131c5cd01ae393c3af41a5834a191472780d70b22017c862826317c60aec6808cf7191e33bc6858c5f094e07341ef8a2e85770b1c16f426385be508c1bd8f32834b0b7c026825b0f1a02ec15d8f2d0c9e3fec4f740d781ae0b7c84c8365009a09e432782b903171834305909307fd035e06b85910b2e1d4ca63859100be431406b818b0c1a182c2ca859700c614b4641833905a606920c5cf2f05c1035e2c8805f218a1834305837106ca0dcc03182e1213e19141ff80d7167201ec2c882c5081e31c4631859f17c1035e306859100be431430582a907fe16441628c7118c631dc636859f01ad018e300860d0b22017c862860b0c1214d429682d30c8a0ffc031818b19321dd459c8cf104930f7c561418b8b2232c46778b9901af0f7c56340638b22017c86280d700f6303c5f38f5500c5035e2c8805f218a5234566806387be33b202fc18b00be57f402f80d704c60dcc03185910492440caf3424984c6035c1b983650492018c2c8805f146613bc6738775190a338c6358cd5006e4b3c10d864501620f7c07182ed932e0d42131d0df00bd092602f805501ae16442cb8371034d035e02f85cd04921324608805f049213242c88a3304b657f42ca80d71372015496791030316437c34985cd04c61a9c2c982ed0c89098e02f818b01ae183496786450c16175413183ff07520e1a131c05f0492132486f85cd0b25092602f80d70b2228cc12d95fd0b2a26e428d85d30b9a1aec26b40d78316017cafe85911466092407880d700be1644131933f0316018c5f1943d2bcd098e02f95fd04921644519825b0b2e2ef4078818b04c6025406b424980be164451986090c02173475e8a890a66130c608818b0baa420c06b418b80be164451986090c021e84467838281af094464d406381ae1d3c02f95fd00be16440c5864100c6440c9a6869719c1018e06b805f0d2616542c8874d06ea1834519818b0c82549c30586090c0214cc16d864507fe32146358cd50436018a0c5c0d70b22017c5198583098614743a985d503160dd48418251193e31246538c6518fa0a8c1a1418b80be1d4c2cb912300be16445198583098614742ea908304a22cf206bc05f00aa1834305818b0492) (ReplayFast.packedGroup 6 0x3ff2046c4ef141e3c4c3488f0104f257f47fd800f04ee253c844874f27e60a2c9f8891b05723ecc43d81291afe36640464277941e1a4413c801104ee1d241b68f011e26427c3a786ff1eb2570462e87ae941f0b9c50782f090f7093c42347af90f61ebc9a6842716591ebe46e87af1bed21ee43d82d11d26086c5968d5718da107441c824f0e0e15fc57b4c6d95ae2b54557870714b6177456989730afe269a596d34d083a2b624b8cc21148625c459649b7936e2472634d2690a9d226626e889898cf42440674c658c9e3d72631ce17114d31861688e4098bf0b147e7487b85a24082367c76d213e1b34367887b0c290b1e6bc82c71ac525464a88d7898ab40541688df2989339041638e30988b30040548ace988701ec0548c12988317bc35d9136986b1384a904c31836e00aa611c2e70a460ba260fc44b138530463cc8aac90ef098443b4015802a21525a6cb4d00f629c2604c0f1062521e643c842a97e33d046ae8d3097df12742ec80730d552fb642a83d313892fa63888d8e97a31b8411f80a9174d2f3e99f95db267526160bc8984887f30d403d80a9087e2f225dfc76b18612eee2268b4297730ac45c58c5c97671a9c8f88c3d019d2b8e03d8ae281ff013407f4ba589424f0251dc36514752e767af82d8972b05d40b7837a97171a0c8ec4add80f62b7259ec15126b20bc20d4c047271e193413c4005973a06a4127800517162cf492288a6800b2e74afd81a9049e00143b5852b01722e525cec1a9049e2e745c58846973b2e7484f8b8b22ad2e765c58838835306a40dc844d1f5e45e25cad05b167b2e2c59e929f0ced06a65ca807b084e46c47bc81a917992e565b3807b084e27725b3c0d904a2269c4d88b6713362e544d1844b087a2e725cac1ad0bca0ee421d93b096cf01eca9489391f6643dc08089a305521c04413c439104e2e3a5a7c40916412d166a282cb1a212cde59b898c967b093c9f64b399a122c6c5134b2f80f60e9a491c1bb211a07ea377c3d3078d19de1278c3889ff00ec27f91350cee1b1437748179b5a205c7bf4315862a248a3dbcef70f6d248e6a68923292a3522491c2a112452ade6c78d8909fe344a552c5730ae22bfa017c0b1005e31a474b4a9fa45e4d22544ca8f27b5035e02180b701ad29f657f80a915b1216e01d885b2172036a51cc0391e7528be4f691d2945709349934a278312332c56d4a258caa198c37b853a943f4aec1364a17882a108c60e4a0f8d1227e636886f893b70cf419c82af04de00aa4c3c98705a20b1c6f249d59f62393417a8fda939f47eca85495792ae0f924dbcd3102b248c24d5d5c90c12480200fc01f1b2e40d42539038803f007c6ca84a9206d007e252801e934b40042518ffc932f0c9c0154995852a3e524c9cce319c21c3c67247af85a21eba4c0c2a11e9d25461688d1092870b1c7e449419a7e0b1c38a8fc892573f5c2cf8e88921736cc1628e30919f3f241628df290ef0df442a4853834616c460f48479b860b1476848399dde0b446e1483786d65322417cc091bdd16e631685b890370af483892be902f0a4c7dd48079a763d0438783851d6d1f8e5a68a1116ba53ac58247cd8ba6165486e43159a9a0a7c18a47c58276039c0768b428f83225c4d547b79b1a44446a447b387a20f1a3d7c70f1bf11e863d087150e263e023d0cf750e1e3dda3cccacb0af62afc21c87991052434c90b8acc8f332afc8d38a708f1f27d40548a3e840b0c6c61f80a90c8d06660cc8205260d06669ae8a5a832706640c947258526364237dca650ade23ba34bc0e121923a5a323c281155d19069b6883b127254fa038d095168601c45a541a99842308c2bd8c2102522b6c0548a69049e080c0da844512e206a45218559183918a64ed807b13a910868d884210dc117364288ef68b97031484d45a596b201ec53e459d96ce005a00ac261002a009c8df45938e92215439f874521f61274334458d8cfa19fc822458b80ea1e3a29dc25b04be0ba2296cad915a2157456944f9972a37ca26cc9dd084a269a235c9a7139e276406c913f29ae26da232c3cf0755103e14d8f288753344c1628d64870f0e1c7c382931ad50e1e15082951aa50e1615082951abd0d8e6af82951b510d561e98ed92ba50d0e14d8ea68637191c5ac431585320a8c6a042bf9e6a3dec14d8d4e857704a45c5426384c6321c1ae8cb684c70d2c1a48c7e831f01ec0c7424998d60b2c65a42199f261b5c36582e883b33f241ef8fe683a3242c03d8980831f1194590418b934a10244d34189881a109455f40d9932a01ec4c940d780ca00aa01fc05f01b200fc0a78363244d00fe06c803f02a62e2c16f403f81b20b7c0c480d71282036416f8063007e16449d78b2f17250626789826281b317542e685d300be16448628063007e1824300853515d6036406b858b000216142aa825b0b2a19b44f640d98f5e31c463a84f918e5018e18682e0807f00fc03182b905c1018e01f82e101b2004402681d900c600fc170859100be4314306860b0c8a0ffca9382c518e2062463140d9807e441c1704063807e211c170403f8b22165c01f806301b200fc06b859100be4314304860103160db40c785350a5a0b4c322821904921dd40e88c711916086c57887af1a8e328a0e8d1a9291a118c0e8424998ee2ce40d28d028433164402f90c506da)) (q (ReplayFast.packedGroup 6 0x21148e48bf916b10a9e57f95a10f1e05f48bd8bc9076608145f583bb0f9e0a9a18dc7f1038718740be81c3089a493c38080a714fa258418d41c381522afc053c1c3086601ec13a80a7038610cc03d817d0c761024562855f076518ee0e18a94814f070c053843302fa3ab431d9287152a01ec40084091585200630e86e70f8b54cc1d9463b8e0201ec2048a95159618742c2c961076515de4a782e708cb1a3437b435580f6102454a85751595070e053843300f605f422695a110020d548bc81ab0bae070c43d863b1856179c03d83b301060c241e18b71222a218ca88843915710f9e30e8962838711341aa91790386175c2ea92d920da20049278701014e5684a558c5d1f6608443b5843300f605f420e84190f8a25fc37092fd04de0ca41d983e70c7627b4232894d02be01844db80830d5a27fc5188a0088cb0bc434089b702b635521f3c26f21221a7c4db858502be143c1f343559002113492794ab18ba3ecc3b580a7086601ec7d78117022620ec9f0909110f61a7c20c86e122260ecc4ed8cc926be253469840a7886601ec0be80a706aa26c44d985e30aea4be442f87fb08ca3ecca94945f16ce0aa4080870107a20c1c13f887e88cb0d545a7843286ab029c22781c5086601ec0be88f708122c6c54a8acb079e11942bb953b10c221ac432907d232622144b985f312ba259c4cf8ac702024a9c09a817b00f20d524b9d617246627ca4b3c44f23ea561c3068ae526ed23de05388018866316c31bc419047d02f68848bb2814f10cc03d817d0812107420c86e10c6e200412880bd089a3ecca559529249e243c320826f07660c4c05395f6817b01ec3f889f3017a2ab2400c17d086618dc03d84190dc210244008c110fe120061e981b90be6087c0be844d2a52493c3cd94690af220042298cd7252233d2400ccd9252233ea31bc07b1362062c4d1861d089a3ecca94924f13660aa408087010c6e17d621c8800886710cc03d8b008abf1c1c2af896512c222042fa88432c0910ce21988f692c7545c1d948f782fa01ec566934d089a493c2ba89910e02219444288cd92ca0eca219c07b02fa10cc4668a03086a4d342ba85a5298523360dc85f300f62af421a929b089e0f441898b26886710cc0be934d0aea208ea61840d876e0eca0bec17d081a48b2177c2ef23111f8e21e90b6881b1f8c52e840d135223342bd817d00f6208c558843915ce485c42f84090ff62b0447b8fb28fc710344d488cd0af605f403d821f049e2b9c90b885f024a040c93b843d0306544c558807907f227da206c17d00f610343f195a114ba23344118ab1168e1b8426f8ae1104b04141d9482382fa10343f19185168e08fa3f1c17d00f6103457388cd13ee5444435882b171e106455895ef0dc114268d383b2881b05f403d87e315810a966f58c5683a7174c3048ca519f631a466e417d988a297456781d3178211140be41d38702074c1528a3682fb23344b3817d233e28da152cacf188a29744668967180a0a94225945f0ed64a24212810d173e2b7c1e78c5706421d044f685d121610a966228a5d159e2334a6b8bda83a723345678bc103a62ffc26f8b47173d074e0e98b9f13a230120e9d185054905f60be8125188a2b3c8e88a5c82fb217c60188cd159e187c83092850c7a2ffc4d488d9141e164426f862d139230145cf840d17b632e45b1410b835e0ee43118aff28e21074a5486e70bf617f41048821104620940928841111e4454a5b877903a6042c2cf817d0a121eb4aaf48cd95c630023f1c40915cd16961e183b287c71acc2bc94e8876729fc3f1807b0b4a23345088a6f08720f8c5288a6d13d60ecc2ee85e314f629d4540861d083a50144ce879714ee15bc8f686e70496219453c888512c50ece3f1807b0b4a29fc5088a6f08720f8c5288a6d13d617cc4dd8a710ed606d446689732a3e4ec44ce8a79075e0ecc11f8a8102f21074a3a885f10ca04944429155296e17f40808a7310321c24385877f08b6199c334883112fd29ce2f98a7f0fc601ec2d2907514ea137c2ba8a7b133e141ca808a7694db06d42f283b927610f8e3f18a1114de10e403d85a507c62a04536919b13d529b687b8fb3042211340dc85f32b4247d41898999198128461f187e300f628445408c5b14d928463f1807b0b4a294421e89bb14e22a0450889eb2256080420c926b047d28463f1807b137629c4540918514d926ee3f1807b18e11f8e3f18a11137629bc5398b5d084a2d048c2925093771f8c5088a7306362c1410185a50c3e23348aa844524fa04945ab885f0c7a47542f18b5114fe47b42bd8b530e7626ea3f1c7e316a60c6c5828a730b4a44bc8cf928910ca221453f94a516b91f8e5a68a730b4a0c6c5829289020241dc5a88a7f03962d742128b410fc63334af78a6e969b29cc18d8b050b4a2d549444a6d883229b21f1cb4d07c629cc638c409150131be77993c51cb931b6021804705e130be8678ada97ef2b4c2b48ad8914b22945c14b47a33a10648d44b2d9f4e52ba537ca6f00f62d1a57bcad101522bb2572c1bb21d52b760db819103f5283ea67856f0aea2b7243dc8d917ee01ec5728af50abe2bfa3d7c07b15e909e647e8a8d04f208448fa85f30372316c9c682050ed63ecc3c18999062632ec2ec4279842247d41e98c5b285210e42d2938d185d09de8008d71094e) (q (ReplayFast.packedGroup 6 0x3644ec818b1336063e94789ca800b062c127899b047e27644d38203000a272c26c89c70ab24b7c4eb4005847e269c0c5824f07a236941fc804504fe1f44a21817300d2063c002876b12fd09fe225818e847f01ec4d8818b049e266c1d3823f02fa2644435882b04fe268c21d850884ff01ec1e88da507f226d402284091642112ca009442847f01ec11f89a3037a17c403d83d11b4a0fe44da809b08122c848c2844b2ad63bd211fc07b047e2c8420489b4847f10ec0da83a700f61dac11389ad04fe08fc1d8845522ce4ec441482010bf2177486989d70f8218f213fc559104a275a0c5d13f00f626c41d3818b16422d9ca94876b089a3ecc0dc8101055209fc4d187830e0226642fa848e84ff0aa408083a728be1c044cc848f10be1fec183827f07a20eaa0c5c3d7227e01ec0c544919f66424487b418b831626d2247c99120c205f489289d6883f0d3433a877510f21bb21d3c20724390e96a33885c85072c9403d8a60849758645f3420983362782103c2070f3628043d7934d15fe29f4054951110d620ac2048e5b1596316c43e4207840e241420f8a01269a0f4c57f820915b2080c12591851576111493e842718361d243a5424b8f92082620f8a01120a0f4c103934d00f6082460d83a50e921d2c13a420980f62bfc9a6906110d620ac2048acb083e2804482918510f9081e482841f14020a0c508934d0c4e10c43bf83a715fe01ec481890709be306c83085dd10be218443181251082472451b8101049614fc83a817d0ad648fc83f84630e5e1ccc39886ef0d5a12ac2588491268a123c01885fb040e08245bf86e30a05137e57f83d30506284426f95cf2c0e25743a484750c06175c1e38b770a9a092c29f43a795b2080c3bf843114020a0c50883d315fe0e9c60d84df22ea573cb03895d0e9211d455d86030bae0f1c5bb91e90a9a0494a019610874f2b6457f8203086249f455d844b074d107e1418a11269a189c20f807b035a2bfc970885f024a42fc5658e5b087a088c100926b14da2aea20fc7c90c42306c9a68ad9084a1f7c3a184270ed6080c0d681cb0c6a087c1418a110c4e25ec3a485eb15fe09349fb85e5233e4a2442f886110c610c408091c9222a1e0c20f84f10ee21dd46548633107e14fc26d920113da05f41d982710ad63aa4498829f1d6d13c61418a110c4e25ec6578f250ee6521c31984f109e613dc29f8f1d1e2a37344f681570dd62cf434989c8883f17ac3a493fd29421a2c3409169083e42aa310cad9040618d49a68283142217845288aff10c222c43b886208f5f5044595453f8f5e3052141c4ef05062b6429f889d061514fe518853f12f62c8a44eca3105062b6453e8b2b0a7e2bfc4bd906110be04949a684250fbe22744aa4a3185061f265978ad8850701ec1418aff00f61f2453395a114021794108853f12f62c8c528934d15f62184435907d1056487c3ef926b10fb14f455d47c980f614fc4bd87c9159621f45918c1a90fb01ec3e48acb15fe14fc830885f024a21f455d897b120a227622583cf18ae49ac44e8073155121f603d81b5296e040483b8a6a8f9301ec43e87c915f521f629f84032c261f7a3e4caff00f614fc830885f024a5384080907725c914fe43e8abb15fe1f2403f807b14ce05f42f18a3114a2217c0928a5d159629bc57d853f14024614482453f835a14fc1d94a6f80f625ec23c8949173628044f681ad14d7543c57a4a5194a22bfa52ec7c908124d32518c87d15761f2403d945f050521f657f87c900fe01ec533817d0bc610ec0da887d0a791f2657f817d0bc601fc56c8b2b2a8a217c092895514622b6452e8be508964d3476b87c894bb0f5c5974a3180fe2cac5188101021a540460a4a51a8ea4d3251bc07b296e49cc55d945f159528c657f817d0bc601fc56c8b2b2a8a47cc42f81b5024a2aec939945f17c92846577807b181927de6aa83b293d70ca48a649d19afe129c9f849c9a5ee0eca4ddc6d1249240bc008802116610d0e69d82a1068526de1268c3893670bc412488028b5f16bc3a649a98bde569a4cec25d2872297c1e449738b22017c862496792ce3aec1b08e5892cf0d7c1ae8e6a91e71c1c01488f3149125360158a5314d60abc06448f7813a05f2468c57502f922ce14b8f9090f7134c0be4845958a01ec5ef483b838a226a29ecb0f0765089e21e810d0aca1c1c962822711664c442e385fb0a7918e6101861f258a08842df85c7252a18e2400c4930b0217c404e949d2c36134430086090c1a1a1454247cf8b02124c5a487b98bd202649074641918641ea31dc4e10ac7492c0be4433922a0eca1c4c6df129d0a9ea2a8a488387346c71084a71c4901fe05382a7185e01fc1eb817d152a29f42ba85e325f221944428863239218741d9953312ca157c373870103862bdc9439235227e122c1f142a7985e29f403f83d702fa04041538117227e0ecc54a954110d6464c58842a7820201fc6178a7d07ae05f443d81c3218e210c42f934b152909e68fa91c680ff029c03f8c2e8387310c569407f83861fc415381c3014e2b5c89f817d2a5204047d990f70e022bfc468827904a21e3c49c91530c82179c03f856327b250a40d58c430f72151c88a94ad1d8e0e240eb427995ae11342128279174d0c6e04083b2854f070c18d80a72b4205f43c78aff054e040408b8c13218e) (ReplayFast.packedGroup 6 0xbbc534843d0b02124c06c860909c2572457881ab23da15bc42f94ad024a513c2a942ef83c62b6c0538117112241dc0dc81c515e2124450140d995b6036453490f3014d036656d81e303a210f406c8abd05de0404088841b103a1f3c501817d297a544a20dc1e315b62bf4830885f024a5384a898acd1406112c50a42efa40215440be85752959036656d81e301b229b40928a03296e0bbc08094ad0aa10906580934d048205f4a9d885f10d604948c9807f14d215ec0f1927b141a49dc03c8a0307f22af2120d34d0af604a40f182410afa21ca120d34d15b62bc41208a030b4a280c8f6886b10562b6c22a841b0923196c55e441b9406078c56d87e5086a29a449c8acc848309045784311911a2b32120c5f1269a47b443591931056217c092857b15b6078c1208a6924ee49eca548abd00f20ebc92642418be2078c56d81d10372495c8a98acd086a115458d83af210207e4aa6809b1d0d078e1208adb03a2078c55e81bd062229a422780a707a20cb490d89bd0c161da465c8b37078d0cb6053827987a221fc353844f0fa217c4123850103ce0cb441d85950c1a27b413c86bd25e50cb60848491078a2a9c189821886232b6c21e821f03c62af412081d1269a2c04127822726a20c448c2945f12921b84384870b15fa20040be857518f2530a188c3b3159a087c1278b0115b64d340f18abd1636082c56d822726a210f4120917515fa1774830885f10c6219409291c9110a088c93985c702020c440be857512ca1acc25587012a02523206cc0d915b5078e5808b0315b6078c2bd832d26a20cbe6678e8d0a790cb656d82410252093c05381b928122bf430c92390765078e56d8439048200141238a69269a089c9a882ef03c6208c0be41e395b610e41c08241293a160424993a7076646340e983b703c63e82177cadb03a215d42b7817d15e21cec4128afc84832b6c5018241157a10e4580824d04a2029c103865b05de2bc42b2915126a10906332824d04a22d848bd81470292090437e8420848345ec08b93510226040422481c516020744a2f807f18ba3ecc380832f065a2dd420d8af1048211cc5b586bb09a5199612681c504a22c045668a0315b601fc22788ad26a22c0c198c4350aca169411f40e5808e006c010833101ca3b7c961943f0cca184c89d479f85963d222d1c5e10f3e168a203c407232258823d5c5f102f90d8e1b182be8f1f0b9c1b283fe8ee719a44ba89ea8e9752ac59a47478ae615a4574436986d21d3c33b47439f8638e417e8ff88cef0ecc319c7b710a2499c6bb43f38d421a7c2a9435994ae01ec58b416b8c6601ec4f4413f87a607fa07ec3cf1bc503ee17882e901f6457c05d8743210d03ee17880fb05d202ec02780fd0a3a05ac10383590e9e04fa1acc2e905e212246ab413f85e203ec17480bb009e03f428e8f4522960ae42938515241605ac103837907661d6449a8715130103ee09f82b905d20bc407d875906f20fa41f98d2881f701e49f5893501f6123a09fc07927d61d1c3a780fb8572452c17482f113ee4b5426980fb0a22160c29090732a5219da07dc2e905e202ecafd835901fa03ec09f88c527b626da3a3c17d094e1d3c49a4743829a30e200fc01f10f51bb6534842714b51bae451817c8dc718648f74025804a406a369d009094e404a35ac3d717211a7654985508c43182c31044d589aa05f2324cbd71b9518ce3c78a088c43184c36945f986e6290215bc7ab056d17d61788689076116863af856b8e8e0dd41d840d382ce034c002453f8eb62d2a27bc0e508a113ce178909705cd05860b089e70009136663193ec85f747f474a425986260c341d98ad901e209640be82fb0d662b5c38087070aea178c5698b8d15b6122c30e934b2a66218c36f91c91665096656c82590e021c1ca738ad284b30c3418980f115ae096456c88e515b613cc56984d90f2e2b52279c31311ca0006a73870920ee050c24985ef25e6000434f877b2bc21d3c35e866908e61cb40ba8a9289b317742b2927f10c2219483e88850e361b7c29884610eea168217dcad902fa2b5c4b082598c3a2b6a12bcad30aca2b5a05ac35f0d6900d618682df05a6379c12c84d91b6a00d468b804704f619349c584f2806b0b4c16f8de709b236d405a825921be380c22b825705c2383402d803505f637f41ef8de90fee1fe43c587c702da36e4a1e8e110eea0d3421542fb85be136417d8db489e70bd46ee44d984b2437c16f83130296050c70384d31a2e2a740be425985be0c4c12c8db5028e372212cc2df09b2377419f82d31bce095c1708e0d016a13cc6fe83df1bd21fdc3fc88050f8e10ac3ba8e11287a36e40b68259063e0e043249389050e345c02c80310f1513ce16f82fb89b237741698de705f61a7435382fd1c1d136616982df09b10bee6ff82fb05f2383c2e48db489e30bf46da44d99bce0bd46da82f309b1137e14b83b289b337fc9348dc8891f129c0be446b8be656ac2ec43b185e250b417342b385c214c213fc597169508fe8ae9188831f06b42f283c32761062e249817c82ff3cb440d82b32ac903664108508800b062c4cd800501b205fc03d89b116ce2c8421b95cb136905fe002846b134e276400280d90316266c11f817f138e57bc0c7423f934e27740c5899b13b2187c00280d9047e10944c789c7075e570211fc9a7000a)))) (q (q (ReplayFast.packedGroup 6 0x4bbca72807902020ecc189842f2366326cabf943881ab2994477807b0df6187c06680d5141203645f983b30bca24b445088f302fa01e488c82830bde48a206ac0d514ca01ec0be861f17e61f120d5c4251619035653286fb013a0354141870711de299403d91ed10be210c915848b10c2210430f81ab0d5a228c2308bf30ab506ae4a580d881ab23bc8f68865110a01eca4e86ad17e61c7a066c07b17920d6406681ad01aa0d6403d81b1144650a431c8bc50366217c092822524aa04040d589aa836724f483091ed178e1cec5e141b1a33e50a20d6c359285205f42f181b1020201ec31c8bc5035a06cc380950102fa0364315807b12121f120d9d42902fa264443288850aea23320d6c359019b0014066942881ab01ec1ac8ca108620364a14924f0c7203343808bc5000a06cc35680d5144644bc9448865020222145248bc320ee06b40be40d5819a001403d8639178a52740be85e30aea03520d9c70101b201ec49e942912962f0c0d985e30bba05f45918bc6836701eca1480d912962f0c31581b1020241dc46887648363187c8ea8865110a217c09280cd000a01ec06c8639178a24f410f9289044a288c2188ca1249e1c0438581b10aae15d42b7817d178617c404e849327865274a6884d10d5a11cc3429397166906c638080d58c3e475443288850eca1ab4a4e88cd02f9033603d80d9127624fc30f8203043e040c2bd9285084e2f2c45a87b52266217c43280cd01aa10c42218ca124f616fc0d981b10ff622143c4878b249e1fbc3fb87010eca1c6cb018e97060d18e62b28707021a18e213ac90504ea1e6c3cfcaff074e04a410f824f15b2156460d906110be04943cf8b2e84eb1e6c10f8aff00f624141d38129049e03642ac8c1b20c2217c09282750f3f461499e4785a2ee1da60b2800480bf3db402f817d0c1a182c66d8cdd094645223a3cd331dd604c46e146fd98c236ca369c21d025e3122332c8b31fe9175652990d50ee516967e984a30952359a252cfd91faa12946b5453d89a605f429e85a50da635d22d2c4a3095235ca29ec4d30a7a05f22b8c55d094e2d122aec79f1be1106e115841a8a7b404c6bb84a5201509f62f4827c8a6f09049e186488a13516c7cd84a328a23d22255c51b29950cbe269832f02f9124628e90ec891f261c72789a0888f26a43af441b845a08bc4b743bf8baa30ca1dac3b51e620a5c3ac8f60876b0a7414987591f410cbe1978223058a3f4a197ce07058a3f62191cac90aca1574605431195a215c456b43058ad215cc3a3807b180d092e6f882d1201909060be8a0f0ada2bb2111ce011a2a381c110c4d3091d08764a1901483c70c8c1938aac83a327343af41ad840e036430e8575035a258c55741ad8aea18749708865110a4a248cf83051199066693281ad043e06645ee912b294a08820c3c6b307650366053807b1842187c0f1817d0bc64754432888501b232e49a68575030e10c43c187011199061e053807b1842187c0f1817d0bc6475442f8843185e29a406c934d088e4d442ba8203024a45545e68bab03a2088c4b881ab0be60f4410e844b28be252460f8c1d13da061c424866d0e5e0ed210ec0d91671078e053807b01b22eac6178a691842074410e934d03c62f342258b38843b029c03d80d9175630bc5348c21043a290c9a383b2843b029c03d81d1184230bc53480d917564d340f18bcd19721e0c1e894430d4e029c03d81d1184230bc53480d917564d340f18bcd07a222a45138949277a0a2a0f1c2030c3e01ec10e844522aa5014521927d024a001460e885f0e7647b460740d9814e01ec1208bcd185e29a461080d91486467c22195ef17cd0366053807b04822f348c28be7037a03646178a69184245d460e906110be04940f1824b24e600149a881011355090606c80a700f630bc5348203184211148aa919f24fa04945218c1d10be066c29b8c0f23da4d320f1c07b24e2040c5f39289230a290a06cc0a700f6308430f817d0bc6475442f8125185e29a49a6857501b2078c5e682410862112c45a824b0202040c9a880050afe5312120c0a700f605f406c81e3179a30849a685750c3e178c8ea885f024a30bc53495ef17ce092c437927124e64d445218005020215fc1e69443186a534414541e3814e01ec610934d0aea178c6178f8b14d10366053807b184205f49a685750bc630bc5348c0f01b23e2c5e640d981b205f41d99175269a1acc053807b184215d430f85e323aa218c88a91c91486020c2f5874916e50366053807b184205f49a685750c3e178c8ea88632392218483e8c1d1eaa48fc526817b148606f41d986b30f0a12c2053cadb062229a406c9351269a0904002856903c62c04053832f1579029e0539223089e0714198c60d041e090c61d8120862303649a8934d15b6089c580424195b64d3406c9351160209041138a6884832c0456d934d01b24d440f18241157a4a6c49c8a0306622b32120cadb08722b6c05380d926a24d34580856503c60c44578858304810c4656d8b01269a0bbe8f6886b10561422120c7072a0d0366580934d15b6090400282ef14d210f406c817d132215d4a61885f10c621ac4328125239220ac44283110a7a2af2188cadb087a0c4450190bf239e0efc566820124d61b82188cadb03c60fe403c83b312ca1acc380956328be0c4206ccadb03c6) (q (ReplayFast.packedGroup 6 0x1c044b24193826e00048ba8198826f00040cc81bd03da187c0d3817d0bc6475443191c901aa17cc09b90fb0916064c85181fb049e01e41d9884d040d064e0868001033206f409b90fb093632e40f6937d03262ce4210844b13c904de0cc800103da17cc06a8229277a2ce42258137288508a62f981bd214607ec12793a90122056404b813722164d94a2183e9167107b60cc83d10001069e000819907a204340008199037a17c444d85972812124c06a88a90452069c0f6959b00a657841274229833200049c19185037a4df4086940901aa01ec454879f02f615240008199037a17c4086889b0b2a165c06c9061109221943978775110a1ecc35686bd1cc227b43fa80048333000411480d90002043403d824104ce44bc8cf9289084a21c442f88650862110c0808b97000a0e9c0928885079e0664270857f0a9e173c2eb85d31de9099e8e58241800257bc120842514390906000945f0e02112c30f810d00f644bc944842510ca04043ef8885054e2e8483b858502f9043608680d90482104c4224241821a01ec00080d92bde10945d1407f907601fa112c5d32375073e0e2807f089e124c2f7889b0afa1604ac283bf2596486a06ac0d901aa000462d80a9152906ae1d583ad079a0cea086c1cf000201ec0868251049e366c03f844f0be206ac1e6917f0a020dbc3af8279137906ae0e7810d049e000403f807b1b36094465c8279243504360e78005000203643158225035608a49128639021908a606c842500f62a54af78ba6844b073c29c8001038a01fc2278331244506ae06c800100f606aa0e7c001040e06cc31c81ce83af104c58e41cf815201ec06c81ab88262c74af781aa836706b43f8807b00020364af78c508303073c0c08d51052e3d9a0c0c2910e4903362c5828a8003000413a80cc821b1dac59740d5884a2f42066c0cd00023a62066c0011402000457f8001074e000403d8871165502763ba80d880030274000807f0bde02a4066807b16b208141898a952a523ecc87b938d133232ec2ec82312365027600080a900f6366c04e824723ae2a343f8840b17a10276066800101aa01fc2f780a900f6366c51f81af013a16445ac820528720eec08687970c5a2c8c237830d04fa099c795410d81b202a46de870700f62bdc32488eb08261c6c3f8888118ba202c4218317138217141c8409d8002033406a807f013a160c00080a900f628fc60c81811b7a1c1c03f85ef021a2064143943926523242086c00100f602a4102810d228d06b620980d8821b43dc475862f0cc24d3c65f9456813b0004054807b147e30640c08625019a06bc06a8dbd0e0e01fc0868b59040a0eec0d681b3274e01fc35d809c836717bcae284cf00f211842d141ad80f608140548a3f1832060403f828d092a02760d9809d035906ce9218c5d152906b67408e851cfe1c541e28e82821b035403f8099001e01fc620828f002602a403d8a3f183206046de8b59040a0eec08680531096014426981ad03630f1463341ad8eb2073a086c5ef1d0a39fc73e83c506461d6458540d580fe17bc054807b1b36045c2c0849321e641d44d5860316b2081440c81b90d8e190451f8099118630641dd818122d602763ac8e7c8003033403d8001088a035404e861f280a333431c919f2af200140be91d1024a217c8f6863d2a8a0e0c6038aeb11da155c29b85db092616443dc85d9286a30c204ec0cd0002080c03d81b5088a0354605944b1b7a2e24002810d02ca2e9c06c807b187e2d644bb8445036a080c2f7809d147e09348e8939107761f6c60c880d222a16442de81d7287201e4760875922d502762f793c3013a52741e98427274e2b7422d802b0e9e2d920b2c42501b1043606a88eb00f62d6400080cd02fa0904359871f25ae220206ac07b019a000422284ef02ca0c2cabc897701b206d48e887dd084a1ff44428ba7035a0f4c0d8810d02fa03542bf94d116b20a1c35981b30e021c24385877f0e3226343ba8a04836715fc270912729fe044454a8179130a4c0c34e410d888a04341d9828103650436080810d20ee36f20d9d5612b761c04a738dbc83630334000807b088a13bc0b2830b2af203642128ba7035a0f4c12781b12a9a2d641898287236506c6002810323a21f743dd817d16220eca0d6d57900f628fc9c883b282cb0364315844500f605943a48855035a5014666919f000a05f4209873b164628b20d6c74900f631420b2c62d0b2211140da820300f616c4936817d08f633344bb80d502ca28fc1148a95000a1dac5b1416580f60364ac08c5081ab05f4101807b1b7a2364946400181aa2994066807b035a0ecc14081b302ca2824376800082cb01ec0d7882d26ae05ec0c08b0d2bb6298a000c0f101b201ec48b8a650be605949c68413084a2c74586817900023e446ec85751496086c0be8a931cf6124c4614001922e051c0008ec682cb03c42f980d909de01ec48b8a650826109458e8b0d2b020f4c185822502ca0a0c0bd821b17c650e40d84283a0c2219444285dd122e2124371872f133e11843af93df149657842988c6507e61a04334422582f2024404b898509ca25320d9c57f0b060a0c2af817c8363245c6ed80018aea292c000817c835b299412780050af601ec30f80cd07660c4c93091b31936430c50440d594ca033447791ed10d6464c06a8005049e) (ReplayFast.packedGroup 6 0x1ba426c407b8fe206b40008abf043e030c03d80a9020e093c1fc41078be603640008abf043e030c46f82090916174c083807f1089082622781bd2b0a176490d860d065a4772083c07b0ace041c10494b520c2217c42185410e0e029a104c001157e087c06180a904121602054c3cd00f60f442bf94b522ea10b4054824f148902a61e6857f296a45d406c80a9157e160620c842c8aff0f340de807911be01ec2ee80d903e251d443591930afe029c2bd81350202113c121832d2b0d15fe03d80d90bba51d44359193034e01e494080a6879b0f3406144b18bc641fc231872f09621ab43d9457da11a1764051836e8ab707bc1e3830b23051526519885721d914e60c583ad0aa5063e0c783b2879b087c0f8407b800201ec55f821f01862ce41048ac701b2000455f87f1043e030c59c83cd00f617cc1fc8501048e05ec83081a71092219439788850f661ab43ba861d00022afc0538227133e4f7438c88450aae1f54380863a8a6f0d4c7fa42098bda0822280c5f323c512be35980a6887715d4053407b967201ec0f8c001157d078e08782fa80f7024404b88df087600acadc88df012e024421d802b0322087c06183cd00f6078c1bb837b0d22165c0de87f109a605640ad81f111ae0ecc05385750d6623a4809443b843e030c1e681bd0fe20ecc269843b02b2056c0f381f1014e15d43598cdd20261e743ec443b89a60ecc3f8821f018610ec03d916f158e418443191c90c32178c03c850102ba029c2ba86b312c212bc8e687010916154c4224501879a06f426985e30122025c03c8c9b0572039c0b385f32b26155c2ec817b2152122c39784af0d5a439a21dc143028a04445ec8844886f1a3c23a42ef840e176210fc7f1086e087c0d68b390fe201ec1778ac7087620940d3443b91be029c1e985f30fe2091c0dc81fd2b720ecc04b84d31312157c422421f843e1fc2177c7f105de087c0d642ef8fe22ce428081a70876560405382ef03651406123855889b303c4298443780f61e621dcc20308e10e9e0c58552843f0ee406c95972a21082e0f6818b02f904a60be88f908dd029e05983a7014e087c3cd8a0102d2082c0948fb321ee24e496c82a90e022aec0808826825304a4059427588120362105c0a701661134094cead01b1040e0c5854e814f02cc57f87af00f6029c0818acb041610dc895812882072bfc3d7807b014e0e9c081843d1cb6194caf7845515760ee4094c2751401028e09480a289af04a491044818252120204fc129013d09460948586824304a4090408582520212127c129049d05a60948250800b05a4002416382c600120b3c16700090fce1f98004875b0eb4002409981320012049c0930009134e47b800481e303c400240ef81de0012268c57f000905260a4800482ab0554002415f82be00120a9c153000904ee09d80048297052c002415782ae001209ec13d0009051e0a3800482b305640024145828a00120adc15b000905760ae8004829f053c002415182a20012089c1130009045608a8004822f045c002410f821e0012073c0e7000903b6076800481d303a4002414d829a0012048c0910009091e1238004812f025c0024111822200120a0c1410009050e0a18004876b0ed450544cf84be276a086c10d0c511336690887a868701e41a144cb84be26ea152d4ab054913261088bba85932ee47d9402f859200ba263c6df128113164ab831489871ab42e644c185921a5a25fc601170912f63b787868977177437144b98c0a188225bc4d9108d10fe21f8ca0896b097c51744b38c36156a250c25f121d125ea5589368923013c24844959966289a249c6730b19062620c8188890f1a1ca1f448384b621da051c4a101451206250858888ef128424044758942121a239c4a1090505f626b817c88e3133c0be446f89a205f2233c47502f9116e2be817c88b313040be442f898605f2212c46f02f9102e239817c87e7160c0be43ad8b0205f21d5c4c502f9026604c817c872312ec0be436f896e05f219dc4b502f90cc6259817c864b11c40be432388ee05f2189c6bb02f90c2e25e817c860f13340be42a78d7a05f2141c4b902f909f6264817c84f3132c0be4267897e05f2120c4c702f9024e049817c812b02540be409b813605f2114c5e902f9081e24b817c840712540be41ed8bde05f20ebc8550cd1071e5e1807b15650706511807b13e106ce5ee807b158506b6516807b13e5069e52c8b1c83332f1403d8ab48327230403d88b682cb221c49e4137915e245a086c325184903460688b0881ab45a44b540b395b2000603d80d5016600040b28b0c81fb27b4a2f400180020f3c06c807b01aa02cc0eb8001021a071c05980d501fa298c3a4832106f60674541410d8166035407e8a630b22036403d80010bd6075c1908b6881fb036403d80d501662ca4086816b00021664458872f08260f3c58e832101fa0dec99480511505043606a807b0002461405981ad163902ce0d9861f00020664101863500f603640d3817d0bc6475442f8865110a04dc8c28193021a05ec209907912a62f8415c858f0dc6212491f867b08ce1cbc3ba87710e621e7c3d9883f0aea1ab40598e610e2e037c3d88458821b04dc0008199037a07b49be861f034e05f42f191d510ca221408680d500f617cc3cf95932ba615d412780970282056c1d981c11662))) (q (ReplayFast.packedGroup 6 0x9ac474869f0d463c6c0e9c2f71d8d00f601e8bce834b034c1d982e11e320b7c6e380691db60694787826b0d66000427f41a581a600bc1d982e11e32088477f82991d8e4de40e98f1a805f034c16f8dc71a720954711802f1dfe069478b82a30765069641a84df1d8d00be69c80d305c23c6416f8dc700d23b6c1108f0f0a6203fc13584871cc60ecc10d8081034a0f5c017422181a601a476d82e11e321b1416f8dc700aa1a4c86f943f06ca398c4498ef881ff3c5c69c82211e1d01a607f8227220a01a416b80d2865b00042144069844e3acc07f80691a72371c12a8e2307660c6614982a11d8e20d478b430391963b1a12ac1010256058a034c0a7044e03fc1788f191b8e3acc01c91052272050c71180690fd21ec4aad86e701b101a61138eb30cf203fc6e38039220a09b442c833f06920d4c7318ef91dfe01140344227844e0b4c069422781fe232484f8f1881ff03fc06941dd80022b4207fc1dd05aa4d6c07f8a5483bb388c069929f05aa443452a8f1b0f1a0c0c763416d80021b82069c3b3006300c401b80d307ee077403c84071c2e05b46634031806e034c1fb81dd073a12dc018865d02db3bbc1b9832c80630c6403d80d3006e0fdc0ee84871cba00c41138ebf00ba09541ce8ed1096e385c3ae8dc30162086c1a38ee317fa0d2c0b686e104de0dcc77990ef06a212ac4048ee908ae1e4a1a3c03701a60fdc0ee84871cba0d943aa86e106c23bca18cc39d1da2077406983f707ae0c6496e41dd81a6089c75f82971dc9034e1ce80371a66034c174894f0d0e077472383b900ce326c3ec41dd868e00dc3a781dc868f034c77741dd806e34cc1ce80d305d21a1c05381dd0d3e23a413e839b096e197419f82271d7e3b447728ef31dd2456436286750eea277c3788e5d10ea0dac3e992dd068e3b8a0eeceeb198a3bc2069c0d31c2e0f32069c0370d0234cc1ce82e7008e326c21680d3010a23a405185f300ce4ab2069c39d1da2089c75f8c9b006e0b9cab7833f008e142c3408307061609f413c8ee901a6019404f82f71de21a7c365898d0cd23bcc39085d90f22077472e442d9b860e7417380370d0234cc26c8279085a3baa26cc39d1da2089c75f803711d21a7c3ff442d873a3b4405880372ade12dc13e8ee909f600ec06f87ad0f52429c86084690c8619ec1568ef306da4b7220fd45f00f50e761ce8d33044e3afc14b839b1dc9101e3a3800487ef0fdc1498eaa87ef089c75f439d873a0f3601b8759079a3b921eec0bb01ed0f361138ebf05223aaa1cec3b919360e721dcc757006d0e7601b956f008e089c1ce83370772203c1b59364877300dc023956f07361a1c1ce833703f23db44748659255a42340ee84cf07990e7601b8b9d008e1a1c13c80d3232e0ee40b7839c877300dcab7839b008e2e7413c80d3232e0ee40ba83cd8e9e0dea1dcc0370d0e0e763ec803683f306440db81f887371d6401b4337a11a0292184ca911e05089e01b81a91936494a0d4c0370d463aac0d48ee5053a4e2c69941a9993600dc35193a705161d74493418d82e607ac1b3931e80d305cc98c403786123bb403488691d7e0a547558edf1de6011c11384b71da206a470b868d285e370ca1f833f06ca02c472e8ee325ba05b401b821b06a220243d8879501c606342778599011631ba0d4c2951d563b7c0d48ef286330d9403d833707b60e5477342279dbe3bcc84f81a9813a3bba034c30906323b8c0d4839b04123b9c1ec807b044e4bdc034937728bd089e84f93af1dde089c0b08edf065b027477942278b92089a0d4c3191dc60c249c4828710324e3497b8161001e3bc40d48e17275e557477788c725ba3bcc361841e86330c241cb8a3b27124bda0d4c28d035257f497486ea86131e9c1ce8eed1dca0a8c6998047065a01a41848e170d1a50bc6e18ffb067e0b6c9c48ed10162011c1c090e7189650f477192dd1cba0c643d4955e873b3bb43f98ee4865b1e9c0238069013e028c3d58c9b06590e26204807a865b4e240de8e5e86133bb477282a31a660a6475f806926ee089e46380a6843f355c05342099da607c61fb807a83a71c3c05341b3872e0e6c1ce95852b1630b43068c9d07f60f6403d41ad83160eb423741a78ade029a0c7c3130771030e4f6854c80f701ec3f881f101860ecc0538083132215d4359886323924454ab183088187029c0f8821f01861fc403d81cb035a063c0d381c503a621142b287072a9e1c7422786ad036607b410441b3814e1fc40e988450aca1c1c0f8954f0e361b7c03d918910be210c0c781a7043e030c22781c5035a237c2458207138215040d98101048a41b415c8bbd23f508262ec817d077e0f7465241d383e2087c061818f034e071403d81cb0316074c21881ed0bb218341df8b1f02d2045a0e9c18b031e069c0d680a70fe2074c0f681f1043e030c0e285d883a718240e9854f0af6045a0c7c1f100f61fc421e818e835b029c0f887f100f6155c8c4885f024a06b40d387e3044e0eb442241ad8aae1fc403d918910ca221405381f1043e030c0e581ad020207142ab844f2b0e090c122870102d2057c0aa820f0e36206c1c441ad80f607c410f80c3039606b442283ad02d2071422795f10a8e090a0d6c1f10fe201ec2ab918910be210c05385e50e0e4aac2a081b30b8e0fcc20383b2820f138408140a98dbe) (q (ReplayFast.packedGroup 6 0x3721a2c00106890b0e00082c2859f000416745c58002479a2dfc00111e916f600088e481b7000406d40e38002038a070c00101c116c60008ad28b5f000457c45a7800227fa2d1c001155d16360008ad48b1700044fa4589800223fa2c3c00111cd161600088e28b07000447d45818002296a2bfc68b0df115967f383d91ffd13fe3a7831489bf01b408e427f84fe00aa1e6c001014e159429884df21be1b841d983cd09fe15fc1dc86b3040607b40be913902b2259a2bfc4ff079a0ecc2b2853121be137c32c864d10aa55243a685a70c5a11ec212853309ca26742bf908d01460cdc01581590ea6552a2bfc753062913fe2b285310cb219342d780010aca14c4029956b0c9a26a427f83cd07661b8486f80a70ebe15fc2c085d922421a945f8458183d6214a2bfc85514be15fa1e6c0010dc2159429890df0c9a215418983cd09fe014c5d289a92ad64ab452f88f10aff077c1ea43cd80021a8437085650a62437c32c864d0afe14cc27285670e9a1d5423d90fb079a2e0a2bfc6590c9a18b43a685678eb239c22b2c4210002029c32680f101e609ec37080d9076630242b2869f0d4e24542b387532175159e3ba835f1e9d159600080d90dc2029c10f83130d4210642bc912729f22b4a2a0c1ed08e113fe298802109ca4bb488744df8a62437c17844d99b1604ac72244b78af212ae0b48002891b1d4c5c1448780021b84ab5826288af12345a1442d8f5617b423a4427884e1d6473c8cc31d1510a60b480d2884f407c1a68fe8884744e44a7441584065612209d13905e10f3642a817514be4d4a1dcce751d420d747bf41df837a077c35f435181360d421cec5d703c205f21cdd3b5150d0da65d4810686a30254015434787a6065c1378f9f06d20dfa09fc1bb012204fa18cc3d32b7200ac0cb809703e90bbe0dd82ee860b1934614429183d205a2097d139025d09a66d787151b5504be0538319052204bc1348d7b0e2235e494f82fd1ac50a4605383190522390c63d87111c824a7c3408e3105ee0f2c8c342918632029c14887110e2638fc1a88e5085230c640538e530e2a390c1a88e5484d30c642ab80a70af20e9c2b98347052244e4778821f203a4a7c182900f1c2e3d445b68269052a0a7c7cb892f0e850d2e2ea82b8860b029c2948304852344e405385790ae60e6c021834b017603d413e900f05b23d4413493871f2e0a443ac8ff8869733947e782e924a60d2a1cdd29f06a23f3c9c3834b85ea3e5a1a3c3190aae029c388871306960d1a1a8c2bb05c50d2e94f913906960bf47e5434ba53e4e1c5e94347a272087c9c388bc8633029c18c812d068e1c44389834b227237da1a5d1391bea31ac34083cb117d0d1e09691391bf10c6618c91391c850c660538711063244e47204319814e1c4c2ab8579068e0c642b991391c7e31ec34083cb1c5e0d2c4fc890a869709f471d834b1c52427c17b8e30869709a414887591bd90d1e2ab913911a90c6618c913912410c6689c8d1c860701ec6c08c5907be185436d8d68853b080c0be4299853210742118ba28533305c20a8bae84d7013407a42618a36121212ac8a7091220e2113ceb91e420a5476642218ba2175c238421b92ce05cc95041d38d3e23a20d2c00115ad05de140942881ff134c1fc40df91d21a8434f912680d3109c20e8ad6800701a40018efe80d3037c1d98069005e3acc76d829f05223c5c7639379106a03fc78d400381be0ecc053800300d200bc76d87590eb63c5c91886b326f2063c78d90ad01ff0bf471140df876600bc759800300d23b6c69c80ff05260c6414e8ec71c463bfc17c93a11e0d00ce03481d31db5000e01780690066000c045c2e90a520b9a001c02f1d6600cc04585291b8e00e40348edb016213bc0018a9b2272037c3d690af016a1d3c78e408b80d200bc54d8c09019d00ce001868500d200bc54d8eb3194a4cec69c803305d2033c78c804f090a0f2c89c83028067000c99d8d3904421a14034802f15363acc76d80d305c6371c05882551c460c6441a80331d8e1f8417b90c11e36166c1ed94ac8007034c0178eb31e2e19cc0348a9b1db6029c0c38003019e371c34580b1007205dc110826d0fd21ec40d290ed255e022c00780111cc634e4aaf82551c46082c09041a580d200bc0678dc71e2e01a476d802f153602c47598673007209b43f090c10b360f5c3f5881f014e4d3c06c8b39152a3c6c20984090ab21a6417e93a304ca244435c41778006371c0178069019e3c5c05381871d6619cc76d8ca509de102c0f681a502ee1dfc3be8f1b1006086c529825d03a5086e0178eb3007201a476d80b1153601ec06c8495082656d4136417780d23b6c783849707b601ea001cf17014e061c034802f1536329402782e31e321c3c78d800301d6149c28a81ed0ef61dfc30a820902ee098401581a5840e42340be400380d200bc54d82e31e32029c78b870f1e36086c02790ed044252b4034802f15363acc76d83db00061dd40d28f1c844300bc759835f06ba3c7436a8e62800710ac40a8813215e43040019480843701a40178a9b1d663b6c3478f1d0eea0d7c3bf8f0707b610ac40a8813215e430405a8003800637a20d2c74902d900be0348edb01a600bc45c82c51b4e371c72780ff0a52507a017c0d300d23b6c16f82e11b8e3c6401781a51e2e1a1cab7803d1e1e) (ReplayFast.packedGroup 6 0x47ec88b439d836e03c412d805503c61a4c0fe943d03b200ac089911709fa576c23a41fd87260154349897304b607f4a1f90d11352576c01585d908ea081a1c9c05512e60e4a0fec0550d26111a0fcc94f10ce2d6c28c862d000a4cfc10f41e38032078a0ecd43d06da42520dbd13901a601ac0b4409d836e3c2c04e8f0c836f114c1ed8c970b1506463af833b0bb102fe10483651df901ae12d8055017e07f404a84d30d2610b44b9806b177a06dc2be406b80aa02fc0fe84d30d2610b44b9806b037215f2035c0bf03fa09f4269824f0dde02fc0fe84d3032210bc01e807b1dbe0db403584e50a66427c17081f903b10dce80d8775203d02fe05f81fd0d260154216825b0c820dcca1e872715ba07d40fd81bb03722ef412783f321fa0e7418989b88c8302fc0fe869304b60f4c1e3831312f112eeaea84ba817f1a4c02a842d04b602fc07882df07a62b743208bbc817f07f421281910d260154216803d12e611841e982ef017d12ee06c807b152a102425d858c817f01ec12d8add0056139430a80bf041e13f412781f502c205ec170853301b22a542ab84092382163227ec3f30ed20b848fd41fd8d260154ac0847483231a4c02a862d08ea14942938519007a06440fe84d309fa16964a780c10f0913f606c807b094b102412c41fd81b201ec0fc9139129e030420481070c3238f20fcc1fd014d06460c883d30d260154316847509a610b44b9825b15ba12920c8c69300aa18b423a842d007a25cc12d83d303f20644252c2ef005507f62bd8a9483f31a4c02a862d0a4a1464216806b049e06e40fd933f03f241c4aac821e83f31494293842280d71a4c02a842d03f207f201ec06b09fa096c02a817912e61dac2d2802b0d2610b401e84a504b601540158693085a25cc84646418d2601542168973094b1294177463d8af21acc80945a5842a03ac1578803129d07f63498055085a096c01581bb03fa0d4423a845d22d907f60fb943f03f913f60358429007913660b48030894b029c1d980550d2611d42bc808107ca146c6bc87492a720362035d139007b01ac01e449d8282034a037c065014900f63b580550d2625cc12d83b3007a146c1f985190a1a134425280a708ea18541088a5301b201bc12687491306020c2d382cf0c3a258222ed55d287e43c2037c0550d2610b40dd85b503360dcc0fd403d81e201bc01e876880df03c43b580550d26096c17082d3007a47ec1fe83ff09fa058c190806f0c5a11d4103845d089a093222ec0550d2625cc22e406fa3f60ffc190832904b6015427e869312e6278c24e806f08bb10b4aba406f82c63ecc126406b80aa1a4c4b9825b00d610b403787ed14a501be3b5803d00de13640a381790d26015421680f112e6200c4a787ed08b91366078800505c20b4c8fd83ff06ca0dac0fa406f82f21a4c02a842d04b60fcc28c814908ea23840cd81f680d70ecc035814b029200c2035c03d01e201ac10891fb05c21692035c03d01e21dac035811300de136416985a5849a001226cc97310060ecc053894f07fa0ffc0a3836506da1362035d26b12e61dac40183b3007a03c4053805504b601ac4a783fd229a051c1b2836d050e136654c802f0e2203643bf88ba80d703c4169845d000a1a6c889403d876600f40a18141006100f64b9876b01e2129426c8803007a0154349825b00d613f4aac82af043e00ac3bf911289fb4534a85899680d70154349809300ce01ac87d847489b303c402a825b0422294c8fd809105c209340b344a582b60574069444b89a245cc2708d5b14a510ae2bd85691b790eaea9c8d788753146c4a742f98f560932168c44b00f50b3605d80f485831b9c053426d8f5a1ea485790c124b209b2071cd6f2272038a154c7ed023904b6252887a81c735bc0718d8b02be34d2071c12d1aca0aa416b8d8f05a6029c38887151b22038c6c642a99ade0b0468982a9025a35940ab910d014e362c6c887111b1e0b2e3689042858304b46b282cb05a2352484f8d8e855336340968d651ade44346c88157014e1c4c6c5412d855204b48d083a9058235bc6a481571c9e45040538d8b1b1a1c4c6c8412d9ade04b46c6874f059a363c04e8d92825b0b346c780a70e2a362c0a58d1f025a1dfc17c8d86859b04b436582e305c2344c6a480b10072036c3d690af016a364c344874f1b1a42f4a4083150d4e18f2096cd91059a362c6b780a70e221c4c6c78d8d05c204b2166cd6f0552052c2d2412d9a920b041548c531ade04b4067868107960bdc6ac412d85c62fa405340e39a92363c16686791ade029c34f8c53221a1b5c8488d130072190413687e70fd21f1c3d8914f01c6347c2a3936d0182362c1eb84fd085603843ba85791b262c4c1648d89023a0eac3f640e39ade443468980391b1e19e4166826d0fd21ec408080ad0b8a04b426c80e309de2adc26b84588c8335241af895b1716364a31ecd49067e0d7c4ad81d70e52364a2d2cd1f1aca0bf46c844a58b4a129231cc0230241000600093a28c6b00049ca42598002096212bc00104ad0c4600083108c5700045fb46298002216a312c0011471188600086468c3f00049e844c180021302296c0010a59073600081cc8c33000461b408f8002023a2f8c00129f917be0008b7a8bdb00044fe45e9800241a22edc001188d17360008d248b8f000468640dd8002))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00d80a302b9031e0638049001e01cc011802f014e0ecc15e86b30c9e195c32f88e905160c54188875302da0df41e7833c818f00bc0118073018a0af43278657090a11d447495db062205b2062c187014d01ce011802f0022008413080a700e6039c06780c7055e03141d986b306b605b4188868516ee1d3ca8c847486b70a5c1bf837d079e53ec1fa833d0c2a194428c848486230cfc1dc90b50919085e6e48eb51e3e39941ae85c480e7004413091390725008e017835b147a44e410b8073005e014c130835b0a3a033c157807b018228f40118019174a155c268815d07660c44342938508ea23a42c8869f01b2172c65c85b50eb21df40c08a21152a1024167861d10de1602188c05304c214740678019042e2e94188864d08ea16a42c883b301b22a842e58cb9079e50e41a189828623029c1d986b30516205c18880d886b7085c039805304c200bc239848516ee16442d4864d09ae039c0e882f0842f014c28c85ad08e501ce03984d700a601cc242864d08e616a45bb8261005e16440e8859105e2054406689f683a3029c0ae83b30d66033469d4073974a014c1308217005e14742868a3d019e097c89c815d0296029c1d986b30ed601cc529873680e71dac12f805306b601cc4f781d107de482c342924f0e5a2f52039c07303fe4e94656435b876603643ac875b1a76267430684be842f00bc029826106b6135c28e80cf04be0af4838864f0db211d42c8848122e605c410b802b1752502a1c9c02f147a0c221adc05304c200bc1ad851d02ae12149bd82e886b7014c1308ba5005e0bc4067815d057a0ecc053864f0cae1acc23a88e90b2216a406c80cd102e0c4654a87750eee54ca130c68b04c10c2617882e9009e0f7214bc749086d0a160328120846738347bd86351ca1075e242804f076104360aa815f05e21a2c1d840b394a625b204ec24d000501d6a6681a4805f00bc86f406b849e106c30a403d879a14cc27181d6805f01ac16982df007a28cc017869300aa1214114897304b61564ae7874907a6156c56e913905de00ac0a393fa80d700f4519802f0d260154242822912e615641e9874900d6093c0dc819080d700f4519869300aa12141148973005e45d4a1c819b0e920f4c1bd83b304b6134cae98add0dde06ec22c802b014e039c3b48111021a3fd44598060805f00f4519869300aa121411489730e920ecc03a858b005e01c4035807b14661d243498055090a08a44b980b3013a07140c8409d813a0eca059c1dd01b20ecc1b283cf0c4250e405386e71f2a4ce46e0406b876601c4035836518b901ae1d980710b1601ac04ecbc907761884a1c8f8c805f06942c585e503ba03643498055090a0b8404e80b30ade00a447987010b6214e41d68147005d02762c580d902d20c4403e802f26b2260a03ac03d01b20ecc5198749013a01d40b484d905c20b4c204807b06120d945fe85f8813b03641e183b7038257bc1c44075807a03641d98055146601d405386e7013a01c412682e105a63c0c20483650bf206de5fe807a813b00f434980551466121404e9065007a036451987490d2601542428229036e1d7a0fec44d00f5027606c8075013a0b4c20481d99f6601ea04ec0d9014e1b9c04e856f1fea06de1b28409017f317403d409d84b60274324818b022e1b1c87d409d9fea40541b285f9152a4ce45fe407587660e0c576951110d620ac22a8409086201ec1528b0f038d01c6126803080d71124142403d80d60154349825b036e0274126807108ea00f4089810f12fa00ac0ec921321e100f6909869300aa01c423a845d00d6027412683b3036e03c401e8973066e01d4272820f01920b4c05f81c504660e9421f8d711fe20a5c7c740bf92e60f240fe407580aa25cc0358071066e1a4c23a845d013a09341d981b701e2096c5478b4b017e106c03a81fd05c2057c8fd41fd8726246a05fc05500d60274126825b151e25cc03883370d2611d431681b701e200f4122844f06b62d6c05f83a90ed102fe02a897300d601c419b869308ea11741d9809d036e00f40af80a7072613142ba8a9480e301ac04e824d036e03c402a869312e6096c1f980bf2aba50fc1b289a900e20e7417082d323f6542c54781fc873b096c4b9805500d606dc04e8693017e50fc1b289a900e209341e7955d01b243441f980f1007a1da4049842d083600ac11984e501924b3c21f90070eea400a038c24d0d3608b40878070817f06dc1f9803d00f6036425281b7013a01ac12680bf04b6029c02a869313520fcc21283b301e200f403d89730ed24cfc049836f085a1d7c20d8b4b038a08cc1b684e501922174967843f15462cec2b240bf80aa1a4c4d4897304b6044c0878231005607640c8409d836e03c4035803d00aa1a4c4b9825b01a60b84169839d013a26a405f839307921adc1048451079e13da216c05512e6176419b836e817f02fc0ae8143139d02fe03d80550d2625cc4d480bf07e611d422e95db06d608245b48450817f029c2168162813b029c03d805504b6027452f84e5017e03240a5842d822200bc13a8256817f0ecc02a869323f60fcc0ae847501b21d244c180830812162a04ec5d100f6114410480bf06ca0db41b5809d179e1d7a1cec0d305a606dc078805504b60e74547820f021e542a1cec0d305c206dc078805504b6078c1ce815d0286) (q (ReplayFast.packedGroup 6 0x3ecca2f8773026e23f40c980a102c900560f682290132134c04980e9027a09f4192842506de095412c82b30de60b5c00a825d27124e2c923810d146a18fc2ec932b07460dda00ac0d90d560c143a98237002a517c31f8a4f0f9a00849958310860b3f94223898d0c6d08de355875307aa00543e6830512f21dcc2ec8803046e1142159c0d921fa47ec06782b108121aac1e6807b2bde4e2212ac02f056508a6114887b084a0c9409e802f07260ecc12c825505ae149406c81ed02fa0a742eb85d3040e0f2418a840908321d4c10b807b02da00542ea4255827a0964114887b064a00bc07490fd23f6033c06c81ed053a0ac2114c13d04aa03a4233802f064a08a4205833b08ba033c8fd90fd04b2036418982b18812106403d816d05620e6a22ec0d90de61d3c3ac8335062609644e28447083226e4837845d08d5119e29883130de603643a7875904b227142048419137201ec22ec66702d908a63168229084a225212ac0e904aa08a4212853110f606b41fac69f0789095609e83b301d20954a7982c5064e21ec01783f502c606c4353829d0ba20be44e6877f12dd0fd60a385c903650c9e33081090d3e2f541e283f50a610b16074839308161a7c8d54255827a041c08a81110efe07b4105875906261d3c38481ad0d0a2714017840b0e960cd41938446827b0c3406c80e9014e04f412a845d0c7610741308df9203a0b1464a909f1f9d1176074825521120f148a086cb020e0b9c088924884ab03a42988153abfa0bc209ec0a701b204f429882f1129e315413e87851e6e1074217413d814e0364340902d13f218ec20e826118be37e2074c0f101b21174074813d014e095409d841d02a6041c12b4255827a03a422e80f101b2029c3748255202a40b431d846684ab03c407480a708e61174217902d04a911ce20e80d888cf036480b841d04c104f609e8003027a03a422e80f101b204ec20e80a702a703643749015205a53fc1309016827b03c406c80a701df15d403440e988ba03c406c80e901de04f40a980a7057210742de8a890dda119c12b81070aea0692233c46729fe16c413088aa88cf1bfc816848e88bb03c418680f101d2119c22e95fd0115117607880e908ba119e94f86ff043d117607880d9014e1ba422e85090766385c359901a88bb03c4077830d076611744b485290a7a08840a689590126134c17d807088bb03c418680e901de087c20d86ff05724214330877f092e0454083445989f2427c46744558f56134c23744498c021824297432b8a16442c015832b13722e549564447995a008a217c1a50aea18ec12b442da22600aa1a1c3430a61106e07d8420881f053406943b5876a01821fac02f019d0f769dd80450ed10eee27c855d0946360a1d4d08d0fda1da20c7c1ed031d0e96807901d0946405a1cec2af00f50e4e04c840b10f50e1e66e8ce10e2633921bfca970aca1c4c7f683d920090d6e24d81150a9d0d0e01782f0866b16543a7875906262714334433195da027e31d8dbc80cf019c0dc809e8393093c001402783ca019c1ea93610392009c0ba898d06f90c9e4d4832708ea0bbc6188190864f18b4ae78b38862305b4129839906690c16355906e852f47942ec4267a1ee01ea130c7070b61074621e843906b1055e49c807a80e72a3c26f4013876601cc0098459085e00bc0e8815684370e1c6a1840f1e7d07460399139005e004c21784590c660cc413381d0842f0f4c0b641d1821a338465a82a1189d055e89c8d5480e7055c009842f08b201cc01783b3036734ec1a18d2c82af004c22c826702ae1d7c00981b30b220cc4133810c8367055c03981b300260fcc2178267005e008c02992af195a19349268288836701cc00983f30662099c0d98287060a0a220abc01307e600bc34786d502ae43b4248800f00220a2c14386570cb250ac3a680cf079e2cfc15e415780260fcc22c842f04ce00bc2c884670b56055ca1580cc82af1d4c2c8867702ae033c3a48cb90b962672086cc2d287101ce017801307e60432009c02f002601cc0aa815f147a0a5a063c4bb167101ce01784d7227228f2011ce7106fe05b2009c073005e004c011826105d2033c0ab851d01ed008e0538013005e003c0278049019e1a2c28d83b328561acc14588e91a75004e0098023005e031c02781d10a3614642868a3d08fa11ec05383b322721acc268814b042e05b410d85670771086e3a687272a9204241f78782842f086c3a78e25042e02b46e4421b86fe0df49058759194d07460638049001e029c01783b30d6607445d684770c9a0a2c69d41d189ae00bc01180c7009e0a5c5c0801308fe086c2f58591249e1c2c47481d084370fa410d429785e21a2c0eb421b914a05b43a4837c818f004c12f8073004600bc063802b04362a24089811b0901086e12f8073005e008c00980c700560ac410d816d052e0dfc1e7831110da0df210dc21b11490c460538013004600bc15283b30d6600c489c815d06221644aed85eb28722ddc69d4311806244e40ae8261014e11cc23a84d10c9a1a143308289100d086e10d8a2b12ce47942c9843684370cfc6d2935312cd031e130801b018e0d6c193817502da086c2f981f70622028c0a882f0843728ac3a9821a86b74b040b6829706f9031e25083e92129004e0398023018e004c15e864f090a11d4aed8b388623) (ReplayFast.packedGroup 6 0x19ac3478693061a53fc27080d906b60014053801501d20ecc9bb82590d66205c20c87750465034607480a121f247ec87e8005028e30d4a7f80d9002a11d400880551232033c1588258814300140a38c3529fe138406c835b014e005436f868b0d96428401783b326ee09643598d31083256441aa816d11fa2a1a03ac68b005e427c02a834b143101be3a78022800b03a4072850b00de01d40b380050226043c024802b151e165c106915303f213cc29286cf005d01d607480e500de00541238075089a08dc11782b900921df406a407581d20394037801500ea028415c802f211603443b48019014902863b5924f04223ecc06a80ef0dfe26cc05085a481ab0d0c37a88030b2211d203ac0e900de0054008804900aa11f406882f105ce27e406a406f81d214c400a806f05ce03bc37a8efb00ea03940938011103604dc24e80d4826f0b9c008881b0f0603bc053876922f60114adf83b303a610cc35987530772402c7a68df51c7e407c33d8634824f03a42858531002a01bc17380ef1df601d43c180e5026e05fc0688f85041e0c9c8e9843323ea049a09bc07501d20054298806f05ce03bc77d80e50a1612844f284c902820352093c0e91df6142c298806f05ce005407786f500ea1e0c22480e50eb60ea40938c5d13ca25fc1998a8f0b39049e074806f05ce005403a875b089205fc19b876880eb03a40728237002a01bc22680d10022006429882e701de422c0b38247014901be0748531213e049c03a80e901ca08dc08780471f6600540a080650a162ce418c806e80eb03942278fb300f603a406c801502ce091c3bf94ff08122a545e4807507ce162a093c0e9031e14c484f80e50a16049c02381370279063e303911f148d04f6a858b42826f01940a0810f25a200aa093c0e51f6603a42248efb0a621da400282b9022e08c43c183c5064e27ec21f801e81cb03a400a80e5024e04dc3b480d5027a01ea06ac3430dea1dac927818f01aa064c52382db07f9064e17381d313ee19dc8e991b9072e367a0c7c76b0a160d0c37a924f0a4a144c01782e7031e27dc33b91d3237212d46cf8753128d063e0048bd524161d3c396413d86861bd41eb908b005e3bec3c1802f01b210242c081d3088609da09bc0e9024e0d0c37a80e501b2005409b82e7005e291c77d83fd0f0601ec0e984090b02110c4d28ffe826f03a400a80e5024e0d0c37a86df213e04dc0b3817f00ca030492793710e161d2c04b810c826f029c126818f03ce0ecc01186b30e9e4004ac88ff708a60692093c0e501d2005405080a701d2036400a87690572108420e86ed024e03bc41790a5088a168a093c94f18aa3cdc21740a1824e14c417880a1242a1a4c3168474824f03bc173868d228212e43c140ef8da2427c821857f0775039605380e9002a0394077845918a903be07780d881cb03a43bf877d014e036400a80e5026e0b9c0178a47024e0e941308409083201ec0b683ff0f1e0db41d983c700e1049e07482e7005e11241a186df014e0054356874f0eb21d5c1d4813d024e1394297861702cb4f746de949f14c904f607482e7005e11241d48a4706861da4a858047065504de0748343213e04dc3a787590eae008c09e876902ce079c126413d80460f740609097024e0fa41d48379090d04de074813d0686427c2858015026e26e40b286a9086627dc0c7937302cd063e0f7824c82cb03a409e80150d5643ec1c6876902ce47e412683c72306025c21b8448826f165409b85d90ea21d6c396839f086504f6395876902ce078412641378b2a19642e783a9093d039607483430efe1df428594ff224e12644dc80e5213e425c1f4945f0e5a3b843a7816481cb03a41a1850b224e12644dc85d30bae173ca7f8111022a1bd4173802f148e225c0728005049a04dc3a787590e5a20dc91b40e5808e397c01580e508a20ccc8a6413781d20b9c017853c8143253c88d8342802b005409e8137005e022c05080e906861bd4285818f0c162efc4bc87690406134c13e82410bb2043435581c52711063e074813d002a0d0c09b85130a4a00bc04580a1014e1bd43798783031e0cd41c3418f87de2fd209bc0e91df602843c180e9002a04f41a1850b026e1bcc37a844901423bec0f683a90e9e49b40c786690eb218ec1148193046e134c04c830b0fb2111c5a5823b05b6438211bc769046a00120c9c10d08a2064c2698455246e1d0498b4229831e142c226810d150e134c22a8b2d0ed1064e086812709a61da209bc0e91df621ec269813682cb1d4c219413781420054053863b01b204343c1844d00f610241308257202d028609e80e9002a0d0c37a850b0142041c270818b022a045c088810d0f56134c22a817d005e022c20585250d3e002484587810e95043603883b2814303a409e83b3014200bc298818f07890286074813d064e0b1405380150a160b9c8e980d9123a27dc12b809309a6102420c807100f605b43b582af089a10b200ac13d01d209541148143020e0054193825903621a94a7993790132134c0a181590766029c3bf8a21013a490469780a11b7e3b247538e1b1d86173435881d11d8a18d4120875307324a82050c0a11c4a0bfc78440a18e2a0a5475b8eb103da0b5c0e8839904110056114809909a6024c03c80e9027a0054298818f01b21bcc37a82d704b2102420c807b02da))) (q (ReplayFast.packedGroup 6 0x7600e863880d300140b484810f56093c1168c4d037201a4046c783082a41ba034c43f00f60054009877b02124db40048021067a018c287864507be33aa031c423000900263d5800502420a1410382ef09aa180430480090a6901562ca859703d60f4c10b83d10672098a016d08d0145009695688e8803300143bf844f089a570c00c85d30a1e108a00cc1ed002a004c26a85d900321a1c18986dc80330c4c3a78da0802b001415d802500320094016805500a2013400a894f0d1a147c9f884ef09721b3c8a0808d0f0649b49598cd10cf6285c236883321ca1ce439e8723082236dc023c3eb00f50056012804d0022005415a40259846106c29180248033006402382b9002b427c00a8951000a029c06c86e91bee04ac06986fd1e6e31349274047859a001200cd107129e14848e28005057203d43b580b8802b018c023825b000a018c7b68015049e05a40f781b9014a01a407a85210a4614444ac8019238a01ac3be896e814b00140318f6d02d207bc4a28069811a0f1a031cc23128a0bc4012c2490a3e1b4415b4015802a308c4a29156802b005400280f50176148c45340159072427c4234005800a155c1f984d1014e0ecc359801501e200940348013014a036403184190152052c0ae81c31e223ad46e4867f0c6902a61d9802500c600da052c0d9004a018c00280a709a20fcc2ab83b30d660054034841902da102403d80370ed6001400980f107e6029c1d986b3004a018c27782e105a600d48b883fd07fe03841b6836b0f5a429c3bf8e691e2243fc79140698b62157c0d24025800a029c1f98187014a01a405482db09de00141f9806302aa056c0a4815f002600946fa8d771c7e402c07080ad0f5a18a43e1859901b21dd480f87532a4e3fdc7f48341068a05b41ba8e90815300141f984d100c605540a4815f014e253c36f95911c7e2a547d9861e80d300141f980a700c6056c0af8c2309a227dc8e9815505e2061c36f855700d2029a052c00502be056c0aa806307e602941788d830a3615c2052c00502aa057c0ad806307e60294054851b213e2742054c0a512a2129cafe824a814b4fcc84f88dc80eb04fc18c4063800a134403186df014e1ab42ab83f307ea01a606c871f1112434c9a58dbd293e299487b8a9480c7018c1d9800507e605740af806909a21d643a7875703ea008c336803f03a6494c06c89831532020c3ba82cf1e4d018e034800500c6004c078920509a20fcc178894f0d0e466403a88e90cae196435087590e9e1d5c1bd878307d21b6c15e85350032008430083a1099d01d600284d100c603c44a7919905e21a1c0348013240a1ab41f9816d131623a413d86570cb20044a9b82bd0f060fa4213406980ea330c00284d100c603c4009920500ea01a44a7919900a21a1c12d83f3076623a432b86a30d4200140098b5f01e2253c9028783014a0abc87b807102f200ac048813f02924f9a052c6db057a14d4995860108d501a6028868704b60014031801307e6057c01f82d31986074c4748b5f06d61a84034914d0f061d5c2ec846b02de068203ac06301e20bc403a874f02da018c002815d02be004c93681a30be6077c46d407580c603c417883b3000a1344067919902ba057c06c8013240a029c5af8069270a1d3c3ac818100ea0e24130407586f20fa43c14069827e4ca2031c6ad000a029c1f98557002b0364374871f1112434c9a58068800b0054053807501a2001405380a501b202a434080630d5a1b7c03a801501d21c7c44088891086434c9a580d5064e0b5c47486a31b7a1c1c72590c681ab27e46e940a9800a096403a80a7002a03440528005002a03a406c80a709de0c341d9825505ae1acc7b98fd91c0e00e416180b10832102413640a5802a001403a80a501d2096405383b30d660c3412a84ef01b202a4068c5750ac236f2054d04b1c0e3dcc37280e1083200e450f40a581d214c434290fd000a005418688e904aa0f340678005002a03a4186825503a61d3c3ac878304b20de406c83e9071101d603a801501d20294298868501bd029603a80150d02037a03ac4e101b20014053801501d201d429880a90a5e181c30b862d014a034412a86f505ae0ecc06a9533028e23f40d28a95186a26e420c896d065205b2068c41d00d216342ba832f27361c0426540a581d2138403a852f0c0e14c406c8005014e00540ac814329fe153c2eb823d014a02743bf8575152a01a416b92f4814b03a427080750a5e00140ac814329fe1c04298861701b20d6c0538015012e0c341d9825905ae25849fd88fd005656e431b407589c20d6c00280a7002a03a403a81430092153c2e780a10766029435980d121f210dc3af81eb0772085a068c015000a029c03a83b30d6613841ad8049014a050c61a94ff0a9e174c24585d70e0201e423086df0d16149438c8475111220f425685e311fa25744bc844b16710286afe802e80eb13841ad80050142034429280d504b600bc01f908900e90356270835b01aa0ecc9bb81b281ab03a40b191270b9e175c2e983b312be06ca068c0e90142058c088811701b2029c00a90fd23f643e4068847500a6015406780d5224e12648ca809d19fe0ac421740d581d2033c5be861723f643f406c80a7002a1c0448c83b312c2069438582b081a303a40b1864d0d260ecc85681b2814300140a380a101a2) (q (ReplayFast.packedGroup 6 0x1a40fa804d0046102c022853108de0b5c3d5842880d300142bc818b0012041c08e806d00ca44e4004800525f6101c17c85d880c701041ce825f000a00542bc800901e60b5416e82d901b2018c033869f2122041c0c58073009a0ecc3a795e70756176417c83f6809b010400280150af20024026836880cf00142bc85690af6002404f4063800a00542bc800900c618ec09c812e80c7010416c825f000a00542bc80090d3e424408380d71ed2013605f81f502e6008a020c005002a15e42b48041009a00b405d82cb001200140338f37020e018a033c0bb05960014004863b00c70a6413580fa809b010416580050af200242988425267e0aec002800905e225443c281311e6e37dc3888df8808300142bc8009009a010415d894e809b0014004806305760ba40268f6d058e1b4c05b80f480c700240028579008340b431d80d9006f107431540158012001400a802d19ba00dca2d821d119e0134295876d042203d201bc015005a00241658c55017600540028009005a09ac7a2402d8576001200ac009002a036401682e305aa00dc02086830d0a117c50d80d106021dfc03187751fbe3ed417b905280c73f6c7d882f7209d010600a802d05aa0b8c06c80cb0d5a0024002874f0f4a01047ed871f11121ef41e58fb105ea04ca020c0d900121dd47ef800907963ed4179903b05ee1dfc8294037802a00b416f803700d205b201bc009006e3d841af874f206100de004874f121900b601680091fea0d5c01b402d802a03640798009005a0b9401782d9148e117c0528c4b20321dd480a402d802a1ab4016806305d21b7c0b680d9001213bc66e8f4b1fea402438f867f23be010492f88830fce1fa483e87c7229e0cb423684530c46177c7ff81f9160d018e06c800905ba40543ba80378e9e4062016c01502da002429385150116337403d40158d5a002400a86df01b20074016816d00c60b9c01b8cdd1be61c7c01c888320fa019c80485250a2601ee10280698e9e0de2033c0091fea13bc33f91df24be1f9c3f487c7229e0cb423684530c46177c7ff808d160d018e0b686df0012001427782db005e291c1378efb014a0ecc625836b00d616e47478df31f921c7c80490190b3e02c4444867b0be246bc2e3830f0bce222a016c01d002a0024002833f005a00dc16d802f148e55bc77d80d10f0a3bac11a824e806f00247a5402d801214da010c0b104d90056004801d068500260538005076600740168481001209e403140098012005400283b3003a00b411e84810f5603cc03d802109aa175c2e983c91aaa246caae8068804308f4002802d09021eac004801507660074291853b01e603ac010839106a2019c8db402d8012005406c80050766007411e852301e6116c04086b3006e35dc67085f3005900de01b85f301464234671874f2bc908f61d980052272136211bc02b0b7e23f4a0b8bec8467081c26a407b802a004a00cc01900f508b62e0807a816702cc03d40c787ae031a114c3d7060508661cd807a81fb03f403d4215abde01ea109c78f00f5084625e807a841f0f5c235420d87ae13ca102d20b00f5080e152807a83f30fb403d41f5859201ea0f0c3d7092906261eb818883bf0f5c10c41d3a49e01ea0e1c3d704c906ae1eb82b883430f5c54a4193938601ea00bc01700f5063e58a807a830f519c03d4181a3c201ea0bfc9bf00f505e61eb8b3882e3451403d4089811201ea0b7cc5b00f5059ea2b807a82c74ed403d414b935e01ea09ec17900f504de9ef807a824f458c03d412194a601ea089d2f500f5043e8c2807a821345ec03d40f1a2d201ea077c21300f503a610a807a81cb1dac03d40df842201ea06ac3d7057903461fe807a81530fec03d40a587fe01ea046c3e900f501ae190807a80d3018c0028015001213642f980d90a4614ec07985110a4203ac00983c707560f4c0408cb909aa2a2c2e982070e0600ac035817103ed018e0028015001213642f980d90a4614ec0798521006e0204153828306261d3c4bc8a8b2bce176201bc74f075500869d48030801300540048005014e008489c86f505e21a1c34883b30d660dcc06c40218012116c33080150042002437a8005006e193cab28422806f116c010800521ee048a010c01500121bd4010801d05e10086010800522720014004801504e209cc37a8655049e253c59c82af0991008600483b30d0e007401b40098012034c00ed139000900668a985c100da0482004c009003a00140b4824f0032184c3be91f4803300140b484810f56093c0dc8015002600643069171045e1764379878304061c3200cc0d9000a1204127816923ea1dfc226844f00c600640f381ef23b6008200cc00502d2093c8fa81b92272142c6118b390032574a031c005049e01ec053913910ba102410282611f2d00860538015000a0e4413c9389230644e435585951372264a00ec009000a093c22d801d0efe1df4117940b246a089428785cf004244e463680a28043029c0b4824f03720ecc0129139230100760028169049e06e41df91f50c261e0c2f9946e801300140b4824f0372313400485450a8e1e0c30593d2801331340028169049e06e400a8013090200743b589e500110076002816909021eac00e8c4d049e06e400a801300d205fc004802100c602340849109035500263d58005003a048400482070ec1) (ReplayFast.packedGroup 6 0x221409a805302021c04112918280cf05940b483b30be60ef40b681cb076e023c1d7824f0372042403181fb15ba065c0cd81f710ca2214029870100ce094413f818b175208942ec406787660a1404081290ba644e40334285a27235d213ac1650be605a2037c03f00dd0426084824f02c905de13f8473050504260d88aa502ee042425581cf04a104260bb83d10be607140d88aa5076644e413a816d077a3fd466b840304a224940844275a27205dc1e885f3038a05bc21a844f164d05dea14843907662c3c0bb83b71042202c1c5831704ea02fa141c2510026062c3754165876644e401840a782ca029a130c261014d0016002830883af00140eb427f800a135a13ec0050a910946002825081ef001407b427b800a166a13cc899014d09a613480a68253001409441c7800a071a13bc0050ad509ce00285f484d700142d04265800a0ec2131c0050aed097605380050c91096647980a684af0f8c0534255a176029a125c00508c909263d080a6847b00145124239800a14b20e6c005039908d657980a6845f47b40534229800a0e3a111c00511dd087600295fe840b001447541f98a0e029a0fbc00511a500a601480a683eb259405341dd8b86029a0e4c99f014d06c60028aec8307060c05341abaa66029a0bac00511d905c6a3b80a682cf5014053414ba766029a09cc00502e104ce5b780a6826300149ff412f800a2042096c65b014d04ae00290d6824700148a1411d800a13b2083c00502cd03ee002944081eb0014a1540f3a89a029a075c00527f9038e002941a81af0014a0e40d1a346029a05cc005260902de002934e81474a8c053409f800a1b52045c6af014d021600286f680fb0014575407b800a0e0a039c56d014d01b638a80a680d31c4c05340638af6029a030c717014d017e38d80a680af00143174055800a0772029c71d014d013638f80a680870014053857b0ae62bb2020c7830c1e158a01ed40d2aa100de42f81251db900b654f82ea803f00141f8401984de015a00ac5f3037a0f4487487b280130a349c784d4800b029c0048005003200542bc8042802b002400c80052272405c00a94ff1c7a0364130801f0bdd0056002913900120064016863b002a0eca016c009000a44e400c901702460364130801f8812099a00cc0052272001400f83b309b2005404a93770031005600a80090c7a001200cc00507661364016800900320d0c379801f006e1a940c5870c806f00b400a8063009a00bc02a8914803f010400f80150012001401e8579096e07242f981b90a0207dc40c9139006d00f60208019002a002401e4041803200b400a8009005e095429e401f80320054004801f007b07b4105829d0361007e01e80050af21dfc0208009003e0012020c019000a014c23a868b0825007e00f81c8807b00142bc8019005a00242c8862d08f217ac030885500be1cfc5d2803d0a5e01044dc84e509c2048c8da86a5169501863168009000a573c25b405f800a15e4004816d06360d3a020c019005a005400480050a623bec29784cd0446184409582290a7a018416b80a4803f00640168015001214c429e801f05ae002400a81d907b604b200ec27f023900660538009000a010402f81c9095617cc0dc801d00123ffc66e85d900da097c01680190d4a03cc0048069212101b6a7681d880d3152c7c2405f805a03ac0798015001200142bc857b0856062c08381ed041623f49c9806880831dfc00cc01d005a03ac00a8009000a087c0538529070e14f402f85f3008242343be9129003253fc11c811c803300740048015043e00b40538005070e017c020877d225214a429e80d901d604e42158e3d0392186411784090031017e0538009000a12dc25580438c7610aa020c009003a005410f8529005a029c29e83870de60b9416e85f3211a1e0c0728cb90ece52441bf83d317622ef40ba9121086500de21981ef13ed00b601680a7002a002400280370082087c021857909120872021c009002a010410f80370912001401b8009002a010410f8043009e149c8e2805f0efe052c07a406996960aa202fc0090082005426382ab1f99010e0048041000a117c50d8043043a0ba42b480630b9e062c14c805f0822101460b405f802a1adc05240438082002400a821f091200da020c037253e00dc0048005002a14a429e80430a56017c733945b1f362db43bd804080c70054004854080bf00dc0048005002a14a429e80430a2e14ac3b6805f0d9a010605c80f4806f0054004800501b200dc10f8c55129e10742bc8f37020e18aa01bc0d90012001422c8579008245041738f37020e00da020c0050af20364004863b006d00563ac8063001200140538015034a15ec0e481b900820ecc89c8d7519ba3fd42f98067879222ca031c041014e002400283b3002a162c03e80e3078205b43a78b790af6069200ac0d908120052020c3b3000a007426c874f003a0ecc00a89c5008209f4185804d0012165c2248351035603aa026d1830061010600e80a70082001400a80090af2337484681790e0a028a020c005060e17cc0424015814e01340208063000a037c02680150af61dfc0d2824f2272463a031c0e50efe0342026c0670029010600280150af215a42bd800909de0cc40208063009a002401782db0a61013600280150af21a7c02090910316018c1ce825f0012)))) (q (q (ReplayFast.packedGroup 6 0x3c00580550eb2006c10e8dfb203e102407080070f52098c7e890c10c9e02c413d401b80aa002c10e82e105ae10640b683cf038e0a241408de101c23ce43d690af0072102420c948100423f82007c7590ea6003c031821d003612bc032806f010e0b8403681d9049a3b3c14a8eba80db01b406c40878ea601c41738fd103b205e41ef83651fdd01be00380fb09b1019606c862701c61d4c1e883d3042e05e420c81a5034e019407d86211f3101962d18cb903b205fc2c0877f0c423ed47df8167075a098200dc753001e087480f82e105ae019400d821680cb036403281d900db016c20481a10386227c0d38a2880cb0934791401b877207ac40b400f81c603d403285f307a20f4c147800f003650bc19c84871b9d019607a821d0ea60194170828905160f3c1cb90e304a605b202ec02500b901963a98ce700e21d6c6e7818f149e05e2031c75301ae385c1d98f530eb2407c15082951afa3e6449781a880bb08bc0d2405b8ec6102402a82c113a5011613f8282801b0564001400b804a0152003c21d05ba427c16b80590d5a001c7a580131e92002c6a284a7075a047400689f7017a0e346138266801b08740098f491a8a129c1398f531ba200ec65a86ad1c5205842ed805b0f5a429c3d18b190cde55a404385991cda355426181cb001a015c30a80712652068c0f6822b079e4bc2006c0e301ca1df435a8f4707b23d0a005c21d05ae001c84f80591e96056c7554007843a0b7400382d700b237cc0058d1102b6370a005c21d05ae001c16e80591be6004c6f884a705424e6402d8db30292370a003c21d0da20b5c356800700ba001c84f821d05ae0034055800a801b19cc35685e90c4a00046aa911106ba0d241af8d271ada35f40b9839721e9002e00380ad0766427c368821d05ae1ab415084af1aaa34741d6938d02920e3406a8156800f087416e909f05ae09cc339909f043a0b5c00380ad0c6a189419f84af052a0a7c269892907aa0d7c1a48f99072e3fba003c059043a0b5c368806300da19cc0038e3d02b63872003c039043a0b7484f82d704be0514060901906be02d400087e1000e002c3e98065001a3a3c022802b02e63f9c391820d063d01b680481451c7501660378059043a0b5c368909f05ba01b40318df11e92010c33980950c6a38ec0a08ee8812b0d7c1a990110ea63fca036c059043a1b4416b85570d5a0176031853c80b3010c036805d012a35e4037900d01ba00bc178804f01763d3c2ab81dd0d5a097c48989f70cee016402d8d9f005639040ef8bbf0efe0e5c07780a8812b0254084c43b00e606c204ac0dd00ba01bc036900d005e155c0ee8043012a3d3a02ec04300de037416a82d3027201b402e8e051ee219cc084814326f239247d680ad052a1892084c06d0aae1ab409a8d9c80bb037403782d505a604e403681531bae042468c891300b201749bb8dde8213037416982d500da054c6eb806f021204e20a9c0dd00de0b54169813900da054c05681650ce617a43128635095e0a5414f835f069205dc9bc836f048232fc7d28fbd052e3e720bbc29f070a363c5098d8482cb054c05680dd05a601b435681911cee557c3d687a302ee353c0b284a91f0655a415187531ec9064606e82d300da054c04f8f8302ca05de0ac8eb682cb01bc06e82d505a604e403686ad1a9e12a42ed87ad100a1e8cab482a31eca0afc509877f10323d6c7b5838107b24dd20a9c0dd00de0b54169813900da1ab40a98e2d0286172415f83b282a7037403782d505a604e4036815306ba0d7c0b281430b920e141d941659c32027c72b41538ce6037403782d505a604e40368001000e244c0a98d2302b2389a0a9c06d0d5a050c2e48363076504e6034806d0aae1ab48238e130492010c33981390c6a000472a80070286244c134413986ba0d7c751809f20ad037618680dc826b12a443d40dd80de01b42ab81dd201a12240a9406f80da155c03780dd026a077479b8e410b9a12246fb4135861a037603786ad08c2155c251887b0ce201a4036808101ba0b541698e131bae04269bc8ddf052a0eca06ec04300de01b433884a3010237dc16c8f4f0aae0774356846110f6025604983b326ee2652037c4a30ce201a410e82d705ba02040378df88103010c27d803b08d242e4070406f8d5a11842ab84a301ea0f140c5854080cf02c402180dc80c71a2c04240538d1644c405b8562804b0424031816502d2009402981ef22723fd466b827f0722460a029c02504ea059412781690212018c239805302ee1d64239810900c605941278169004a09d4029827f04a2062c0dc85d92272335a029c3b303720a14040805300ce11bc03781e9013e33d40c8406f8eb207ea033c1b9050a0ecc040805300ce1d6491b406783d244e47fa4053876621ec0be802f0ba6081c50592f10a02027c3d940258766042403180250d5a0a8c14f805302ee352a029c3b3004a0a8c25786ad02ca05a41de816d03960edc04783af049e06e4084806308e6079c04d809500a6094400983912c0e07dc4359193026a04044b791830efe0892029c5f30372257413e847101b2015c2048138804b05940b483b30be60ef40b683af049e06e4084806308e6019c0f380530f3a01bc8c180252272404a012c025061501be682806f19b9014e03c806304a209fc00983912c0e07dc43588652326) (q (ReplayFast.packedGroup 6 0x1064204877502da0f3c0e39439050237842608f88801f0b0420e82d3006a10243ba84c11fc1001e06c8753000e42ac03e841902da085c1e78b93235e002609685ae800f008406c400181b21d4c10e80f5001e1d64000868d05ca427c170824b0d9a001c004801f00430dc431b401f805e42ac00f83650c6d007e31b83d3079e2e4c8d781af08120ebc10981f10402037c218916714c50026012802f04b61cd40b6837104de0d941d98c8d095e1d6c20480b3012608ca003c00104961b04346821d005e0b8484f8759001e03d406c87530b0a161c003858d076650fc39987310e6a05b4646875b06ca0f3c257808b0012192c3e3832d0c423702003c001043a00bc3a990ab06e205b410e8001005e427c02e4001843a00843458013000e1d6400081d7012a404a000c0210d160214368821d003e004c0038759001e03d406b913900760d7c000403b9e7e0bf471581471d69000689c83b30e0219f40008de709e2050c8568d1705263772000c635000202c411a8143215a086a010c0210eb203d410e80d9076600ec02282dd00a6018c0b683cf0812068402a81a705120262031c03b043a011416e81e100a70ecc003801f0e021d6400780f500a6107c0b6828920b239d2029c1d90151011601d8007003e1c043ac800f008a3d341af8267015205b2022c0d9031203643b1803b001e1d6400380530042087436f87770812068402a8631034e337c8058f4d1bea0134057800080770ecc010801f001e1b7c06c806300761ddc20481a100aa09840d581a7075a0112031c21d05ae017600780e301b21cd4044403b81ae087416b83b3001e1d6400380530042007c07a803b02d9014e33e867b1edd00ee01d8f6f1c0601bc7ea403b80ba375479f80b10076014c86480da80bb477c3f090c100a619146f3875b0c6a0f3ca1c8e350286086a029c6c905ee0bf415680b11b6a42b46ee40458042001c3ac800f043a03643a9901305ae035c0314021800e1b7c021805d0099001e010816d003e01a43ac80f5043a0f4c1e783b3095e07b4003801322621a2c0978053010a033413086630da22474698802501ae01240a1836f013a213c29f4007876612bc0f680f50012001c00580250b16168c019c7cb0349001e2578069000e0264022887b02b200ca022c069008a026603282e6808b05740af81b28043003c07180d90e6a0084345804501130cfc06c875301310116010868b01b2003c39a8759043a1d4c07d8007008a0222010c0d9001e1cd419f801f00d2038c3a980850da2008404cc41902f216342f590ab21b6044c0db839528650086007833f003e1c04071821d00260d7c0bc8361069a39cc7ab841f2865007e3ac800f043a0264009868b016e007c0558021043a004c1d984af012902ae1af8f7c803f026434580b7003e1d6407a816d079e0a241d991391e820564113409981b202f404c405d9112434c02e4099803e035c10e82d70eb2003c36f80d90ea602ac04c855700be2204444884321a602b204cc0550b7a0ecc043805f1102210c03184af10f60884049809903da050c0ac82fb08e216040c5808181e616c2031c0631ee6124c0404087810e0152055c759015602d4084887b0126026443d936308e2062c12e40ab803e0ecc3ac80f501b205740af8637015606ca05ac0d90c6e007c06b821d05ae003c19f80b5016e41047bb8fdd1c1619ec03740b5867e08741d980d705ae1d643358081095e003443d40819fb2381c7b9806f8162000200fc759001e087406c8753003e0b74132866b0d1602d40b680b90182001c80980c500de37d4040900a818b37d427d900a815f221427a80af0bfd03060058aa507a612aa05cc75301b203d40078759003e087416e82650cd61a2c05c80bd80160174432888501a1017602e800a817302d410e82dd000e37d480e8f4d187a18d471f40b5843a1b7c39a80890aae011400380611102222442190d3083202b62ab8055034a4d2c97c83ad0b7627042d84045804a16342f585b7016a0112044c735043a0b74031800700b200942c685eb0b6e12ac14881eb080d018e20c835f00aa37547b984fb1edd007e06c801f08320b9c00f80d9001e1cd419f875901c61d4c02a858d034a17ac0d380630b6e436c05680b913ee05e40db8089286502e60a880b5831a07ac0b492a0815b003c19f817906be044c3bf8f7680c70874009868b016e00861af8f76803f0b9c3ac816d0042007c03180ad0a7a00940a68002815b00943ac80f502a227dc055c3cf051102a61e9810c80c7007c10e80130d1602dc80b401f85ce08740b68021004a03b43ac855700c6007c04ac05304b9018e2ab810900c501be21d81b080c70094207887a80431d6402a802100c601bc043c1a7034901be17383cf07662064032c9f702a22472031c3d30851008606c80550c4e0b9c0658759043a1b7c3a98063154a019401088411f8a136c26e85b10316158c2aa80b90089008602a8aa50041019602a8aa500ca210444180c500c1019602a8aa5029614142c68461126609fc255406380aa0b9c065821d0dbe03643a980ed00c6007c032884102961634499858b034a179c014406580aa01cc44181f50765018e06c80550c4e1d64031801b03160eb4898854080c7015410e86df0b6208e426e8fc510820086441805e80370eb42b1400f8766018c07a80d90ea6) (ReplayFast.packedGroup 6 0x7c0dc85f30bb21dfc1df401f800a001c38081a50b16179400f4007800a00540078009034a069c30d82670aaa089426d860f0f06083c06c80010b160b045db886110ca01b442088850a0607240f685eb000d005600481a5001e16f400a801d800a045c08d8119034e1c042a384ab037200843d585d9003a165404d89ed064611ba010c0050bc6007e01480d8802b00140078117001206940d380150042007c13f84ab0a9a18249e9402184761e0a00fc00f0012005400281a5034e0364000878303da099c11d876321f6163493f81f910ca22140e44015822e182c307876701ca2efc2a6827f03da1764118823b037e0c74104400b800a06940d3884310be49fca03858d0bca162c2ac81788013001424581a5045e217c42180090b6209849154009800a00540d2822f10c6472424585d7034e003c0c585e30016162c00483b28017091c000800a802b00140d2822f10be210c00f80150b61007e13c8004802b00140d2822f10c64724245818b0bc6095c1d9400f800a06940d3861b001e173c2c085a3003e16c40c5841710be21844328125111e22148aa85fd002a036200fc1a50b02001401b822e802f0484015811109d20e7407393fb0c290056160800103921de2007c005001e06941178865110a2184447884110be04940d3861b0b02168c8aa85fb0bfa036400082c10ef2140c231858d0bd60722007c005034a08bc42f8125034e16042d1800f049a000c00a8005007a0692007c0050b460694117885f024a069c30d8581001e000c0b38014801f00142d180d9058207b40d2822f10be04942c0824f001e00561d68edd0b61003e00284d310ca22144308841034a069c30d845502fa118435685030966018426d85b10e02006a006c4af014500262578bb4800f118c2c6400581b2015420480070012088c0e381b500aa10f40d883b3039a469c0028a072761001e02a8007021e18da003c009049a001a004c055004a001c12381b100f65444435882b00122e3c20c81c702de05b2004c40900a9001e02a800703625444435882b081210640b68215171e071a003c1b100aa0004012817500f6001c0b6855900ea01f40048223001606f441281c6801707fc26983b3021200c40ae8002801300440dc81e2800f106402a40058502071a000c759000e000406c87530012002c02182c10142001415d801309563dd4828835f042d002600380a10ea60364000875b000e002418683b30eb6004c006825d0212062c10580490286053c0498103074e033c30186090c2213a4273870b04be115c2ec863f004d0036009800d095e2fec826400d8026003414e8d3102fa174c06640098766036417882e90836013c009821f0efe002420c840902da080c1b995e728720164032400980aa069416081a72029001e1d9800900020364003805505821d4c3ad800f149e0dc42d983d30b4616342c58017002a06943e583ad04b216c200ac087207d003e0b6800900020364003805505821d4c0079055069a0d848148e9f02e60144a1f819f0ca20054a19400f8ea60364000875b000e0154160842102da0024257800f0b1a164485581a5287e194404482d32b06408c12c8f95069a16c43108feb03160e62007c4af02da015416085990e6a343c0078db10536560c7de400f9a1e05b49978ea5030a134c0f280430bb20e44828400980020364003805505821d4c1d980090b32003c0b687351f064154150835d1b624cbc752400f800e01541d983d3079e162c2d1875b0066003a00bc4af1f71003e00381a501b2001c1e9858b079e168c00485e100aa000416087530d2a0ecc00f85b10042166402b8627026e003c0d5801680430ecc02a8627058211042c08117035600a43808538803f015412c80d8802f001c02a81a7001249fc42f8631079e168c1e9858b035e163c1d980d90c4e0ebc0bd8367131e07542c080790dd606b42eb85d30b6202fc48f84dd07c10026003858d0ea6000406c8055058217ac0d281a7215616441d98627001206ac89c805504b216c40c583ad08e100261d982f105d202ec02580f72b060192003c009000e03640128001075e005c0bd863706ce0f4c1e78409003e06c4a1485a70b12160c2f080bf0216299200fc4090766188c2cc85ed003e0b040d3940710ca221402680210382041405f816a8043007c0d382c107661004a35898f047e01e415083590862061c15f401f80f610040e3401780121d4c00080070d2a036431b800101b21d4c1e98409079e04dc2cc805701b2003c160820500f6071c5c39060801f120c5cc800f049a3582007c10713da099a004c753000e036400790ab00fa102420c816d06fa01ac8d783d300122e4a007c17b0ea60004003869501b2107420c840902da0d9c00783d3079e2e4c8d784010b5d003e2c88195033a17ac86d86050c0e06dc078872d02c6005c1ce802b0efe2fba003c0d9083a001c1388636800f001ca1f8599004a000406c87530766003c1b993cb0f7e12bc20c84090eea085c12a83ad00ae041c038400f804a0ecc20e82df05a600fc0078419081205b41b283cf003e24ac55580b1006a167c74f875b2872008201ace9b204e0bb4aaf40218b3e019c7418e9d05360574695401f9c2a41548248fe300ce1d6c81f943902ba3ef414d8db0801f00fc20e82d3004a0b7c1d9800f095e07b416083b3004a))) (q (ReplayFast.packedGroup 5 0xb0400e8677078e057c04f83b310f612bc053401d800610640b684090e9e0de40468047003a0b9c114815519ba185200ec15f06020ed41d9401b800610741ce80e901ce0294064915b06d613ac3af8123019d006600185f3083e10743ce801b0032025c137802307660a1c27f401b83760244ae94019800600148ed813d083a0b040158121073a039c9fd80c90c1213ac095826302be0a1c4ea4013800604f42f980e5083a006c112801d02aa057c009815b047a007c4918019002d007e09e85f301ca076c0cb85d90936005a00ec13d0be603942a885530c2213a427384990936058c10c88310055006e001841d028e04440a08115047a0d1c01540158006001420e855700e607b400a84d304ba06b400d83a7005e44c40a3813b05e10056004824c801b00e4058826d01b50026001800d002a001c20481fc800f00040758131000e1a041e3875f0046169c0f685eb02f616bc00483b2802b0014001840903fa0b0420c800d004a00040b68215285210e4785902b048e07ca007c02500050036001840904ce1c0400281a70582002e90b8865110a017a004c00501060032003c68d01d5000e00281a50016160400185b104c24402001c005001616040d281a70c3600240038003083e21bc2c58005083e110c30d83f901b201e4160818301fe06ac1d94003800a002c2c081a5034e186c00387010006003c0de858b27ee21bc42f8865042a049444280d902da0b04a1385fd0bee05c4a364003800a06940d380090a86000a007d0fb0b1a036400281a50bba00a2005c005034a002400385bd02ae113caf881c50486002c3808101258e16c42a5801c80130694002800f0012001c1268169089e071400a9587077e09143808611023e16c403f85cf039e153a00ac0050202045c01685b0801f001400480070b7a06f40d2822f10ca22141e880d9001e049c20f82d1032605b438089010266047c2c686ad0b621ecc3a280fc801f001400481a5000e08bc43191c9037a01cc0bc91750b1a118c2588079018d002600280d90002001c2de81a5045e217c43088651086223c442800f0b02093c1268081037a07b40c590fb0011003e0f681a5000e16f4227801500fe062c0e7800f0081005600281ed034e001c2d8801509ba06043af872f00b5003e00e83be801306f4269818b075a06b49e3946102520c8c30480c2800f001400781a5034e002400380d90002008400f927f176e16342c581b921f5008600280070b620694130811e803f001416085b1034a218442084b308c22194442888f03da00543af847109aa1cbc02d8251028a056c1164015800a1ab41308132800f001c00a8009001e) (q (ReplayFast.packedGroup 3 0x704a14808f00ea04fc09e82590022005c0cc4009800a00041608f02800f000c012800500061024160800100261c043bf8015042a001c0d3800a800f0014001800903a20b040039429081a40aa00ac6370005004e004824d00061064204841f002a074c00085f302da004c6268147028204ec00c879d04ca0ecc9c6866507c900662f9827704d62de407c86650765004e00280030812000420c816d002604f42f9841f002a03940048627058200640bd81e703b6065c0cd801b046e00741ba875f274e1ab403b80a7040d0076002800308120394000841f0be610640b680150032006c0cd805703ce004c0e980090c4e) (ReplayFast.packedGroup 2 0x6c800701a6000c00280f50812000420c816d042a003c003841d05c60b5c17083b3051200247578dc5001a3b52004c00300020f0c1db87d71a5e0704047812300ea156402b8210800b000c0028409083205b410a800f000e039420e82c1076600241e183b71956)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39250 : (runProg 6 (evenMask 217) (s39250,get4 s39250 0) p39250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h64 h78 h84 h87 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s39250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R Z7662 u24 24),(R u1 Z3 1)⟩,⟨Z618,(R (R Z4917 u78 78) u120 120),Z618,Z618⟩,⟨Z1518,(R (R Z5756 u96 96) u112 112),Z1518,Z1518⟩,⟨(R u109 Z2314 109),Z7016,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z160,Z3826,Z160,Z160⟩,⟨(R u23 Z941 23),(R (R (R Z5086 u78 78) u84 84) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1778,Z6178,Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z7210,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,(R (R Z4172 u78 78) u112 112),Z300,Z300⟩,⟨(R u23 Z1166 23),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1963,Z6638,Z1963,Z1963⟩,⟨Z2787,(R Z7357 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4582 u96 96) u126 126),Z472,Z472⟩,⟨Z1360,(R (R Z5469 u96 96) u120 120),Z1360,Z1360⟩,⟨Z2082,Z6833,Z2082,Z2082⟩,⟨(R u127 Z3252 127),Z7483,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7682 u24 24),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4989 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1536 30),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2334 45),(R Z7061 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1005,(R Z5119 u78 78),Z1005,Z1005⟩,⟨Z1837,(R Z6262 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7285,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4240 u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1281,(R Z5268 u96 96),Z1281,Z1281⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨Z2893,(R Z7389 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z507 u78 78),(R Z4755 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1398,(R Z5609 u96 96),Z1398,Z1398⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7820,(R u1 Z45 1)⟩,⟨(R Z774 u111 111),(R (R Z5017 u96 96) u120 120),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1584,Z5879,Z1584,Z1584⟩,⟨(R u49 Z2490 49),(R Z7114 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4082 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1100 30),(R Z5139 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1875,(R Z6402 u24 24),Z1875,Z1875⟩,⟨Z2681,(R Z7310 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z384,(R Z4476 u96 96),Z384,Z384⟩,⟨(R u30 Z1308 30),(R (R Z5342 u84 84) u96 96),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2021,Z6779,Z2021,Z2021⟩,⟨(R u124 Z2976 124),Z7419,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4803 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1427,(R Z5663 u96 96),Z1427,Z1427⟩,⟨(R u43 Z2216 43),(R Z6919 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3412,(R Z7567 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z6022,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z7178 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z271,(R Z4148 u78 78),Z271,Z271⟩,⟨Z1134,(R Z5159 u78 78),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z6474 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,(R Z7330 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z400,(R Z4546 u126 126),Z400,Z400⟩,⟨(R u30 Z1326 30),(R (R Z5388 u84 84) u126 126),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2055,Z6803,Z2055,Z2055⟩,⟨Z3105,Z7447,Z3105,Z3105⟩⟩,⟨⟨Z596,(R Z4881 u126 126),Z596,Z596⟩,⟨(R u30 Z1472 30),(R Z5711 u96 96),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2246 43),Z6957,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R Z7667 u24 24),(R u1 Z9 1)⟩,⟨(R u45 Z633 45),(R Z4927 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1523 30),(R Z5762 u96 96),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2322 109),Z7023,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z164,Z3831,Z164,Z164⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5092 u78 78) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1782,Z6194,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z7223,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4176 u78 78) u120 120),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5212 u96 96),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,⟨(R u127 Z2827 127),(R Z7372 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z480,(R Z4602 u112 112),Z480,Z480⟩,⟨Z1365,(R Z5486 u126 126),Z1365,Z1365⟩,⟨(R (R Z2100 u112 112) u120 120),Z6841,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3319,Z7499,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7723,(R u65 Z32 65)⟩,⟨Z750,(R Z4997 u112 112),Z750,Z750⟩,⟨(R u30 Z1540 30),(R Z5791 u112 112),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2338 45),(R Z7070 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z193 u84 84),Z4000,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1042,(R (R Z5123 u78 78) u120 120),Z1042,Z1042⟩,⟨Z1856,(R Z6277 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,(R (R Z4276 u84 84) u96 96),Z353,Z353⟩,⟨Z1287,(R (R Z5272 u96 96) u112 112),Z1287,Z1287⟩,⟨Z1988,Z6758,Z1988,Z1988⟩,⟨(R u113 Z2928 113),Z7398,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4759 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1410 u123 123),(R (R Z5613 u96 96) u120 120),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2196,Z6874,Z2196,Z2196⟩,⟨Z3372,Z7542,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,Z7828,(R u65 Z65 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5042 u112 112),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1610,(R Z5966 u16 16),Z1610,Z1610⟩,⟨(R u49 Z2502 49),Z7154,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z244,(R Z4122 u78 78),Z244,Z244⟩,⟨Z1105,(R (R Z5143 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R Z7315 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z388,(R Z4494 u112 112),Z388,Z388⟩,⟨(R u30 Z1312 30),(R (R Z5358 u84 84) u112 112),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2038,Z6783,Z2038,Z2038⟩,⟨(R u124 Z2988 124),(R Z7427 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,(R Z4836 u126 126),Z559,Z559⟩,⟨(R Z1436 u60 60),(R (R Z5667 u96 96) u112 112),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2224 43),(R Z6927 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3432,(R Z7572 u24 24),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R (R Z5071 u78 78) u126 126),Z906,Z906⟩,⟨Z1754,Z6050,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z7185 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,(R (R Z4152 u78 78) u96 96),Z277,Z277⟩,⟨(R Z1143 u94 94),(R Z5165 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1931 109),Z6494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,(R (R Z7336 u16 16) u24 24),Z2749,Z2749⟩⟩,⟨⟨Z405,(R Z4556 u96 96),Z405,Z405⟩,⟨Z1337,(R (R (R Z5413 u84 84) u120 120) u126 126),Z1337,Z1337⟩,⟨Z2059,Z6812,Z2059,Z2059⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7451,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z603,(R Z4904 u78 78),Z603,Z603⟩,⟨Z1503,Z5717,Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6967,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3495,(R Z7638 u24 24),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R Z7671 u24 24),(R u65 Z20 65)⟩,⟨(R u109 Z660 109),(R (R Z4942 u84 84) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1528 30),(R Z5768 u96 96),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2326 109),Z7029,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3848,Z172,Z172⟩,⟨Z991,(R Z5096 u78 78),Z991,Z991⟩,⟨(R u43 Z1793 43),Z6222,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R Z7233 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z4206,Z330,Z330⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5243 u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z1973,(R Z6719 u24 24),Z1973,Z1973⟩,⟨Z2843,(R Z7378 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z488,(R (R Z4704 u112 112) u126 126),Z488,Z488⟩,⟨Z1384,(R Z5588 u96 96),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6845,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3324,(R Z7506 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7757,(R u1 Z37 1)⟩,⟨Z755,Z5004,Z755,Z755⟩,⟨Z1572,(R Z5818 u112 112),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7095 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R Z5129 u78 78),Z1077,Z1077⟩,⟨Z1863,(R Z6286 u16 16),Z1863,Z1863⟩,⟨Z2641,(R Z7299 u16 16),Z2641,Z2641⟩⟩,⟨⟨Z366,(R Z4362 u126 126),Z366,Z366⟩,⟨Z1296,(R Z5290 u126 126),Z1296,Z1296⟩,⟨Z1992,(R Z6766 u16 16),Z1992,Z1992⟩,⟨Z2952,Z7405,Z2952,Z2952⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4763 u78 78) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1414,(R Z5638 u112 112),Z1414,Z1414⟩,⟨Z2202,Z6879,Z2202,Z2202⟩,⟨Z3378,Z7553,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7838,(R u65 Z69 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5057 u78 78) u84 84),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5986,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2508 113),Z7163,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,(R Z4130 u78 78),Z256,Z256⟩,⟨(R u30 Z1115 30),(R (R Z5149 u78 78) u96 96),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1885,Z6438,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,(R Z4508 u126 126),Z392,Z392⟩,⟨Z1317,(R (R Z5373 u84 84) u96 96),Z1317,Z1317⟩,⟨(R Z2046 u111 111),Z6790,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7431 u24 24),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4857 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1449 124),(R Z5685 u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2230 107),(R Z6934 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3437,(R Z7576 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,(R (R Z5077 u78 78) u84 84),Z927,Z927⟩,⟨Z1769,Z6074,Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z7192,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,(R Z4164 u78 78),Z289,Z289⟩,⟨(R Z1147 u94 94),(R (R Z5170 u78 78) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1946,Z6526,Z1946,Z1946⟩,⟨Z2759,(R (R Z7340 u16 16) u24 24),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z437 65),(R Z4564 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z5452 u126 126),Z1347,Z1347⟩,⟨Z2064,(R Z6821 u24 24),Z2064,Z2064⟩,⟨(R u30 Z3165 30),Z7470,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z609,(R Z4909 u78 78),Z609,Z609⟩,⟨Z1507,(R Z5730 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R Z6975 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3510,(R Z7644 u24 24),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,(R Z7676 u24 24),(R u65 Z24 65)⟩,⟨(R u30 Z677 30),(R Z4956 u96 96),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1532 30),(R (R Z5774 u96 96) u112 112),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2330 45),Z7049,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z998,(R Z5115 u78 78),Z998,Z998⟩,⟨(R u107 Z1827 107),(R Z6242 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7255,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,(R Z4216 u96 96),Z341,Z341⟩,⟨Z1275,(R Z5253 u112 112),Z1275,Z1275⟩,⟨Z1980,Z6727,Z1980,Z1980⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7384 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z500,(R Z4749 u126 126),Z500,Z500⟩,⟨Z1389,Z5600,Z1389,Z1389⟩,⟨Z2155,Z6858,Z2155,Z2155⟩,⟨Z3328,(R Z7510 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7803,(R u1 Z41 1)⟩,⟨Z764,(R Z5013 u96 96),Z764,Z764⟩,⟨(R u23 Z1577 23),(R Z5841 u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2457 u16 16),(R Z7108 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),(R (R Z5133 u78 78) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,Z6350,Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R Z7304 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z380,Z4440,Z380,Z380⟩,⟨Z1304,(R (R Z5308 u120 120) u126 126),Z1304,Z1304⟩,⟨Z1996,(R Z6773 u16 16),Z1996,Z1996⟩,⟨(R Z2970 u60 60),Z7409,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4782 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R Z5653 u96 96),Z1419,Z1419⟩,⟨Z2206,Z6912,Z2206,Z2206⟩,⟨Z3394,Z7558,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6006,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7173 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,(R Z4142 u78 78),Z267,Z267⟩,⟨Z1127,(R (R (R Z5153 u78 78) u96 96) u120 120),Z1127,Z1127⟩,⟨Z1889,(R Z6462 u24 24),Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7325 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z396,Z4520,Z396,Z396⟩,⟨Z1321,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1321,Z1321⟩,⟨Z2050,Z6796,Z2050,Z2050⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7439,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4863 u96 96) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1467 30),(R (R Z5703 u120 120) u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z6947 u24 24),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨Z3460,Z7618,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨(R Z932 u84 84),(R (R Z5081 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1774,Z6118,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z7200,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,(R Z4168 u78 78),Z296,Z296⟩,⟨(R u23 Z1162 23),(R (R Z5178 u78 78) u112 112),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1955,Z6562,Z1955,Z1955⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7347 u16 16),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z455,(R (R Z4572 u96 96) u112 112),Z455,Z455⟩,⟨(R Z1355 u94 94),(R Z5465 u96 96),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2068,(R Z6825 u24 24),Z2068,Z2068⟩,⟨(R Z3179 u64 64),Z7477,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z614,(R Z4913 u78 78),Z614,Z614⟩,⟨(R Z1514 u94 94),(R (R Z5748 u120 120) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6979 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3522,(R Z7649 u24 24),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z7663 u24 24),(R u1 Z4 1)⟩,⟨(R u45 Z622 45),(R (R Z4919 u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1520 30),(R (R Z5757 u96 96) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2315 109),Z7017,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z161,Z3827,Z161,Z161⟩,⟨Z960,(R Z5089 u78 78),Z960,Z960⟩,⟨Z1779,Z6182,Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z7211,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4173 u78 78) u120 120),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1167 23),(R (R (R Z5188 u78 78) u120 120) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1964,Z6646,Z1964,Z1964⟩,⟨(R u23 Z2791 23),(R Z7358 u16 16),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z474,(R (R Z4583 u96 96) u126 126),Z474,Z474⟩,⟨Z1361,(R (R Z5471 u96 96) u126 126),Z1361,Z1361⟩,⟨Z2088,Z6834,Z2088,Z2088⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7484,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7683 u24 24),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),(R Z4992 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1537 30),(R (R (R Z5784 u96 96) u120 120) u126 126),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2335 45),(R Z7062 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3976,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1009,(R Z5120 u78 78),Z1009,Z1009⟩,⟨Z1849,(R Z6266 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7287,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4248 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1283,(R Z5269 u96 96),Z1283,Z1283⟩,⟨Z1985,Z6744,Z1985,Z1985⟩,⟨(R u49 Z2902 49),(R Z7390 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4756 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1400,(R Z5610 u96 96),Z1400,Z1400⟩,⟨Z2177,Z6870,Z2177,Z2177⟩,⟨Z3353,Z7526,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7823,(R u65 Z62 65)⟩,⟨(R Z775 u111 111),(R (R Z5019 u96 96) u126 126),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u23 Z1586 23),(R Z5907 u24 24),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2491 49),(R Z7115 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,(R Z5140 u78 78),Z1101,Z1101⟩,⟨Z1876,Z6406,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7312 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,Z4480,Z385,Z385⟩,⟨Z1309,(R (R Z5350 u84 84) u126 126),Z1309,Z1309⟩,⟨Z2028,Z6780,Z2028,Z2028⟩,⟨Z2982,(R Z7423 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z556 107),(R Z4811 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,(R Z5664 u96 96),Z1430,Z1430⟩,⟨(R u43 Z2217 43),(R (R Z6920 u16 16) u24 24),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3415,(R Z7568 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,(R Z5067 u78 78),Z883,Z883⟩,⟨Z1742,Z6034,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7182 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z272,(R (R Z4149 u78 78) u96 96),Z272,Z272⟩,⟨Z1137,(R (R Z5160 u78 78) u112 112),Z1137,Z1137⟩,⟨(R u109 Z1924 109),(R Z6478 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2742,(R (R Z7332 u16 16) u24 24),Z2742,Z2742⟩⟩,⟨⟨Z401,(R Z4547 u126 126),Z401,Z401⟩,⟨Z1327,(R (R Z5395 u84 84) u126 126),Z1327,Z1327⟩,⟨Z2056,(R Z6806 u24 24),Z2056,Z2056⟩,⟨(R u45 Z3115 45),Z7448,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z597,(R Z4892 u126 126),Z597,Z597⟩,⟨(R u30 Z1473 30),(R (R Z5712 u96 96) u112 112),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2247 43),(R Z6959 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3489,Z7628,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7668 u24 24),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),Z4931,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1525 30),(R (R Z5763 u96 96) u112 112),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2323 109),Z7024,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z165,Z3842,Z165,Z165⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5093 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1784,Z6206,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z7227 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4182 u78 78) u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5220 u126 126),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1969,Z6674,Z1969,Z1969⟩,⟨(R u127 Z2830 127),(R Z7373 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z483,(R Z4608 u120 120),Z483,Z483⟩,⟨Z1381,(R Z5497 u126 126),Z1381,Z1381⟩,⟨(R (R Z2101 u112 112) u120 120),Z6842,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3321,(R Z7501 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7744,(R u65 Z34 65)⟩,⟨Z751,(R Z5000 u126 126),Z751,Z751⟩,⟨(R u30 Z1541 30),(R Z5792 u120 120),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2339 45),Z7077,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z4004,Z194,Z194⟩,⟨(R u23 Z1044 23),(R (R Z5125 u78 78) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1858,(R Z6278 u16 16),Z1858,Z1858⟩,⟨(R Z2626 u123 123),(R (R Z7295 u16 16) u24 24),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z354,(R Z4292 u84 84),Z354,Z354⟩,⟨Z1290,(R (R Z5273 u96 96) u120 120),Z1290,Z1290⟩,⟨Z1989,Z6760,Z1989,Z1989⟩,⟨(R u113 Z2937 113),(R Z7399 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,(R Z4760 u78 78),Z512,Z512⟩,⟨(R Z1411 u123 123),(R (R Z5615 u96 96) u126 126),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2198,Z6875,Z2198,Z2198⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,Z7833,(R u65 Z66 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5045 u126 126),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u127 Z1611 127),Z5970,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2505 49),Z7158,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R Z4124 u78 78),Z247,Z247⟩,⟨(R u30 Z1112 30),(R (R Z5144 u78 78) u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1882,Z6426,Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z7316 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,(R Z4505 u126 126),Z389,Z389⟩,⟨(R u30 Z1313 30),(R (R Z5361 u84 84) u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2041,Z6787,Z2041,Z2041⟩,⟨Z2992,(R Z7428 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z565,(R Z4839 u96 96),Z565,Z565⟩,⟨(R Z1439 u60 60),(R (R Z5668 u96 96) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2225 43),(R Z6928 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3433,(R Z7573 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,(R (R Z5073 u78 78) u84 84),Z907,Z907⟩,⟨Z1755,(R Z6054 u24 24),Z1755,Z1755⟩,⟨Z2522,(R Z7186 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z283,(R Z4156 u78 78),Z283,Z283⟩,⟨Z1144,(R Z5166 u78 78),Z1144,Z1144⟩,⟨(R u109 Z1936 109),Z6502,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2754,(R (R Z7337 u16 16) u24 24),Z2754,Z2754⟩⟩,⟨⟨Z406,(R Z4558 u96 96),Z406,Z406⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨Z2060,Z6813,Z2060,Z2060⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7464,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z605,(R (R Z4905 u78 78) u84 84),Z605,Z605⟩,⟨Z1504,(R Z5723 u126 126),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6971 u24 24),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3496,(R Z7639 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z7673 u24 24),(R u65 Z21 65)⟩,⟨(R u109 Z663 109),(R Z4946 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1529 30),(R (R Z5769 u96 96) u112 112),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2327 109),Z7031,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z174,Z3854,Z174,Z174⟩,⟨Z992,(R (R Z5097 u78 78) u112 112),Z992,Z992⟩,⟨(R u107 Z1815 107),Z6226,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z7234 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z4208,Z331,Z331⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R Z5245 u126 126),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z1975,Z6721,Z1975,Z1975⟩,⟨Z2846,(R Z7379 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z489,(R Z4733 u78 78),Z489,Z489⟩,⟨Z1385,Z5592,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6846,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3325,(R Z7507 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7759,(R u1 Z38 1)⟩,⟨Z756,Z5006,Z756,Z756⟩,⟨Z1573,(R Z5826 u126 126),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7101,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4036 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1078,(R Z5130 u78 78),Z1078,Z1078⟩,⟨Z1864,Z6298,Z1864,Z1864⟩,⟨Z2647,(R Z7301 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4364 u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1299,(R Z5299 u120 120),Z1299,Z1299⟩,⟨Z1993,(R (R Z6767 u16 16) u24 24),Z1993,Z1993⟩,⟨Z2963,Z7406,Z2963,Z2963⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4764 u78 78) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1415,(R Z5641 u126 126),Z1415,Z1415⟩,⟨Z2203,(R Z6889 u24 24),Z2203,Z2203⟩,⟨Z3380,Z7554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7840,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1626 30),Z5990,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2509 113),Z7164,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z257,(R Z4132 u78 78),Z257,Z257⟩,⟨Z1122,(R (R Z5150 u78 78) u96 96),Z1122,Z1122⟩,⟨Z1886,Z6442,Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z7321 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z393,(R Z4513 u96 96),Z393,Z393⟩,⟨(R u30 Z1318 30),(R (R Z5374 u84 84) u96 96),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2047 u111 111),Z6793,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7432 u24 24),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4859 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1455 124),(R Z5691 u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2232 107),Z6940,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3439,Z7612,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,(R (R (R Z5078 u78 78) u84 84) u96 96),Z928,Z928⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z7196,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,(R Z4165 u78 78),Z292,Z292⟩,⟨(R u23 Z1159 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1949,Z6542,Z1949,Z1949⟩,⟨Z2770,(R (R Z7341 u16 16) u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),(R Z4566 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z5454 u96 96),Z1348,Z1348⟩,⟨Z2065,(R Z6822 u24 24),Z2065,Z2065⟩,⟨(R u30 Z3167 30),Z7474,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z610,(R Z4910 u78 78),Z610,Z610⟩,⟨Z1509,(R Z5738 u112 112),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6976 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3512,(R Z7645 u24 24),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R Z7678 u24 24),(R u65 Z25 65)⟩,⟨(R u30 Z688 30),(R Z4964 u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1533 30),(R (R Z5775 u96 96) u120 120),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2331 45),(R Z7054 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3874,Z182,Z182⟩,⟨Z999,(R Z5116 u78 78),Z999,Z999⟩,⟨(R u107 Z1828 107),(R (R Z6246 u16 16) u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z7274,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨Z1276,(R Z5256 u126 126),Z1276,Z1276⟩,⟨Z1981,(R Z6732 u16 16),Z1981,Z1981⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7385 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z501,(R Z4751 u78 78),Z501,Z501⟩,⟨Z1391,(R Z5603 u112 112),Z1391,Z1391⟩,⟨Z2170,Z6863,Z2170,Z2170⟩,⟨Z3337,Z7517,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z7806,(R u1 Z42 1)⟩,⟨Z767,(R Z5014 u96 96),Z767,Z767⟩,⟨Z1578,(R (R Z5855 u112 112) u126 126),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7111 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z5134 u78 78) u120 120),Z1093,Z1093⟩,⟨Z1870,(R Z6354 u24 24),Z1870,Z1870⟩,⟨(R u124 Z2662 124),(R Z7305 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z381,(R Z4473 u96 96),Z381,Z381⟩,⟨Z1305,(R Z5316 u84 84),Z1305,Z1305⟩,⟨Z2017,(R Z6774 u16 16),Z2017,Z2017⟩,⟨Z2971,(R Z7411 u24 24),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4789 u84 84) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1421,Z5655,Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z6913,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3395,Z7559,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5063 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6007,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7175 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,(R Z4143 u78 78),Z268,Z268⟩,⟨Z1128,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1128,Z1128⟩,⟨Z1890,(R Z6466 u24 24),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7326 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z397,Z4524,Z397,Z397⟩,⟨Z1322,(R (R (R Z5378 u84 84) u96 96) u120 120),Z1322,Z1322⟩,⟨Z2051,Z6800,Z2051,Z2051⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7440,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z592,(R (R Z4864 u96 96) u120 120),Z592,Z592⟩,⟨(R u30 Z1468 30),(R Z5708 u96 96),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2242,Z6953,Z2242,Z2242⟩,⟨Z3463,Z7619,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,⟨(R Z933 u84 84),(R (R Z5082 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1775,(R Z6122 u24 24),Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z7203 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4169 u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1163 23),(R (R Z5179 u78 78) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z7351 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4574 u96 96) u120 120),Z459,Z459⟩,⟨(R Z1356 u94 94),(R Z5466 u96 96),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2069,(R Z6826 u24 24),Z2069,Z2069⟩,⟨(R u128 (R u127 Z3239 127) 128),Z7479,(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨Z615,(R Z4914 u78 78),Z615,Z615⟩,⟨(R Z1515 u94 94),(R Z5753 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6980 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3536,(R Z7650 u24 24),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7664 u24 24),(R u1 Z5 1)⟩,⟨(R u45 Z628 45),Z4924,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1521 30),(R (R Z5759 u96 96) u126 126),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2316 109),Z7018,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z162,Z3829,Z162,Z162⟩,⟨Z982,(R Z5090 u78 78),Z982,Z982⟩,⟨Z1780,(R Z6186 u24 24),Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,(R (R Z4174 u78 78) u120 120),Z309,Z309⟩,⟨(R u23 Z1168 23),(R (R Z5198 u84 84) u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,⟨(R u23 Z2794 23),(R Z7360 u16 16),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z475,(R (R Z4584 u96 96) u126 126),Z475,Z475⟩,⟨Z1362,Z5475,Z1362,Z1362⟩,⟨(R (R Z2096 u112 112) u120 120),Z6835,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3317,(R Z7489 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7695,(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4993,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1538 30),Z5789,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2336 45),(R Z7063 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3980 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1011 u24 24),(R Z5121 u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1850,(R Z6270 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7288,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4270 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1284,(R Z5270 u96 96),Z1284,Z1284⟩,⟨Z1986,(R Z6748 u16 16),Z1986,Z1986⟩,⟨(R u49 Z2911 49),(R Z7393 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z509,(R Z4757 u78 78),Z509,Z509⟩,⟨(R Z1408 u123 123),(R Z5611 u96 96),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2178,Z6871,Z2178,Z2178⟩,⟨Z3357,Z7527,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,Z7825,(R u65 Z63 65)⟩,⟨(R Z776 u111 111),Z5023,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u23 Z1589 23),Z5954,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2496 49),Z7131,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4100,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1103 30),(R Z5141 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1877,Z6410,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R Z7313 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z386,Z4484,Z386,Z386⟩,⟨Z1310,(R Z5352 u84 84),Z1310,Z1310⟩,⟨Z2029,(R Z6781 u24 24),Z2029,Z2029⟩,⟨(R u124 Z2986 124),(R Z7424 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4826,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1434,(R Z5665 u96 96),Z1434,Z1434⟩,⟨(R u43 Z2222 43),(R Z6922 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3417,(R Z7570 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R (R Z5068 u78 78) u112 112),Z904,Z904⟩,⟨Z1745,(R Z6038 u16 16),Z1745,Z1745⟩,⟨(R u113 Z2518 113),(R Z7183 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z273,(R (R Z4150 u78 78) u96 96),Z273,Z273⟩,⟨Z1140,(R (R Z5161 u78 78) u120 120),Z1140,Z1140⟩,⟨(R u109 Z1925 109),(R Z6482 u24 24),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2745,(R (R Z7333 u16 16) u24 24),Z2745,Z2745⟩⟩,⟨⟨Z402,(R Z4548 u126 126),Z402,Z402⟩,⟨Z1335,(R (R Z5406 u84 84) u126 126),Z1335,Z1335⟩,⟨Z2057,Z6808,Z2057,Z2057⟩,⟨(R u45 Z3124 45),Z7449,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z599,(R (R Z4896 u112 112) u126 126),Z599,Z599⟩,⟨(R u30 Z1474 30),(R (R Z5713 u96 96) u120 120),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2249 43),Z6965,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3491,(R Z7633 u24 24),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7669 u24 24),(R u1 Z18 1)⟩,⟨(R u109 Z657 109),(R Z4935 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1526 30),(R (R Z5764 u96 96) u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2324 109),Z7027,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3845,Z166,Z166⟩,⟨(R Z986 u84 84),(R Z5094 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z1789 43),Z6210,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z7228 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4184 u78 78) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R Z5237 u96 96),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z1970,Z6682,Z1970,Z1970⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7375 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z484,(R Z4636 u120 120),Z484,Z484⟩,⟨Z1382,(R (R Z5501 u112 112) u126 126),Z1382,Z1382⟩,⟨Z2102,Z6843,Z2102,Z2102⟩,⟨Z3322,(R Z7502 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7746,Z35⟩,⟨Z752,(R Z5002 u96 96),Z752,Z752⟩,⟨(R u30 Z1544 30),(R Z5797 u112 112),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2360 109),Z7078,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1067,(R Z5127 u78 78),Z1067,Z1067⟩,⟨Z1861,(R Z6282 u16 16),Z1861,Z1861⟩,⟨Z2628,(R Z7296 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z357,(R (R Z4294 u84 84) u112 112),Z357,Z357⟩,⟨Z1292,(R (R Z5275 u96 96) u126 126),Z1292,Z1292⟩,⟨Z1990,(R Z6764 u16 16),Z1990,Z1990⟩,⟨(R Z2942 u123 123),Z7400,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4761 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1412 u123 123),(R Z5630 u126 126),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2199,Z6876,Z2199,Z2199⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7835,(R u65 Z67 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5049 u112 112) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u127 Z1614 127),Z5978,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2506 113),Z7159,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,(R (R Z4126 u78 78) u84 84),Z249,Z249⟩,⟨(R u30 Z1113 30),(R (R Z5146 u78 78) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1883,Z6430,Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z7317 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z390,(R Z4506 u126 126),Z390,Z390⟩,⟨(R u30 Z1314 30),(R (R Z5363 u84 84) u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2043 u111 111),Z6788,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2997 u126 126),(R Z7429 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z579,(R Z4847 u126 126),Z579,Z579⟩,⟨Z1442,(R (R Z5670 u96 96) u126 126),Z1442,Z1442⟩,⟨(R u107 Z2226 107),(R Z6930 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3434,(R Z7574 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R (R Z5075 u78 78) u84 84),Z908,Z908⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7190 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,(R Z4158 u78 78),Z285,Z285⟩,⟨(R Z1145 u94 94),(R (R Z5167 u78 78) u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1939,Z6506,Z1939,Z1939⟩,⟨Z2756,(R (R Z7338 u16 16) u24 24),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z414 1),(R Z4560 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R Z5441 u126 126),Z1342,Z1342⟩,⟨Z2061,(R Z6818 u24 24),Z2061,Z2061⟩,⟨(R u109 Z3150 109),Z7466,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z606,(R Z4906 u78 78),Z606,Z606⟩,⟨Z1505,Z5725,Z1505,Z1505⟩,⟨(R u107 Z2272 107),(R Z6972 u24 24),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3498,(R Z7640 u24 24),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R Z7674 u24 24),(R u65 Z22 65)⟩,⟨(R u109 Z664 109),(R (R Z4947 u84 84) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1530 30),(R (R Z5770 u96 96) u120 120),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7032,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z993,(R (R Z5098 u78 78) u120 120),Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z6234 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z7238,Z2574,Z2574⟩⟩,⟨⟨Z333,Z4212,Z333,Z333⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5247,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z1976,Z6725,Z1976,Z1976⟩,⟨Z2852,(R Z7381 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z495,(R Z4741 u96 96),Z495,Z495⟩,⟨Z1387,(R Z5596 u126 126),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3326,(R Z7508 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7797,(R u1 Z39 1)⟩,⟨Z758,(R Z5010 u126 126),Z758,Z758⟩,⟨(R u23 Z1574 23),(R (R Z5830 u112 112) u126 126),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7102,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4044 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),(R Z5131 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1866,(R Z6302 u24 24),Z1866,Z1866⟩,⟨(R Z2650 u60 60),(R Z7302 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4430 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1301,(R Z5301 u126 126),Z1301,Z1301⟩,⟨Z1994,(R Z6769 u16 16),Z1994,Z1994⟩,⟨Z2965,Z7407,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4766 u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,(R (R Z5645 u112 112) u126 126),Z1416,Z1416⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,⟨Z3392,Z7555,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7844,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6002,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z7167,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,(R Z4138 u78 78),Z258,Z258⟩,⟨Z1124,(R (R Z5151 u78 78) u96 96),Z1124,Z1124⟩,⟨Z1887,(R Z6450 u24 24),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7322 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z394,(R Z4514 u96 96),Z394,Z394⟩,⟨(R u30 Z1319 30),(R (R Z5375 u84 84) u96 96),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2048 u111 111),(R Z6794 u24 24),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u124 Z3093 124),Z7434,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z589,(R Z4861 u96 96),Z589,Z589⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5696 u126 126),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u107 Z2234 107),Z6941,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z930 u84 84),(R (R Z5079 u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1772,Z6086,Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z7197,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4166 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z5174 u78 78) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1950,Z6546,Z1950,Z1950⟩,⟨Z2779,(R Z7343 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R Z4568 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R Z5462 u126 126),Z1353,Z1353⟩,⟨Z2066,(R Z6823 u24 24),Z2066,Z2066⟩,⟨(R u30 Z3176 30),Z7475,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z612,(R (R Z4911 u78 78) u96 96),Z612,Z612⟩,⟨Z1510,(R Z5741 u126 126),Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R Z6977 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3517,(R Z7646 u24 24),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R Z7679 u24 24),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R Z4981 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1534 30),(R (R Z5777 u96 96) u126 126),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2332 45),(R (R Z7056 u16 16) u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨Z1003,(R (R Z5117 u78 78) u96 96),Z1003,Z1003⟩,⟨(R u107 Z1830 107),(R Z6250 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7279,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4224,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1278,(R Z5258 u96 96),Z1278,Z1278⟩,⟨Z1982,(R Z6736 u24 24),Z1982,Z1982⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7386 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4752 u78 78) u84 84),Z505,Z505⟩,⟨Z1394,(R Z5606 u126 126),Z1394,Z1394⟩,⟨Z2173,Z6865,Z2173,Z2173⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,Z7808,(R u1 Z43 1)⟩,⟨(R Z772 u111 111),(R Z5015 u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u23 Z1580 23),(R (R Z5858 u120 120) u126 126),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7112 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),(R (R Z5136 u78 78) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1873,Z6374,Z1873,Z1873⟩,⟨(R u124 Z2668 124),(R Z7307 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,(R Z4474 u96 96),Z382,Z382⟩,⟨Z1306,(R (R Z5317 u84 84) u96 96),Z1306,Z1306⟩,⟨Z2018,(R Z6775 u16 16),Z2018,Z2018⟩,⟨(R Z2972 u60 60),Z7417,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4793 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1424,(R Z5658 u112 112),Z1424,Z1424⟩,⟨(R u43 Z2213 43),(R Z6917 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3397,Z7562,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6010,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7176 u16 16) u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,(R Z4144 u78 78),Z269,Z269⟩,⟨Z1131,(R Z5157 u78 78),Z1131,Z1131⟩,⟨(R u45 Z1892 45),(R Z6470 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z7327 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z398,(R Z4540 u120 120),Z398,Z398⟩,⟨(R u30 Z1324 30),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2052,Z6801,Z2052,Z2052⟩,⟨(R u124 Z3098 124),Z7442,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z593,(R (R Z4866 u96 96) u126 126),Z593,Z593⟩,⟨(R u30 Z1470 30),(R Z5709 u96 96),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2243 43),Z6954,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3464,Z7620,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z158,Z3817,Z158,Z158⟩,⟨Z934,(R (R (R Z5083 u78 78) u84 84) u112 112),Z934,Z934⟩,⟨Z1776,(R Z6170 u16 16),Z1776,Z1776⟩,⟨(R u49 Z2531 49),Z7205,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4170 u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z5181 u78 78) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1959,Z6614,Z1959,Z1959⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7354 u16 16),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z463,(R (R Z4576 u96 96) u120 120),Z463,Z463⟩,⟨(R Z1358 u94 94),(R Z5467 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2076,(R Z6827 u24 24),Z2076,Z2076⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7480,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨Z616,(R Z4915 u78 78),Z616,Z616⟩,⟨(R Z1516 u94 94),(R Z5754 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),Z6987,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3540,(R Z7660 u24 24),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R Z7665 u24 24),(R u1 Z8 1)⟩,⟨(R u45 Z631 45),Z4926,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1522 30),(R Z5761 u96 96),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2317 109),Z7022,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5091 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1781,Z6190,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7215 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4175 u78 78) u120 120),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5206 u84 84) u126 126),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z1967,Z6658,Z1967,Z1967⟩,⟨(R u23 Z2797 23),(R Z7371 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z478,Z4600,Z478,Z478⟩,⟨Z1364,(R Z5479 u126 126),Z1364,Z1364⟩,⟨(R (R Z2099 u112 112) u120 120),Z6840,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7714,(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z4994,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1539 30),Z5790,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u45 Z2337 45),(R Z7064 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3984,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1014 u24 24),(R (R Z5122 u78 78) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1853,(R Z6274 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7293 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4274 u84 84) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1286,(R Z5271 u96 96),Z1286,Z1286⟩,⟨Z1987,(R Z6752 u24 24),Z1987,Z1987⟩,⟨(R u113 Z2924 113),(R Z7395 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4758 u78 78) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1409 u123 123),(R (R Z5612 u96 96) u112 112),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2195,Z6872,Z2195,Z2195⟩,⟨Z3359,Z7528,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,Z7827,(R u65 Z64 65)⟩,⟨Z808,(R Z5034 u126 126),Z808,Z808⟩,⟨(R Z1595 u63 63),Z5962,(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R u49 Z2499 49),Z7152,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1104 30),(R Z5142 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1878,Z6418,Z1878,Z1878⟩,⟨(R u49 Z2693 49),(R Z7314 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z387,Z4492,Z387,Z387⟩,⟨Z1311,(R (R Z5353 u84 84) u96 96),Z1311,Z1311⟩,⟨Z2032,Z6782,Z2032,Z2032⟩,⟨(R u124 Z2987 124),(R Z7426 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4828 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1435 u60 60),(R Z5666 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2223 43),(R Z6926 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3418,(R Z7571 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,(R (R Z5069 u78 78) u120 120),Z905,Z905⟩,⟨Z1746,Z6046,Z1746,Z1746⟩,⟨(R u113 Z2519 113),(R Z7184 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,(R (R Z4151 u78 78) u96 96),Z276,Z276⟩,⟨(R Z1142 u94 94),(R (R Z5163 u78 78) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1930 109),(R Z6486 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,(R (R Z7335 u16 16) u24 24),Z2748,Z2748⟩⟩,⟨⟨Z403,(R Z4554 u96 96),Z403,Z403⟩,⟨Z1336,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1336,Z1336⟩,⟨Z2058,Z6811,Z2058,Z2058⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7450,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z602,(R (R Z4899 u120 120) u126 126),Z602,Z602⟩,⟨(R u30 Z1475 30),(R (R Z5715 u96 96) u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2251 43),Z6966,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3493,(R Z7637 u24 24),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R Z7670 u24 24),(R u65 Z19 65)⟩,⟨(R u109 Z659 109),(R Z4941 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1527 30),(R (R Z5766 u96 96) u126 126),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2325 109),Z7028,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z167,Z3847,Z167,Z167⟩,⟨(R Z988 u87 87),(R Z5095 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1792 43),Z6218,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R Z7232 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,(R Z4192 u84 84),Z328,Z328⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5242 u112 112),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1972,Z6694,Z1972,Z1972⟩,⟨Z2841,(R Z7377 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z485,(R Z4668 u126 126),Z485,Z485⟩,⟨Z1383,(R (R Z5504 u120 120) u126 126),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6844,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3323,(R Z7504 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7754,(R u1 Z36 1)⟩,⟨Z753,Z5003,Z753,Z753⟩,⟨(R u30 Z1545 30),(R (R Z5809 u112 112) u126 126),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7083 u24 24),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4012 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1076,(R (R Z5128 u78 78) u96 96),Z1076,Z1076⟩,⟨Z1862,(R Z6285 u16 16),Z1862,Z1862⟩,⟨Z2635,(R Z7297 u16 16),Z2635,Z2635⟩⟩,⟨⟨Z360,(R Z4330 u96 96),Z360,Z360⟩,⟨Z1293,Z5277,Z1293,Z1293⟩,⟨Z1991,(R Z6765 u16 16),Z1991,Z1991⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R Z4762 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,(R Z5636 u126 126),Z1413,Z1413⟩,⟨Z2201,Z6878,Z2201,Z2201⟩,⟨Z3376,Z7552,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7837,(R u65 Z68 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5052 u120 120) u126 126),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u127 Z1617 127),(R Z5982 u24 24),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2507 113),Z7160,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,(R (R Z4128 u78 78) u84 84),Z255,Z255⟩,⟨Z1114,(R (R Z5148 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1884,Z6434,Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7318 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,(R Z4507 u126 126),Z391,Z391⟩,⟨Z1316,(R (R Z5371 u84 84) u126 126),Z1316,Z1316⟩,⟨(R Z2044 u111 111),Z6789,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7430 u24 24),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4849 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1443 124),(R Z5678 u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u107 Z2228 107),Z6933,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3436,(R Z7575 u24 24),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,(R (R Z5076 u78 78) u84 84),Z926,Z926⟩,⟨Z1768,Z6062,Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z7191,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,(R Z4160 u78 78),Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z5168 u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1943,Z6518,Z1943,Z1943⟩,⟨Z2757,(R (R Z7339 u16 16) u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),(R Z4562 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5444 u96 96),Z1343,Z1343⟩,⟨Z2063,(R Z6819 u24 24),Z2063,Z2063⟩,⟨(R u109 Z3151 109),Z7469,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z608,(R Z4908 u78 78),Z608,Z608⟩,⟨Z1506,(R Z5728 u120 120),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6974 u24 24),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3500,(R Z7641 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7675 u24 24),(R u65 Z23 65)⟩,⟨(R Z665 u78 78),(R (R Z4950 u84 84) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1531 30),(R (R Z5772 u96 96) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨Z2329,(R Z7037 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z997,(R (R Z5100 u78 78) u126 126),Z997,Z997⟩,⟨(R u107 Z1819 107),(R Z6238 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z7246,Z2575,Z2575⟩⟩,⟨⟨Z335,(R Z4214 u96 96),Z335,Z335⟩,⟨Z1254,(R Z5248 u96 96),Z1254,Z1254⟩,⟨Z1979,Z6726,Z1979,Z1979⟩,⟨(R Z2861 u64 64),(R Z7383 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z499,Z4745,Z499,Z499⟩,⟨Z1388,(R Z5598 u96 96),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6857,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3327,(R Z7509 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7798,(R u1 Z40 1)⟩,⟨Z762,(R Z5012 u96 96),Z762,Z762⟩,⟨Z1575,(R (R Z5833 u120 120) u126 126),Z1575,Z1575⟩,⟨(R Z2456 u64 64),Z7104,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4050 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),(R Z5132 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1867,Z6306,Z1867,Z1867⟩,⟨Z2651,(R Z7303 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4432 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1302,(R (R Z5305 u112 112) u126 126),Z1302,Z1302⟩,⟨Z1995,(R Z6772 u16 16),Z1995,Z1995⟩,⟨(R Z2968 u60 60),Z7408,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4774 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,(R (R Z5648 u120 120) u126 126),Z1418,Z1418⟩,⟨Z2205,(R Z6905 u24 24),Z2205,Z2205⟩,⟨Z3393,Z7557,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z7849,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6005,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z7168,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,(R Z4140 u78 78),Z262,Z262⟩,⟨Z1125,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1125,Z1125⟩,⟨Z1888,(R Z6454 u24 24),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7324 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R Z4516 u96 96),Z395,Z395⟩,⟨(R u30 Z1320 30),(R (R Z5376 u84 84) u96 96),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2049,Z6795,Z2049,Z2049⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7438,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4862 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,(R (R Z5700 u112 112) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z6942,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3454,Z7614,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨(R Z931 u84 84),(R (R Z5080 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1773,Z6094,Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z7198,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4167 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),(R (R Z5176 u78 78) u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1953,Z6554,Z1953,Z1953⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7345 u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4570 u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u94 94),(R Z5464 u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2067,(R Z6824 u24 24),Z2067,Z2067⟩,⟨(R u30 Z3177 30),Z7476,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨Z613,(R Z4912 u78 78),Z613,Z613⟩,⟨(R Z1513 u94 94),(R (R Z5745 u112 112) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6978 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3521,(R Z7647 u24 24),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7680 u24 24),(R u65 Z27 65)⟩,⟨Z724,Z4985,Z724,Z724⟩,⟨(R u30 Z1535 30),(R (R (R Z5779 u96 96) u112 112) u120 120),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2333 45),(R Z7060 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1004,(R Z5118 u78 78),Z1004,Z1004⟩,⟨Z1833,(R Z6254 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7283,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z4232,Z348,Z348⟩,⟨Z1279,(R Z5266 u126 126),Z1279,Z1279⟩,⟨Z1983,Z6738,Z1983,Z1983⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7388 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4753 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R Z5608 u96 96),Z1397,Z1397⟩,⟨Z2175,Z6867,Z2175,Z2175⟩,⟨Z3341,Z7523,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7819,(R u1 Z44 1)⟩,⟨(R Z773 u111 111),(R (R Z5016 u96 96) u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u23 Z1583 23),(R (R (R Z5864 u112 112) u120 120) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7113 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R (R Z5138 u78 78) u96 96),Z1095,Z1095⟩,⟨Z1874,Z6386,Z1874,Z1874⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7308 u16 16) u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z383,(R Z4475 u96 96),Z383,Z383⟩,⟨Z1307,(R (R Z5325 u84 84) u126 126),Z1307,Z1307⟩,⟨Z2020,(R Z6777 u16 16),Z2020,Z2020⟩,⟨(R u124 Z2975 124),Z7418,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4797 u84 84) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1425,(R Z5661 u126 126),Z1425,Z1425⟩,⟨(R u43 Z2214 43),(R Z6918 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3399,Z7564,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7177 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,(R Z4146 u78 78),Z270,Z270⟩,⟨Z1133,(R Z5158 u78 78),Z1133,Z1133⟩,⟨Z1913,(R Z6473 u24 24),Z1913,Z1913⟩,⟨Z2734,(R Z7328 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z399,(R Z4545 u126 126),Z399,Z399⟩,⟨(R u30 Z1325 30),(R Z5384 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,Z6802,Z2054,Z2054⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7445,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z594,Z4870,Z594,Z594⟩,⟨(R u30 Z1471 30),(R Z5710 u96 96),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2244 43),Z6955,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3467,Z7621,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z936,(R (R (R Z5084 u78 78) u84 84) u120 120),Z936,Z936⟩,⟨Z1777,Z6174,Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z7209,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4171 u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1165 23),(R (R (R Z5183 u78 78) u112 112) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1962,Z6630,Z1962,Z1962⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7356 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4581 u96 96) u126 126),Z471,Z471⟩,⟨(R Z1359 u94 94),(R (R Z5468 u96 96) u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2079,Z6829,Z2079,Z2079⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7481,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z617,(R (R Z4916 u78 78) u112 112),Z617,Z617⟩,⟨(R Z1517 u94 94),(R Z5755 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),Z7011,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3542,(R Z7661 u24 24),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39250 ok39250)
