import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s14532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6494019602851450667020) (lf 90117) (lf 90117)) (lf 97318390243469) (lf 14832804045) (lf 86869740339224)) (node (node (lf 10403029131) (lf 855765300040679444) (lf 10403029131) (lf 10403029131)) (lf 8389140539) (lf 110016382146554406048989228) (lf 7516979228)) (node (node (lf 114908697059469) (lf 801730901410463780) (lf 114908697059469) (lf 114908697059469)) (lf 114912455614601) (lf 3359007) (lf 927851479636181056)) (node (lf 855771900802187414) (lf 62127843418185) (lf 13086654492) (lf 720654014831771656))) (node (node (node (lf 1089541) (lf 936825695286984716) (lf 1089541) (lf 1089541)) (lf 4228259855) (lf 1876131) (lf 86864908501020)) (node (node (lf 81000834017446539126980612) (lf 765703206855852070) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11658900736126495391788) (lf 62129856913489) (lf 94562295382060)) (node (node (lf 7674638256168252850316) (lf 7674638261661448142890) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100344827939109294114947140) (lf 3440961) (lf 950352988990685192)) (node (lf 10773348923200854310916) (lf 1745107) (lf 107214866481210) (lf 7231862342004387381256))) (node (node (node (lf 11074117765) (lf 1062937482520002574) (lf 11074117765) (lf 11074117765)) (lf 92487031319406406334308386) (lf 15906676901) (lf 113254932578332)) (node (node (lf 2080514063) (lf 96767761514544) (lf 2080514063) (lf 2080514063)) (lf 1630403) (lf 13724904574675183108148) (lf 102261024309300)) (node (node (lf 116558232961156) (lf 8707746005082144538672) (lf 116558232961156) (lf 116558232961156)) (lf 121509793800333) (lf 3318163) (lf 14161281128)) (node (lf 1450121) (lf 1728663) (lf 79168327090192) (lf 8707800026287440527368))) (node (node (node (lf 7305658333200028598407) (lf 8781532962685419290638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1531963) (lf 1621357445551784008) (lf 113254932676636)) (node (node (lf 1187857) (lf 130852622024808) (lf 1187857) (lf 1187857)) (lf 8412670172895966150788) (lf 3350935) (lf 102262903357494)) (node (node (lf 10671579275) (lf 8707746012778725933118) (lf 10671579275) (lf 10671579275)) (lf 131405532717199) (lf 3482023) (lf 116010288742448)) (node (lf 7315234859) (lf 1728715) (lf 79171280175120) (lf 855771899526365196)))) (node (node (node (node (lf 1106053) (lf 8707628891700623392780) (lf 1106053) (lf 1106053)) (lf 792728653582860428) (lf 778271) (lf 116553870114840)) (node (node (lf 11476787339) (lf 1062930883705405460) (lf 11476787339) (lf 11476787339)) (lf 8389091373) (lf 130307833233580) (lf 86869740519454)) (node (node (lf 97317584773263) (lf 8781532974780047196196) (lf 97317584773263) (lf 97317584773263)) (lf 110514207752328) (lf 3178789) (lf 112156629106752)) (node (lf 1319070) (lf 62128917192777) (lf 13086752796) (lf 8781289765007005958152))) (node (node (node (lf 4630585349) (lf 1062926485121990668) (lf 4630585349) (lf 4630585349)) (lf 7449600039) (lf 1990891) (lf 918821190502694940)) (node (node (lf 95117487743115) (lf 1071947981517602854) (lf 95117487743115) (lf 95117487743115)) (lf 4362592311) (lf 62129722695729) (lf 918828887084367916)) (node (node (lf 12013707411) (lf 792727000690589738) (lf 12013707411) (lf 12013707411)) (lf 114912724082885) (lf 3547567) (lf 950352989259120652)) (node (lf 15369347237) (lf 1744981) (lf 113262784528448) (lf 6494019600652427411464))) (node (node (node (lf 13221798021) (lf 6493992582353198022670) (lf 13221798021) (lf 13221798021)) (lf 133052920774802) (lf 7449944167) (lf 8321925148)) (node (node (lf 113809185431691) (lf 855781796473192498) (lf 113809185431691) (lf 113809185431691)) (lf 97926681079912863791333380) (lf 16846250171) (lf 113254932676660)) (node (node (lf 3691192343) (lf 8707800048277673082928) (lf 3691192343) (lf 3691192343)) (lf 8117504253868195217548) (lf 3473761) (lf 950352991003951142)) (node (lf 102815948431499) (lf 5973385289) (lf 954842291477118992) (lf 8781713103371979554824))) (node (node (node (lf 9731907719) (lf 738678309751390228) (lf 9731907719) (lf 9731907719)) (lf 105015911276715) (lf 15906726091) (lf 8322023452)) (node (node (lf 26939175854089) (lf 7674611236765148987428) (lf 26939175854089) (lf 26939175854089)) (lf 15503794375) (lf 3293449) (lf 8322023478)) (node (node (lf 837756402512576650) (lf 1062953973449588798) (lf 837756402512576650) (lf 837756402512576650)) (lf 1071971074416656526) (lf 3449251) (lf 14160920680)) (node (lf 3288702989) (lf 1663131) (lf 79173159616528) (lf 1062937482385784844)))) (node (node (node (node (lf 1138823) (lf 792710507210866700) (lf 1138823) (lf 1138823)) (lf 1062944631225090188) (lf 1585320401457348688) (lf 102262903357464)) (node (node (lf 7453250302387237781643) (lf 801730904363253796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8389140533) (lf 1957999) (lf 86869740535838)) (node (node (lf 97317584773261) (lf 90167738957860) (lf 97317584773261) (lf 97317584773261)) (lf 5302231115) (lf 3326245) (lf 116554675683392)) (node (lf 319523) (lf 114912858317001) (lf 116561319460892) (lf 792721504474628104))) (node (node (node (lf 2483200005) (lf 666610817961197582) (lf 2483200005) (lf 2483200005)) (lf 7583703085) (lf 7852597349) (lf 94561490010140)) (node (node (lf 112711552868493) (lf 882798996190953514) (lf 112711552868493) (lf 112711552868493)) (lf 4228341791) (lf 13577312605488510795824) (lf 94565516705836)) (node (node (lf 46731190542357) (lf 1071950177588068394) (lf 46731190542357) (lf 46731190542357)) (lf 130305886871693) (lf 3293509) (lf 950352989393338382)) (node (lf 1368229) (lf 121510330671253) (lf 13087244352) (lf 792708308187611144))) (node (node (node (lf 9597689991) (lf 8781388847497343172622) (lf 9597689991) (lf 9597689991)) (lf 7852171315) (lf 15503777959) (lf 6442893340)) (node (node (lf 113810124955787) (lf 936856485370658884) (lf 113810124955787) (lf 113810124955787)) (lf 112713432342661) (lf 2056431) (lf 8322023476)) (node (node (lf 1261021641035644936) (lf 1071953475720249392) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8707854109071898083468) (lf 3342691) (lf 950367284923760682)) (node (lf 1053944578930204834) (lf 5973286937) (lf 711647910256951312) (lf 6493893502061884063756))) (node (node (node (lf 13490004101) (lf 87970863284244) (lf 13490004101) (lf 13490004101)) (lf 1126004372998078634) (lf 16040943787) (lf 927853678659469340)) (node (node (lf 44531361882121) (lf 7231916400593078714404) (lf 44531361882121) (lf 44531361882121)) (lf 15503777927) (lf 3326221) (lf 116556554731574)) (node (node (lf 10551960982613777399822) (lf 1062963868517335120) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523156041) (lf 3416479) (lf 6051162634893771505672)) (node (lf 59926403915789) (lf 6510321741) (lf 4295196696) (lf 6272631652368769122316)))) (node (node (node (node (lf 1335435) (lf 7674701295563557027852) (lf 1335435) (lf 1335435)) (lf 7449485355) (lf 1892581) (lf 6442975256)) (node (node (lf 42334217674763) (lf 90170691747876) (lf 42334217674763) (lf 42334217674763)) (lf 8389042221) (lf 131407344877774) (lf 86867861569566)) (node (node (lf 114909770817673) (lf 91267250585638) (lf 114909770817673) (lf 114909770817673)) (lf 8634004080183119200394) (lf 3244349) (lf 8322416704)) (node (lf 1400995) (lf 114912791199888) (lf 13087244316) (lf 87970057977864))) (node (node (node (lf 10000343173) (lf 855771899660582926) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 7852564549) (lf 102258474123292)) (node (node (lf 918828891648401546) (lf 1071950180540858410) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362592305) (lf 16846315699) (lf 4295409716)) (node (node (lf 83418980840616371656237060) (lf 8707718983484380266544) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 130306960662733) (lf 3359055) (lf 116009886548010)) (node (lf 1368201) (lf 117112082825364) (lf 79169132363792) (lf 7674701293364533772296))) (node (node (node (lf 10134610055) (lf 7674647253467540111374) (lf 10134610055) (lf 10134610055)) (lf 7852171301) (lf 1621357445551800420) (lf 102261024309276)) (node (node (lf 927820697673220230) (lf 1062963872007028816) (lf 927820697673220230) (lf 927820697673220230)) (lf 8412670172896167502018) (lf 3162371) (lf 8322285620)) (node (node (lf 1261056275853246472) (lf 855781792715096114) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 100949364644900102929465358) (lf 3342701) (lf 1071972721200316458)) (node (lf 3288703019) (lf 1810643) (lf 79173159141392) (lf 738678309214519308))) (node (node (node (lf 1006739467) (lf 738671710534139924) (lf 1006739467) (lf 1006739467)) (lf 9224227823600260169882) (lf 68727060930667) (lf 113257214492700)) (node (node (lf 10035389090457605750792) (lf 8781442902787499622436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 44535120437257) (lf 3277077) (lf 102261024358458)) (node (node (lf 88521357582479) (lf 1071986461069115496) (lf 88521357582479) (lf 88521357582479)) (lf 62127843434569) (lf 13086457880) (lf 7231754255613330292744)) (node (lf 130304007577771) (lf 8389369941) (lf 6442680344) (lf 738667311682322444))))) (node (node (node (node (node (lf 90119) (lf 7231889365801174908940) (lf 90119) (lf 90119)) (lf 130304007577765) (lf 14832795852) (lf 94562295316504)) (node (node (lf 11476770955) (lf 8707718968091217477652) (lf 11476770955) (lf 11476770955)) (lf 3959857181) (lf 130307900154029) (lf 8322285596)) (node (node (lf 88520417992841) (lf 7231979450987862016036) (lf 88520417992841) (lf 88520417992841)) (lf 114912455598217) (lf 3440927) (lf 109957605818432)) (node (lf 855771900802187406) (lf 62128917192781) (lf 10939187228) (lf 6051171642093026263048))) (node (node (node (lf 872488965) (lf 8707800028486463782924) (lf 872488965) (lf 872488965)) (lf 4228210727) (lf 1925351) (lf 86865042718748)) (node (node (lf 81000834017453136398098442) (lf 792724804620124198) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 11658900732827557789724) (lf 62129856913457) (lf 94562295398444)) (node (node (lf 7674638256168252850312) (lf 792726999885283370) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100344827939109294114947084) (lf 3473729) (lf 116007604486152)) (node (lf 10773348927598900822020) (lf 1728707) (lf 107214866972730) (lf 7674584199774221926408))) (node (node (node (lf 13221601413) (lf 1071944681774759950) (lf 13221601413) (lf 13221601413)) (lf 92487031319405306755432466) (lf 15369543845) (lf 116553870114844)) (node (node (lf 5301739535) (lf 1062946279820984368) (lf 5301739535) (lf 5301739535)) (lf 1663171) (lf 2056427) (lf 102262903357492)) (node (node (lf 14228299908) (lf 8781532981377116962864) (lf 14228299908) (lf 14228299908)) (lf 130305886822541) (lf 3375457) (lf 129756533358700)) (node (lf 96768164659336) (lf 1630359) (lf 79168461307920) (lf 8781587002582412951560))) (node (node (node (lf 1122313) (lf 882783600075374606) (lf 1122313) (lf 1122313)) (lf 4228341811) (lf 7449976939) (lf 116553870213148)) (node (node (lf 9346855575561) (lf 1071986464424575084) (lf 9346855575561) (lf 9346855575561)) (lf 1630279) (lf 3547567) (lf 109955995140150)) (node (node (lf 12550660251) (lf 936853183077679166) (lf 12550660251) (lf 12550660251)) (lf 131405532684431) (lf 3506545) (lf 1062965522348212272)) (node (lf 3288703013) (lf 2056403) (lf 79172353916944) (lf 882793497290637324)))) (node (node (node (node (lf 1138821) (lf 8781415867995595816972) (lf 1138821) (lf 1138821)) (lf 1062946280693907620) (lf 12986944728738600517712) (lf 8321925144)) (node (node (lf 13624270987) (lf 747687708834709540) (lf 13624270987) (lf 13624270987)) (lf 8389091357) (lf 1067481769849749676) (lf 837756396002263070)) (node (node (lf 114909770817679) (lf 936838889426518052) (lf 114909770817679) (lf 114909770817679)) (lf 114362699792520) (lf 3227941) (lf 113256140750912)) (node (lf 10805821584) (lf 53331750363153) (lf 109964249595932) (lf 639585921662042120))) (node (node (node (lf 1409392645) (lf 8781713105571002810380) (lf 1409392645) (lf 1409392645)) (lf 7449403407) (lf 1925315) (lf 927828389891653660)) (node (node (lf 112709673787531) (lf 792727003643379754) (lf 112709673787531) (lf 112709673787531)) (lf 35738356211743) (lf 62129722499121) (lf 927836086473326636)) (node (node (lf 12013723795) (lf 8707718980185845383210) (lf 12013723795) (lf 12013723795)) (lf 130306155323595) (lf 3195205) (lf 950356287794053132)) (node (lf 1026915284114751620) (lf 64327135043605) (lf 10939531328) (lf 7674611221371986198536))) (node (node (node (lf 1105927) (lf 7010501416418004992014) (lf 1105927) (lf 1105927)) (lf 1089973376418857106) (lf 7047274535) (lf 102258474139676)) (node (node (lf 87420906365063) (lf 97867273240626) (lf 87420906365063) (lf 87420906365063)) (lf 97926681115941660810297348) (lf 8389566573) (lf 116553870213172)) (node (node (lf 3691241495) (lf 8781587024572645507120) (lf 3691241495) (lf 3691241495)) (lf 8707800064226900869260) (lf 3490145) (lf 950356289807319082)) (node (lf 129205167038635) (lf 5973385241) (lf 79171279880208) (lf 720654015100207116))) (node (node (node (lf 110510650499207) (lf 792721505279934484) (lf 110510650499207) (lf 110510650499207)) (lf 102816351084699) (lf 15906726059) (lf 109957605818396)) (node (node (lf 44531361898505) (lf 765702103586127908) (lf 44531361898505) (lf 44531361898505)) (lf 13490512007) (lf 3195149) (lf 109959484866614)) (node (node (lf 1946329101) (lf 8781587035567761784900) (lf 1946329101) (lf 1946329101)) (lf 1071971074416623758) (lf 3187075) (lf 129756532998252)) (node (lf 7315267629) (lf 2056347) (lf 86863432089624) (lf 1071944681640542220)))) (node (node (node (node (lf 1204359) (lf 8707655913298387664908) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 1585320401457315920) (lf 109955995140120)) (node (node (lf 1155085) (lf 855774099891798052) (lf 1155085) (lf 1155085)) (lf 8389140525) (lf 7584211023) (lf 837756396404949022)) (node (node (lf 114909770817677) (lf 8781713118765142343716) (lf 114909770817677) (lf 114909770817677)) (lf 13893214411) (lf 3359023) (lf 116555749425216)) (node (lf 417827) (lf 114912858316945) (lf 10939531292) (lf 855771899257929736))) (node (node (node (lf 4630683653) (lf 738678309348737038) (lf 4630683653) (lf 4630683653)) (lf 4362477585) (lf 7047258181) (lf 94562295316508)) (node (node (lf 112711552835717) (lf 936842191719497770) (lf 112711552835717) (lf 112711552835717)) (lf 4228309023) (lf 13577312604388730732592) (lf 94566322012204)) (node (node (lf 46732801155093) (lf 7674647272159237783600) (lf 46732801155093) (lf 46732801155093)) (lf 121510062301381) (lf 3342661) (lf 950352989795991572)) (node (lf 11208532105) (lf 120960574963908) (lf 113262784905294) (lf 8707655911099364409352))) (node (node (node (lf 10134560903) (lf 7231916388498450808846) (lf 10134560903) (lf 10134560903)) (lf 64324987412517) (lf 130857387475110) (lf 7516635164)) (node (node (lf 113810124955783) (lf 107762877792324) (lf 113810124955783) (lf 113810124955783)) (lf 125908377247941) (lf 2056383) (lf 112157702848564)) (node (node (lf 10330573011789929414664) (lf 96764808724528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1695823) (lf 3178857) (lf 950373881993625642)) (node (lf 1053936882281627786) (lf 761931) (lf 774698305040252944) (lf 7231763265011608305676))) (node (node (node (lf 13490069641) (lf 6567779561946705330196) (lf 13490069641) (lf 13490069641)) (lf 1126004372998078618) (lf 16846250155) (lf 112156629106716)) (node (node (lf 44533509398541) (lf 7674638258362913259556) (lf 44533509398541) (lf 44533509398541)) (lf 8486430125394151096454) (lf 3375377) (lf 8322285622)) (node (node (lf 10551960982613777367054) (lf 1071971067906293840) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412365) (lf 3383707) (lf 6272523563778688778248)) (node (lf 7315234829) (lf 8389402717) (lf 109955994845208) (lf 6493992581253686394892)))) (node (node (node (node (lf 1597579) (lf 7674728317161321299980) (lf 1597579) (lf 1597579)) (lf 4228259879) (lf 1925349) (lf 8322023448)) (node (node (lf 42333143965709) (lf 1062939682751217700) (lf 42333143965709) (lf 42333143965709)) (lf 8389042205) (lf 62129856946281) (lf 86869740617758)) (node (node (lf 114910844690577) (lf 1071947978564812838) (lf 114910844690577) (lf 114910844690577)) (lf 1679437) (lf 3277117) (lf 112158508449868)) (node (lf 1466531) (lf 114912791167120) (lf 107212987432990) (lf 6125057697579801018376))) (node (node (node (lf 11074084997) (lf 882793497424855054) (lf 11074084997) (lf 11074084997)) (lf 62126769446929) (lf 7852564517) (lf 4295393308)) (node (node (lf 918828891447050372) (lf 855780696961564720) (lf 918828891447050372) (lf 918828891447050372)) (lf 175926223028272) (lf 137455262646450) (lf 116553870131252)) (node (node (lf 10000416900) (lf 855780694008774704) (lf 10000416900) (lf 10000416900)) (lf 121510062301325) (lf 3457359) (lf 116010289201200)) (node (lf 1450149) (lf 729159) (lf 79172353589264) (lf 855758702970912776))) (node (node (node (lf 11208351879) (lf 801718806782558222) (lf 11208351879) (lf 11208351879)) (lf 7852171285) (lf 13282160193960349040712) (lf 102262903357468)) (node (node (lf 927828394321764490) (lf 1071971071261786192) (lf 927828394321764490) (lf 927828394321764490)) (lf 7822338331541218279556) (lf 3187075) (lf 8322416692)) (node (node (lf 2080612379) (lf 97864320352306) (lf 2080612379) (lf 2080612379)) (lf 100949364644900102929432590) (lf 3285391) (lf 116009886187562)) (node (lf 3020251173) (lf 1810635) (lf 837748699823554576) (lf 747685508469276684))) (node (node (node (lf 2885787659) (lf 7010555462912068419604) (lf 2885787659) (lf 2885787659)) (lf 4362559541) (lf 68727060930661) (lf 113258019799068)) (node (node (lf 79724190736521) (lf 792723702155706404) (lf 79724190736521) (lf 79724190736521)) (lf 57729259970569) (lf 3408153) (lf 102262903406650)) (node (node (lf 105014166282383) (lf 130849669234792) (lf 105014166282383) (lf 105014166282383)) (lf 62128917192783) (lf 13086752792) (lf 7674476113383164837896)) (node (lf 95119232770189) (lf 6241820701) (lf 7516422168) (lf 8707601870102859120652))))) (node (node (node (node (node (lf 155659) (lf 7674611223571009454092) (lf 155659) (lf 155659)) (lf 130304007577741) (lf 794719) (lf 94566321848344)) (node (node (lf 13624254603) (lf 8707800032884510294036) (lf 13624254603) (lf 13624254603)) (lf 8389091381) (lf 130307497500845) (lf 8322416668)) (node (node (lf 97316511015049) (lf 7674728330355460833316) (lf 97316511015049) (lf 97316511015049)) (lf 114362699792580) (lf 3473695) (lf 109958679560256)) (node (lf 855771900802154638) (lf 53331750395921) (lf 13086670876) (lf 6493893499862860808200))) (node (node (node (lf 1409359877) (lf 8781587004781436207116) (lf 1409359877) (lf 1409359877)) (lf 2886000655) (lf 1990887) (lf 86865713807388)) (node (node (lf 81000834017453136196747268) (lf 855775199403425830) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1564735) (lf 62129856716849) (lf 94566321930284)) (node (node (lf 7674638256168252833928) (lf 8707655929791062081578) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100344827939107644646129676) (lf 3506497) (lf 116009215295500)) (node (lf 88255274414894044026257412) (lf 1990867) (lf 109964249595968) (lf 8781388844198808289288))) (node (node (node (lf 11074183301) (lf 87970460631054) (lf 11074183301) (lf 11074183301)) (lf 133603213598867) (lf 129757741613220) (lf 6442876956)) (node (node (lf 5301854223) (lf 1071953479075741744) (lf 5301854223) (lf 5301854223)) (lf 1613893) (lf 2056379) (lf 109955995140148)) (node (node (lf 1237015) (lf 882802291773046832) (lf 1237015) (lf 1237015)) (lf 130306960629901) (lf 3408225) (lf 950352990869733412)) (node (lf 1400875) (lf 14094483606) (lf 837748699420655632) (lf 936823497069035528))) (node (node (node (lf 40133852274697) (lf 936826795603918862) (lf 40133852274697) (lf 40133852274697)) (lf 4228341803) (lf 16040960235) (lf 6442975260)) (node (node (lf 26939175854093) (lf 7674593222366639472676) (lf 26939175854093) (lf 26939175854093)) (lf 5302198343) (lf 3211529) (lf 6442975286)) (node (node (lf 12550627475) (lf 8707800055974254477374) (lf 12550627475) (lf 12550627475)) (lf 1071971074416656582) (lf 3277173) (lf 116010288840752)) (node (lf 26941055082509) (lf 1728667) (lf 918813497142902800) (lf 936836692819181580)))) (node (node (node (node (lf 1204357) (lf 7231916387398939181068) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 12986944728738600517712) (lf 8321941528)) (node (node (lf 11476885643) (lf 765702107344224292) (lf 11476885643) (lf 11476885643)) (lf 4362510381) (lf 130307833036972) (lf 86865714003998)) (node (node (lf 114910844559503) (lf 8707800041680603316260) (lf 114910844559503) (lf 114910844559503)) (lf 114362699776136) (lf 3260709) (lf 113257214492736)) (node (lf 1319056) (lf 62127843385361) (lf 112163272884252) (lf 7674512142180183867400))) (node (node (node (lf 2483134469) (lf 1071933684913651724) (lf 2483134469) (lf 2483134469)) (lf 11142328850567661961230) (lf 8929278100447367282850) (lf 86867861291036)) (node (node (lf 95117487743109) (lf 801734202898137130) (lf 95117487743109) (lf 95117487743109)) (lf 4362592287) (lf 62129454063665) (lf 954857684640202796)) (node (node (lf 1220629) (lf 8707800044979138199594) (lf 1220629) (lf 1220629)) (lf 114912724082829) (lf 3227973) (lf 1062965519932293132)) (node (lf 126455045701766) (lf 102762089264516544363790356) (lf 13087014976) (lf 7231916385199915925512))) (node (node (node (lf 1006706695) (lf 7231862345302922264590) (lf 1006706695) (lf 1006706695)) (lf 3557187621) (lf 16040911047) (lf 4295409692)) (node (node (lf 113809185431687) (lf 936853186835775550) (lf 113809185431687) (lf 113809185431687)) (lf 97926681115943859833552900) (lf 8389501021) (lf 6442975284)) (node (node (lf 10671546515) (lf 936845487301591088) (lf 10671546515) (lf 10671546515)) (lf 8707854109071898132620) (lf 3514795) (lf 950357389318963242)) (node (lf 129204227498123) (lf 6510288969) (lf 79172353622032) (lf 6051171644292049518604))) (node (node (node (lf 13490004103) (lf 801728704534691860) (lf 13490004103) (lf 13490004103)) (lf 138001260109995) (lf 16846282987) (lf 109958679560220)) (node (node (lf 44533509398543) (lf 8707628904894762926116) (lf 44533509398543) (lf 44533509398543)) (lf 15503843527) (lf 3244301) (lf 112158508154934)) (node (node (lf 10551960965571011592206) (lf 936856482417868868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1071970524325265550) (lf 3219847) (lf 5239505895649074839560)) (node (lf 3020201997) (lf 1126020867216195738) (lf 3489890328) (lf 87970326413324)))) (node (node (node (node (lf 1597575) (lf 8781442889593360089100) (lf 1597575) (lf 1597575)) (lf 3288686631) (lf 843877) (lf 112155286831128)) (node (node (lf 24740957888523) (lf 882795697656070180) (lf 24740957888523) (lf 24740957888523)) (lf 8389140509) (lf 16040943823) (lf 900806791725056030)) (node (node (lf 114910844559501) (lf 765703203903062054) (lf 114910844559501) (lf 114910844559501)) (lf 13758980235) (lf 3457327) (lf 7516979264)) (node (lf 1351843) (lf 114912858284177) (lf 13087014940) (lf 936836692550746120))) (node (node (node (lf 4630814725) (lf 765699907113009166) (lf 4630814725) (lf 4630814725)) (lf 7583834161) (lf 7047258149) (lf 94566321848348)) (node (node (lf 774698310208405636) (lf 93469226631210) (lf 774698310208405636) (lf 774698310208405636)) (lf 12819325087) (lf 1990771) (lf 94566322274348)) (node (node (lf 46732801187861) (lf 801737498480230448) (lf 46732801187861) (lf 46732801187861)) (lf 130306155323589) (lf 3391821) (lf 1062965520469164052)) (node (lf 1450151) (lf 990909030104334484) (lf 13087244384) (lf 7674647250169005228040))) (node (node (node (lf 11208302727) (lf 7674638246268285353998) (lf 11208302727) (lf 11208302727)) (lf 64324987412501) (lf 62129454243913) (lf 8321941532)) (node (node (lf 711647915559436422) (lf 1062957274937262148) (lf 711647915559436422) (lf 711647915559436422)) (lf 117111747289221) (lf 1958079) (lf 113258019799092)) (node (node (lf 1261056275853262868) (lf 8781713125362212110384) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 100949364644900102929465414) (lf 3211625) (lf 116009886089258)) (node (lf 1053944578863022218) (lf 761883) (lf 79169132593168) (lf 7674485122781442850828))) (node (node (node (lf 900799099506311300) (lf 7674584206371291693076) (lf 900799099506311300) (lf 900799099506311300)) (lf 1126004372998013082) (lf 15772246187) (lf 112158508154908)) (node (node (lf 44533509398537) (lf 792723701350400036) (lf 44533509398537) (lf 44533509398537)) (lf 1646665) (lf 3440913) (lf 8322416694)) (node (node (lf 86441664369572064459407374) (lf 8781713142954398154832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62127843434573) (lf 107212047613968) (lf 6493884492663606050824)) (node (lf 97318390292645) (lf 6510321693) (lf 112155286536216) (lf 7231862344203410636812)))) (node (node (node (node (lf 1597587) (lf 8707745985290935238668) (lf 1597587) (lf 1597587)) (lf 3288653839) (lf 1990885) (lf 116556554731544)) (node (node (lf 42334217805837) (lf 1071946882005975076) (lf 42334217805837) (lf 42334217805837)) (lf 8388976669) (lf 62129856946257) (lf 86868935573534)) (node (node (lf 6493974569610265067656) (lf 7010555475006696325162) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 44535388872717) (lf 3350935) (lf 116556554829908)) (node (lf 1351717) (lf 114912656949392) (lf 107212987924510) (lf 6493992579054663139336))) (node (node (node (lf 13221568645) (lf 936836692953399310) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 6778560549) (lf 109955995041820)) (node (node (lf 918828891648401540) (lf 882802294725836848) (lf 918828891648401540) (lf 918828891648401540)) (lf 565315) (lf 68727329169461) (lf 8321941556)) (node (node (lf 116558232961156) (lf 7674728336952530599984) (lf 116558232961156) (lf 116558232961156)) (lf 130306155323533) (lf 3391829) (lf 116011631378500)) (node (lf 11879620745) (lf 729111) (lf 79173158895632) (lf 8707718961494147710984))) (node (node (node (lf 13355835527) (lf 7231979438893234110478) (lf 13355835527) (lf 13355835527)) (lf 64324987297813) (lf 1621353597059760200) (lf 109955995140124)) (node (node (lf 927828394321764486) (lf 114359947657296) (lf 927828394321764486) (lf 927828394321764486)) (lf 8412634141899923931268) (lf 3260675) (lf 102258876825654)) (node (node (lf 3959676955) (lf 7674728344649111994430) (lf 3959676955) (lf 3959676955)) (lf 114912858267791) (lf 3375473) (lf 950367285326413872)) (node (lf 24741897609229) (lf 2056413) (lf 900799095143661584) (lf 765699906978791436))) (node (node (node (lf 5033271307) (lf 7674638249566820237332) (lf 5033271307) (lf 5033271307)) (lf 4362559533) (lf 68727060930637) (lf 116555749425180)) (node (node (lf 88520417992845) (lf 7674647265562168016932) (lf 88520417992845) (lf 88520417992845)) (lf 57729796874249) (lf 3424537) (lf 102262098362426)) (node (lf 105014031999119) (lf 62127843434513) (lf 13087146008) (lf 8707493781512778776584)) (node (lf 130303739125925) (lf 8389369933) (lf 8321728536) (lf 8781388846397831544844))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 765688909446594572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130303739076749) (lf 778319) (lf 4295393304)) (node (node (lf 10403045515) (lf 81371645935636) (lf 10403045515) (lf 10403045515)) (lf 3959791645) (lf 130307833233612) (lf 86865713987614)) (node (node (lf 114908697059465) (lf 882795693897973796) (lf 114908697059465) (lf 114908697059465)) (lf 936859236700815496) (lf 3522847) (lf 927853678659469376)) (node (lf 855771350710796430) (lf 62127843418129) (lf 107214866432028) (lf 7674485120582419595272))) (node (node (node (lf 2483101701) (lf 936825696092291084) (lf 2483101701) (lf 2483101701)) (lf 7449436199) (lf 1892547) (lf 900806791724777500)) (node (node (lf 81000834017453136398098436) (lf 936839992696242214) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 4362592315) (lf 62129722695761) (lf 900814488306450476)) (node (node (lf 10403094675) (lf 8781442906086034505770) (lf 10403094675) (lf 10403094675)) (lf 100344827939109294114897932) (lf 3522881) (lf 950349690724188172)) (node (lf 11611185285) (lf 1728659) (lf 112163272884288) (lf 7674593206973476683784))) (node (node (node (lf 13221666949) (lf 6125057700878335901710) (lf 13221666949) (lf 13221666949)) (lf 102266595197074) (lf 1892455) (lf 7516618780)) (node (node (lf 87420906365067) (lf 96767761612848) (lf 87420906365067) (lf 87420906365067)) (lf 46734412161093) (lf 16846315707) (lf 112155286831156)) (node (node (lf 2080579607) (lf 936845486496284720) (lf 2080579607) (lf 2080579607)) (lf 8707854109071898132676) (lf 3440993) (lf 950356289404665892)) (node (lf 3959791659) (lf 6510288981) (lf 79169132396560) (lf 1071931485487693832))) (node (node (node (lf 9740205138888510980100) (lf 1071934784022577166) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959840811) (lf 16846266603) (lf 7516717084)) (node (node (lf 44531361898509) (lf 6494019616045590200356) (lf 44531361898509) (lf 44531361898509)) (lf 13893181639) (lf 3227913) (lf 7516717110)) (node (node (lf 12550627467) (lf 104461390118974) (lf 12550627467) (lf 12550627467)) (lf 936862535504150670) (lf 3252619) (lf 129756532932712)) (node (lf 59926672416805) (lf 2056395) (lf 954842294161932304) (lf 87970326315020)))) (node (node (node (node (lf 1597573) (lf 7674638245168773726220) (lf 1597573) (lf 1597573)) (lf 1062946280693907596) (lf 1585320401457348696) (lf 102258876825624)) (node (node (lf 13624500363) (lf 792723705108496420) (lf 13624500363) (lf 13624500363)) (lf 4362510365) (lf 130307430383788) (lf 86867861487646)) (node (node (lf 114908697043081) (lf 8781587017975575740452) (lf 114908697043081) (lf 114908697043081)) (lf 1663051) (lf 3309861) (lf 113258019799104)) (node (lf 303139) (lf 62128917192721) (lf 113262784528412) (lf 738678308946083848))) (node (node (node (lf 4630618117) (lf 7674512145478718750734) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 7315726437) (lf 86869740339228)) (node (node (lf 112709673787525) (lf 855777398426681386) (lf 112709673787525) (lf 112709673787525)) (lf 4228341815) (lf 13577312605488510992464) (lf 94564442964012)) (node (node (lf 29139004497941) (lf 1062942977796407338) (lf 29139004497941) (lf 29139004497941)) (lf 130305886871749) (lf 3260741) (lf 116007872921612)) (node (lf 11879637157) (lf 102762974726248130400632852) (lf 13087146048) (lf 7674638242969750470664))) (node (node (node (lf 2617319431) (lf 7674584203072756809742) (lf 2617319431) (lf 2617319431)) (lf 3557187605) (lf 16040911015) (lf 109955995058204)) (node (node (lf 113810124972175) (lf 104464342908990) (lf 113810124972175) (lf 113810124972175)) (lf 117111747322053) (lf 14020088513050675347548) (lf 7516717108)) (node (node (lf 10671546503) (lf 1062946276331290672) (lf 10671546503) (lf 10671546503)) (lf 8707854107422429315212) (lf 3539297) (lf 950363986388828202)) (node (lf 837764100167843978) (lf 6510288921) (lf 79173158928400) (lf 6124958620587021942796))) (node (node (node (lf 9731907717) (lf 936836693356052500) (lf 9731907717) (lf 9731907717)) (lf 855786745484361882) (lf 16040943819) (lf 109959484866588)) (node (node (lf 26939175837705) (lf 8781415881189735350308) (lf 26939175837705) (lf 26939175837705)) (lf 13893165191) (lf 3293453) (lf 113258019799094)) (node (node (lf 10551960982613777399830) (lf 1071964470836527172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1712209) (lf 3391869) (lf 720652915320127496)) (node (lf 7315234853) (lf 6510321749) (lf 102258473926680) (lf 6125057699778824273932)))) (node (node (node (node (lf 1204363) (lf 7231979437793722482700) (lf 1204363) (lf 1204363)) (lf 3288686607) (lf 106994141370981130044981282) (lf 116553870213144)) (node (node (lf 42333143932939) (lf 936838893184614436) (lf 42333143932939) (lf 42333143932939)) (lf 3557138461) (lf 16040911055) (lf 918821190502973470)) (node (node (lf 97317584773257) (lf 792724801667334182) (lf 97317584773257) (lf 97317584773257)) (lf 13893197963) (lf 3162419) (lf 8322285632)) (node (lf 1368227) (lf 114912724066449) (lf 13087146012) (lf 1062937482117349384))) (node (node (node (lf 9463472261) (lf 792721504877281294) (lf 9463472261) (lf 9463472261)) (lf 7583703057) (lf 7315693605) (lf 3624304668)) (node (node (lf 918813498284261508) (lf 1062942981286101034) (lf 918813498284261508) (lf 918813498284261508)) (lf 12819316894) (lf 7852679219) (lf 94566322405420)) (node (node (lf 83418980840616371454885892) (lf 7674701315354766327856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 114912724033677) (lf 3457357) (lf 116009483894820)) (node (lf 11879637129) (lf 120960574963860) (lf 79166716444688) (lf 7231979435594699227144))) (node (node (node (lf 13355786375) (lf 792711606722494478) (lf 13355786375) (lf 13355786375)) (lf 3557072917) (lf 62129454227529) (lf 102258876825628)) (node (node (lf 7600770206283894702214) (lf 114359947558992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 125907840311429) (lf 16779165886) (lf 116556554731572)) (node (node (lf 1261056275853262856) (lf 1071953476122951728) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 100948774286038799349235726) (lf 3342697) (lf 1062965521945559082)) (node (lf 1417261) (lf 1007691) (lf 79169132609552) (lf 8781289767206029213708))) (node (node (node (lf 1138699) (lf 738671709728833556) (lf 1138699) (lf 1138699)) (lf 1126002723126591642) (lf 1941613) (lf 113256140750876)) (node (node (lf 10035389090457605750796) (lf 8707655926492527198244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 57729796874309) (lf 3522833) (lf 900822184887844922)) (node (node (lf 105014166282395) (lf 1062963869054238800) (lf 105014166282395) (lf 105014166282395)) (lf 53331750412361) (lf 107212047908880) (lf 7010393326728413020168)) (node (lf 97318390292621) (lf 6241820749) (lf 116553869918232) (lf 7674584201973245181964)))) (node (node (node (node (lf 7158066364012550996100) (lf 8781532961585907662860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7449485351) (lf 1876163) (lf 8322285592)) (node (node (lf 80999653353768227677749252) (lf 90170691846180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11658630516849915559964) (lf 62129856946225) (lf 837764092583641132)) (node (node (lf 7674638247921714299016) (lf 7231916403891613597738) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 59928551661581) (lf 3375425) (lf 8322416736)) (node (lf 10773348927599370608674) (lf 696403) (lf 13086752820) (lf 7010501413119470108680))) (node (node (node (lf 10000375941) (lf 87970460532750) (lf 10000375941) (lf 10000375941)) (lf 11879678096) (lf 15906676933) (lf 112155286732828)) (node (node (lf 1171471) (lf 936845490254381104) (lf 1171471) (lf 1171471)) (lf 1614019) (lf 13724936101522781798452) (lf 102258876825652)) (node (node (lf 14228299922) (lf 882802290967740464) (lf 14228299922) (lf 14228299922)) (lf 130306960629957) (lf 3473749) (lf 116012436684880)) (node (lf 1351817) (lf 1728711) (lf 711647907975233552) (lf 936823496263729160))) (node (node (node (lf 13356032135) (lf 7674728318260832927758) (lf 13356032135) (lf 13356032135)) (lf 34638307680295) (lf 1621357445551800392) (lf 112155286831132)) (node (node (lf 927828394254614662) (lf 129753110380648) (lf 927828394254614662) (lf 927828394254614662)) (lf 8412670170696942895236) (lf 3326211) (lf 102261024309302)) (node (node (lf 10671579283) (lf 882809987549134910) (lf 10671579283) (lf 10671579283)) (lf 131405666967695) (lf 3457393) (lf 950373882396278832)) (node (lf 3020251149) (lf 1810587) (lf 954842291477413904) (lf 792721504743063564))) (node (node (node (lf 9597722763) (lf 801722105317441556) (lf 9597722763) (lf 9597722763)) (lf 4362559517) (lf 68727060930605) (lf 116556554731548)) (node (node (lf 97316511015053) (lf 801730900605157412) (lf 97316511015053) (lf 97316511015053)) (lf 114912455614661) (lf 3522841) (lf 102262903668794)) (node (lf 720663361889681550) (lf 53331750395977) (lf 107212987154460) (lf 8781280757807751200776)) (node (lf 130303739125901) (lf 8389369885) (lf 86865713807384) (lf 7010510422517748121612))))))
set_option maxRecDepth 524288 in
private def p14532 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10b20b7c15b02dd1aa606081708d4f01fc05a4633898a135a301c2e706c9174e23e86ab064115b602182da8a770b942a042c787de0f1c1bf82c70ad914de02d81ac89f7267c206418b81c2062a209c44305c1102629d854886c30b9c1cc40b98c0610242e986af0d620e3c05c83610d4e019431983f50a6d0d8620983b30d5902e635986b10812174c31983610d5202e427d44138d5e10242e986b1071e104a191c3230d570f5c26746a387ce0d3a350c05100e9141629d85048ae700f401b834a84db09b41f644618112123a1b0c40903190c662308361063115c611b80f882db0fd4207815b0a8603740b644098d5e1024358838906f61a9c355853f80e6272229ac2c7073e0c8429a853e8adb0e7c22f8545081915ae0a6801e8ad30f3c121456786260d922b0c44f0359104e3508603079e0fbc09984130819156e23e84ae8aaf012422181aa8a830c441aa45378c061a8c0a480850d5d104e2a384fd1396180a204c6030d5e0f3c30189c50c66180c20485650a9a180c09786a088130ffc359440786260d9a195c32b07d9015e02b83c485a70b4c4d34405880a15a21eac40507a9068621e81a082e310240b84243880a104a0c9c19304850b2615e82c885970af416542cd857a0b320cfc18f033d06960c781a486af101c1ab4411880a10420bac40902e905b6204816c82e710240b9435b880e0d6a1aac40706a90d6620383588347063c0d144e78ace139a295c56d0a5514d62b085368a6715c429a45138ae6144a28ec51d0aad13e628e853289d3150427444df8ab613e212fc56b04bd001e26f800689bb1374003440b880a102a4e7c14b02df10240b74565879e1036202840c876710041d94033806615923dac1990f69142e0cc850a931b06644c649cd889e1322138c19904e106ae0ca81aa85b30afc16c42df857e0b7a25dc3a5097506b60cb81ac839f06640e743b587420ed218cc2c306310b6e15f82da85bb0afc16e42f385820bca0eac19903a907460cc81d083a706640e947a384821e8a125c19b049509260cd8248848f066c12349cb938a05524e4c2e7072a0c2a042c3cf080a055c2a5808489c7138c2a749c785ce0f124e2c1490d4515be202856e9387031c065801e935b11f446145018ae6140427b440f880a103a4bfc15b09ed05462a581508a73026c3f243ad85ce0e544d640af815e007a1cfc39f0759141e1fa815b0812141a247c199091d14a60a3815489ef10244bf43db8a5213da1dec5730a7105660cc83da82a305641de815087670e841d9455f8ac2157a28ac5610a2927060b18186937f0c4c1f649bd87d20d3a4cac995057526ee4ce82ba8a4f14a4293453b8ac214ea4bfc2b312fd26e615a898488170f341c4840a936f033c4c449b5874a0fb24d9c06502a515be1fa856e8a0f15bc0a3854f02de14a4283456987ea0f3c2b7854d82aa152e2a384fd8ad213f21eac51f0a4a15cc2a685010a9605bc1ea840e933f267c28049b186be12621dcc3a1077126be26282b509ad26b60678366876f0e8420083b693570e841db43b3859e0eca4d4c8c5114722ac11388a2934f0e841d949a58a9a152a4d1c409018205ca4d0c2350575267e2b98542875f0f2c1cf83ae933b152c2a685249337058c4c28273029a09222b7c3cf081d14f62b8856e89f7123404d847d0fd10ebe1d781550a7a15c427d49958a0215cc28f41a1806a0682285c083091d02f607f80b4817302e400580bc885f10bc28547c180b20f1228dc55b0a351efe0bd82b68f6b02240e945318a8214c23d5c2410f4609643e247a7886a1e823c6c129007e04ea3c3c44b08b9154e03d80a48a2f063c21d8259033d13ae03c80e5013d090612087aa89b71194244416582ce059400f44d98ada13aa12fc4d9000d09060ca824104c2136c23881d503621e9c044825e8483136c12087b503621e9c28b825e8a331104244451783621e9c0dd87af032a02244ca82708483090426dc1bb0f5e06c43d3821f0f85097e0dd87af043a1e1a120c1b10f4e090412f84d50f7110be2b38518848310bc0d887a703221e3412084b70f8910be0d887a70f7e112c28b84db0aa606ec3d78195043a087c3c387c3011211c40e981fd0f8212a42178458933311cc1f64565857a10e41d582cc8ab30cfc19783ec89ff15ac28b44e382ae138c27f42e1857e0b822a8c55b0ac913862708558882f105c27085508f1b1e343da82510f89265e160805d06c61134179478d8f1a1eaa4c8c46708d20fb23c6c9910f1a04a40ca824703761ebc13487b90362086c3d3499584d2086c3dc47ab837606c43d543db88d6074a1a8c2bf0092110c16f434b86a20f6c1a544ef8a8213ba296c4ed0ace14b24c9c5670a15264612d87c4891f11c40e9448d891a106c24744f389e603762b9850081b7036c00880dc90ef096412d8876931f023c1f6498d811211ac0ea47ab8f4e1ebc10a87aa899311c424c44c78992131c216446f930e061c236c161003d1186237846d07d9117e2b8853c882b118420a845e93170584048498985ce0c4c1c8836684e311c40ea426f84e20fac1374987829a057c0c349838812056c4c1498582c606024c1c2ab12fd260620283c707de103a4bfc14b02dd25f6202838f079e104a042c3cf08150206040808507d91e860c781a08ef31e8401680270ef11e863fa80230f41) (q (ReplayFast.packedGroup 6 0xeae0b0817e8597007c0b28a38804b009421882fb07560b2c295845c83e310dc0f88a10831f063c2ef42cd87061042133c2e513ad063e0c785e684bf153c29389a0831f0a542e44137879a0e242598563134a298204ec26304ce22ba04cc09904ae0964126887e81330264127825b12010266439825110f1025e07387de812b28040f981e10fe100ce24f8462800f09741d5818f08720af404b81a5012a001c26e84f909be00cc04e8136812b025404c82cd026d025e1d582bd0a121434287825f09be14c409b8097006528ae0148a2b00cd14be0af817e859b14bc1664169824e05a24e2c15b138928ae51581a09463056c51849fd94da03de4fe80f682830e9c1d0814094df013401180e300cd281e04481d48ff729bc3fd49c39386281c0a78186805700ac0b5809e94df078c0f781ed10251fee3fd81eb03e61fca3fdc8f703d21fea536c3f1070a10421aac55d0ac60ef44d2841104860f4c1dd83548ae3049c09d438b871a15c207cc38b01f1268615489a08f6b11ac3da4a4187ea103a23ac3f308210cbe1978a40811f11d4047499b94b6266a535c38b141115362a6824294d3152c0a9470d8faa03bc42a4705874e0e9412442ef86260bba380c7010e1a1c12380c3890e0105ce0a38172949f0f3c5274091862a0242533c47706f612c24dac38f048517764da85dd071e1c124dac38b0712178a2aac31306d114be26f852e8a5714ac2aa46b1818215c20aec15d0d6110b61898497085903e603280f8885b10b426389b48d63030435845018a021032386c3890e191c061bd870086ff0e0c1bf42b185621b72386c3770e190116022814094cb10dc0cf4a638a4a26945044a618712090a52fc14b055605ca52ec4d51199296e0cd819904dd296615689a094af22440b244078726101a211c42309111f0602e87c094ab014400f45d387fa174a529c233046a17a22b6c3370ad9294605f817292b313cc07c417192b205c229dc2ad0a0d0dc61b8853a8b7708cc11a85ba949f0fcc2074505851e196a267c43f05b10f5e0a38504864b133c1eb8324864714cc29e8322949b1364272495989e603da282c23312b10d661ba80c502ea14141ac4a4b80e60c2a51ec4191479292603f805101a9104e0248412811f023c0ea4a47832a06641044a4582520922521c12904e5290621f8469090d28fe2358486947b108c2434a3b8406123220ec41d0852121a51cc1c904e90bbe177836c86ff0dcc386436186120d84186432787e20dfc19342e1887e0b824cac4c5131e09d2193c2fb064d259e2a589f886b3124c1ac495981820ab44ca8172910323dc0ed89248b0b0b041d183c484ab2564440825512cd160e2c28583003d268e0a489a28177020c05d41cf8112073a0d0c18f034128de2148425093212e426b431986ee0b941aa408b87da022c18c497382c605fa2b8c0650ae124b649681d9129125c64b88947093e25ca51ac19d03de28022c8c133025e1642519c47f096128c6208899f02e128be0cd819904ed05660418158890300b42404a2d80ce28ae274850e945300b403c8481944e0692231c463090112fe21d84b7097d289e4f2809e944b106c0ea40db81c2036a511c0891443014406f49f7886a128c22489f7033d287e251844908b502de07080b6943b120c2164a1b811209c21abc41104860f4c1dd835693970f1c4e54a198112016c06f4a17804e1e8202fc05f00b60d9a50ac46b03f21ed2509c449086a27dc50849b188ca113c4d84a11805a1e82507c465090d28361e683770819282e1e689aa94130f341214a0780b6270a245c46b088207f424548e191c6231425488e0817707ec02080ba940b075410448f58abe1522475c8f503b2078c47548f591ea076c4914a03940620440f187f8940707b40f488f4940328040ef81ed11d9280640481db0ff503fe07f811506cd04f60058017027927fe0048013027927f61ed854e83a311c40e8403f807e05024fdc44f0a6d034e1f883830819034606980d1003d109e213842b0931270e0d6844f09ad26ae1f9840c88df269c4d58047027511b61ee83df04e90c5e4c38317030e11bc1f482ef06cd0c5e1e1814f06ce0c5c00f418593e6270c0c1c9f3030a060c0a7846c9197010446549f9879e103a4fbc45b13eb147428849e982c6060a4e7c3c3061127164e289ce91230bbc066836690db21b412789e890db21b412b889093e7057c0a681808d5b1ab416449f182be0fb24f7c35f073127b60a4840493d70dcc1acc31106b115ae0a7856a875f04cc1d749d7818a275c0ba49e9849a21a2261c4c309ad279e0e789e093cb264c27649e38412263410949e193c2078c0ed81ed100127864f087f303be239a4f0c1d903d21fc2170c04705c110be217819e87f30fe412889e09197110410381aa82ab05240aa43f993c6232a1d7c3f9075d278e126889e93c30964448415983fe05620e5c1cb0859277e3e5878101de20da4eec38f0821268e09781548287052c4d1413f8286003409f4535826210121adc40906b50ebe0a484bd075d0f261e4853493b70d7c1cd45018a02150a28cc46b0a3127660ad84f701ba150c2b749d78a0a0d6a4eac13302a9274e04181d293a3153c1ed80f893970fbc20649c5933e26024d1c2b313451ace23a808f03a51ac615881708d5f131413946ad89f21442355c497092a) (ReplayFast.packedGroup 6 0x2202349c62d018a19da329c65303b207ac0f488088c731b9c45b4635811a05fa30bc039027516d611780f501d21c322b6c38f13a225f204ec635013a0994456455b8706156a1aac355095d09e626282788873127425288c2856310e415882af05661a4a158c2b10d1914860aa84fd0a41141615a85b48a03022406c44cf899e03b407a8780899f1e44075883688df22fc3ca80ef0fc90c7e18f87e4884311bc09f4263899e10841458262826b04d4097861684c7098c26286bf08420a6c267c42104c6131426782850cad133e131863a897f04cc33144b3818619ea210c42104c619a222dc3cd07121402210c42104c6131422cc2830df5112e2e4838f0bb11086368826384c6108432484c5087709fc3614421898a093c131c29104c50bce22682f28013002400981ac801304ec00481ac84f711040e14263898a094e13d8504849f0a541408638841b0e9c25941b385720a820cec26113190286265876880ff10ec0d2404582f60622018c3a7074a0f8c1f28031049209da018c0a10e960e941d3824b0e9a06743a782b904c6011403f872100621d143aa81a304a61bda022c3a700621d141d080450e520e941d3824b0e9a06743a782630e6605ac127863883470e841df830906160cdc209407f81421d2c0188745032a01fc39881b3043a1d220cec0310e8a06740d88748833b02843a586af0e71028601881bb0e8900c601884590e6500c605081c1014200c4398874b043a112a018c0310eaa10d405081a3033a0efc210820d08b61d2c25f85110a3a082401b86a105ea0c1450f856d13de1d6222dc1c10141083605080310382028425f820d089706e43a44421820a03ec104420d8eaa028401e85110a3a068c0ce83a10e960874398820d05be0bd4181844b095a1d4a106c421087e01fc106444b886a112c22d4459814200e40a0441588921172050c755014203840c6873881431c8401384bf0a1e13a427784150e96068c0eb87510ea611643ac869f0e420bd41298729099e0c6c05080790e6204344ed44cf85ea1efc1ce44598e42009c20a874b086a12fc28784e90a2214743a8875308921a7c26784588ea30bf434fc067009e1a7a20ac7210ea21d4c01384bf0a22147420a87548ea31c84117875b0ea21d523adc721004e12fc28784e9045e1d5c39887f10e5203bc033804f0e921d6c3aa47f18e421fc43aa456d8346075c2b647f1804e12fc28784e90eae1cc4288851d086a287c3ac81010e92013c2258067046e116a3adc74b0346075c0ce8729041a26c43ac84a314251d460d1819d04a6133c106456d86360cdc28c8750882b12b417e8414899f0e8417a82fb0ea20cd426744bf8346075c3d0843b0eb5094e1d0856c834712fc0da87490eaa204c390875b0876009c12981a30a1e13a4027823f01c2019c17e87f09027070425f469f836a1d22129c2530e0a1d3225fc74b07ca0f8c1d283a703c61d5421a80b91026067c286855104921d6c3a68277097e0a0434f481384b21d6a357c21d0d5d200623284988fe31d4c3dfc11b0e7115b617a82fb05fa1d442b687528eaf0134074806688b31d5c24d84588d5f1efc398407f806e0e8c1d3807f14a9194e32981f303c22002329c81303be24920aec99f02b916d60b186ae820301fc080835f0ca5001e01880068a3300d42da426d879609b225fc253097d07960f28a10892b07f428c402980c600a2216c0fb14910b4e20082d287ef1254216416782ce26521e4c3f707911f0e1e68a608a530f3c294416f87ea05ba356c38513f91a9e01b86a68b6b10f435681a08b6710dc3d045ad875e17220c0c3ed078206022d4c1990016006c0448182863f236418f88d08b4723842d1849f0946237a2d1c8c3093623022d0c5a11152086445045a1843e085445c459d85ea0bca2cac18d13d1007600e85878b0e16b22c7c6e71185161e2da82950b29160e1e789a1133a034a27dc2a90575007600e84fb0b0e168414a85a2803b16a400e857f0b3a0a542cd457d857e109e20089a6803b0ffc2c784270c660a94062801d06f616cc283857c803b003c00e801b002a28c420885890b06150c06e8a5e8d6f249c0f188ee8d6b24840f188e886e3034c204837084cf124c13346a5857e0b0403180650612169231ac09d119116ce1bd8596812b28d404a44fb8b661a920b7c4fb02dd0ffe31a859507fe16d231ac3f30c691a962d8828b0b1118d61fa85988b670a0413f85988b1f163c2d945a9884e26ba2c7c5a9052a163a1adc0e50edd0b9650682e506b5148629089a082e30e1c0b846058d4a1ad430280b90c6a15bc2a7852713421ada045c08b0c6513ce1e889b282eb051c06084f302e905c60ad80c102e11de61d389f089e713cc1c5450187ea056c2804171846e026c0b84765879e268a37ac22511151b9e0f086e7111a06ec0f588aa8dcf11dc37340bd80fe02f2373c1ef03b622da246c1d709191aa60ec87dc8a63056c298468b8f860bec4b5465380b603622f3c56b0789177e53182ba873f1d8c265876484db04c41cf426b84d609b207bc0f70821172637a86e7052a194a298c2ad0d5114b60b184c5056a09d2295c86710c20bec3c4402980521de20a8c151081d13e618a80d889bb2794052419b8336066413c44b3874a092a231c7df01c61e4221cc2ad05520a9c34544318a5a0292211c4190845))) (q (ReplayFast.packedGroup 6 0xc5e47a84288623259c294401b80360044005801705950c3e3cc84cb0f2d0b2e52d82ca85c70f3c0a384e313f10a3e1e7814714d227e2143c3830ab623d423a41518b4226a204dc49b1295023e04783ec810b026c1e7808500ba0a3a04dc05d050e0216042818d00ba1ae421d859502a202fc4dc83c30d9e1754303856f0a9e0f6c02e838b046e1b1404d856d0d8e018c167830882a3017430381490a6a1b2a042c08500ba05441e7828f8ade151c27e89a3062d054602e8287010b017430383f50ade15142a485330abe10ec4d786d10d9e124435c8149061e1b1c1c1847d0ab60544364853f0d8a27b4042816b064d054602e843b0d9e26bc24886d10c0e15bc18786c708fa0e0c15a85450a66150c1de83f5051e05441888541017e1b1419082e313d2270416289cf02320c12187c05d0d7210ec4d78491056a058c131830f07961b22187c05d0c0e15bc2a183bd0bbe1b2c1d0840107da0c3c18c83b30d89177e02e86910c0d0c5e14d86e8850f0a6c30d41e780ba0a7414386fa813f120c18b40238046027a053c059014d00ce0f38032851f0fc414745db8dca017432845d98d32017431645d187be26f22e6c9cb11ea28ca2d6c6850bf616b432345c98cf6017438745bf8e32017434245bd8d36017431745bb8bb601742e245938ba201742df457d8d2a01743134571815e0d2a2a9c8270f8a03bc4a641338266222229dc3e50f8114e63c888bd05f62302298c8dd118e03d43cc452f81da03cc3b6452381e21f42290c2fb12d9145601382fd145a09e20b6c147079e05b2289c05d0cd914062808592825704ac123450180ba16aa0a6c14d0a5d120e16082c30905074e0eb81d2873b0bd41ce40578b9a01742f1405380a6015a05ac1d7016913e61ee86a2897f1c5402e868080bf0c4c02f437387420f12119c373046505f62b58186814f02240be80de81470bec3ab4001814600040534033886e00ca16ec2f505b9035607080d484671734119866688bf11c422f446388c627945084463805a154a22fc1f713a5112e0138a2704f1034e47a80d28863000c03342c9805e10c4164409f80f2038c04f440986be13221fdc0c30cc10fde1fb8657055e19321fbc2a70552192a1b9c237046a171a1b8c473140d0d8e047899886b704ec2b88a42847f075c11f42d387260c4c52b89be84a7131c0e58274849f094c1274295821a27ba13cc0270f4d03ee07d86a683cb10d40f24181871a1ac20a8c3cd06e104c64ef846301d20d6a07bc0730619022e0b2801f039209e202ec05d0dae1a2429d84be80bb04c404581510c3a0a541d08595135e14b405f8a530dae0fd402e83c5029e05e428082d30bb2112c0c0835f01ee1bb4049853880bb01741b1850085a7294c2ca80bf135e06340c089ef05a6026c2de85830bd10b4e2f2871b071e0aa452e428f86e60a3c4f5419b889a0f120c0c2b5130a053c0b184c5033626bc2be82d3080206041fb84f8851f1024208415187f612fc36b845f051e15bc2a384fd0b921d940a8428f852a0a3c2c186bc88bf117c14786d288bf15bc2a78527052a117a241c3670039117e4d086ec885311f435d43fb87f604c2202c4831409100e4c8848887f7022c15a83cb135e0a542968505099228dc22683fb07420f140a6824887f717dc38e43158162031c18a81c913150f2e067860b080d0cb62428a1c858f0e242ef427f84e2286c31a426d865a0cec1f640fd884a03f2116c22d0a2a148a0a8c2950db504c6147843a8117022c09881510c3e0f1c1fd840f0a86037413685310c0109b614a85bc82a304c4045861f031a18441e383fb081e150c28985bb056a26bc4f48491017e0a54296860d038a0aa4116413181161a3c098827f052a0542098c131031a0ad44c28145080a1b5a0a8c6ff0d221b8207ec4290931022e34e84bf079604c404580fd0ade151c27e827f02aa0a5437040fd81fa09fc37e40fd82620f2c13f85210dbd022e09883cb07f60ea435f856f0a8a151c22f84fd04da055416285c9052a03f420186ed01160b1c375830900c6054207ec29507f615bc2a2845f04da0b1409883cb0a8e13f40aa85490abe26bc24882b5046a1bc44e08985019e03f408586ef14ce0d2a378c1450a69101e06784068d7f1bc409883cb052a1484379469d8d1e180430f83c71482150c06e8983052a1832308c29504fe184230fc2950c3d1a3e35f868f0d3a1724348c1490a691a3e09883cb0d1e15bc2a384fd02aa0a5434846f789260c62347c131079614843474689851e0a5434446bf8d7e1b5a378c2950e3d1b5e14782950db11afe0a385348d770e0c25844bf851e12fa300c2950c01018606580608b2b0ad42ca46ad94ba236a331c4a911ad05c615981708137026c35643e787ba0f9c1a446498286267c4da461d851e0a5436b40af815602ba305c3c31381182619b82128bef17dc321867f0522198a2fbc5f70c121bc414d86ba8c1315bc2a384fd0eca1b5c14a86ca8bef17dc30e829b0c11022e15a84c502c60f0c1df808b138110ee12786be84a70a44129424f849e10ec32444bf8c160a542f64135826a12fc2f846bf8d7e1b44145863a8d6b0f7c13b46a18d6a076c35046c39246077c40846af901a077c48f46a18d6a0764479436585820b0c1b2801c8d3f1a7c35081d903d623b2350c8f703c2239a34fc1e303de) (q (ReplayFast.packedGroup 6 0x89c48b40e781da039c3ba408b81d6022a12ac70d01ea148a124ca270f4107462b2854b0a3d061e02e81858bee1c420bcc3390655039645f87e501ca20f209dc38306f615bc1bf837b0e0d02ae02e864a811f0ad4269808e81230a8c02e82a0811716d438680e3101d018637c805d0cb10096220840c801b02ac042800d09aa018429684db03760fdc012406188c207440c38504804b009449c81d9125500960f58346801b043426a81a7015602140ca800d004a0e4c067809e804b19ec33082910c8100360ca81a702f2261c09d835301fa02c40d881bf023e0e5c1db8351001a00440a7806102fa0bc41ef83e9063e0d3a006c0ab010a06540d3835302f2261c09d83b7080e02c40df811f072e0d4407e8249001a007c0458091092a13242238185004a12a449d887b04b610ea012c7bd12d2220c0128960830b095421d4179815602140ca81a7030a0d4c07e800d0196031c0858179003e0e9c1e282f3089a0ecc18f840706f625941578936801b06540558085034e0fdc0b1831502fa033c07e800c880f16b433e43278cc208d433c42af895612a44b141879382261c1e18249080e03f2057c2a9055e1be2055c187015e03f4055800d818e032c26a84d1032a14b424a84c9089a003415fc01f062e0e9c1e2400d819606540068049057e042c4cd418789aa261c05780fd0156092428240ab81560c9c34140ab80ba02aa057c393019e0c4c20388910786134426a818707be058405744db8882075a24ec49d0ab612a42b640ab84fa0a2c37c4091815605840484289853a09f602e80850e2d079e0f3827d0cae0a2433440af8ef2065400f80af00920d2213ec29304fa196a0ebc1d709b502e60eb89e6801f003c05c43cb879602e2129c25301710c8619080b8891f278c05c4319863202e200dc01b01710b2e16580b88847075c211408b811602e218ac31501710c7e18f80b88807075c20140fb83ae03ea244c1d70f6902f60eb80bc890b075c2ab448383ae1aca0e8c1d703a111860eb84608857075c24741cf83ae073a214c1d70a15081e10380b88407080c05c41a7834e02e20d5c1d7035507ee0fd80b88403080405c4205840a02e20ffc1ff017102ce05980b883fb07f405c41f583ea02e20fcc1f9017107de0fb80b8839b073405c4213842602e220fc485017106a60d480b88413082405c440d83ae1222054c0a9017102b605680b88393072405c43ff8cfa017438940b1816202e2069c3ff01a616fa1ffc5a10ccd034e14d80d287570eac00f43a3806207640ed874686db07ac41443658fbe07ac3f4436186c207a40ec877286c31dd40ef87a8868f078448e41cb868e072c4a7434783b207ac49741cb83c2248a007c00f0395094e007825281a3003c06842cb801e0b2a169c00f05a50cb600785e682fb003c0be408b801e022a18fc00f065902be00780ae862f003c2b54165801e05920c2c00f0309060e0078182860f003c355401f801e007a161c00f068d0b064a781f310210afe0078570850f0a64146866884e71a5c02e8628847b1c04381870b06f21c52108c8ef03da202a105c1f30fc905be37388d882a706640ca8a4713c202e2084c20b0d3e02e207fc64701a70174367401d81a610a2007c00f003a03fc1c98483017e0b04203816f0b0e003c00e80ff07260d9424182c1080e0afc02e85970afe08d415681530212041452e83070712162a0a9c36509aa062445d410d847a02e207fc41f0856121c2c3800f003a0afc16182c102a6043424180bf019e05bc02e82110b2e163407f8383063d05be1398586821b054c2c383ff001e00741b7839502de02fc08680cf042209ce2cd857b02da16220b7c587003a0b0c160836d092205bc117828700ba165c2c5858d04e61662143c5af0b4e16942d88273862e102a0b7c41f0856121c10885af0b4e15ec2d285890b6211f41e88085118621042cd8221028e05ba108c41f0856121c02e85970b1a166411a89ac82a7107c21584870b0e003c00e82bf05860b040c483ad019e02141b684830b12165c2c5858d0b32124408c811b046a11f414380758f660bec4a0400f801e15ec02e8578802b0bdc3dd400f802a003c03a812d02a616442c04153857e0ee203ac05d025e167a00ac57500ba15da007c00f07460b0400a821100c601d4139836f0b0e0ffc1e7840d0a8e13f40a9814507890846108805d0d4a161c1ff8085051e166a108c597003a0afc160858707fe27742a384fd06c2162c108830686c313cc0a2858484230e441b0420f8ca6083c05c40958422025405c451f8292275205cc51f00ba02e228fc60501720a4431843578a3e14941de89a506ad156e117855b0ad9168602e85bf0522191a2c7c70900ba19ca2b7c05d0ce1072e0cc81ca893b026c4a3894f093a254204dc09b094e12844aa409b813625222b6c971094a12ac4bc455b894612b44ba45358a6a07bc0f687e88a6b1f640f9889a8a53163c0ec863889c7138c0f181ef1185138e44781eb1135131e3ef81e30fb110161e789aa81ef0b3c1cb80f687971014109428387960a0c19340c38182030c315417392b205ca1e5c2830d050d8e1b181d484e70b0415f830484a7131c0b2801f04e609141294347898a059413a43278cb20a143224283864e1bfc14186d8864f0a6c14586c086430fa41ef8349040e0d1a18cc3350c11) (ReplayFast.packedGroup 6 0x195433483c701ee037452f83eb017e29741b4400d8d0616fc20481c514d6153c1ed800d0b7a06042fe44098b7e0e3c334823b078e0b9c2048391117e070418544098b7e19d42fe86690807160c32a40f78a86260414b87c30cfe19d407b81c487d70e2429f81c4878f19a42fe865505521a0c0c4818d07aa034c11a8583089e19d41bd89b70b910eae3e6821d0fdd07b60f481ed11e1094e52d8252873f188c02e868c850f0a1c02e85ea8717236446d849f117d005600a823280eb01d44a74375927a0bec4a34361846a0a7a184c3e306c1090e18481c48133090c1258098827704ec2c7837506ef1c2c02e8676850f0a1c2ff436187d6100a04bc121012e015a098c213131a082208ec11d0262015a0a6c14d07550c56330837b0cc901fe12c807e839f0bec0e241cd842628fc104406d80da07120c7c2030695051e17381c481ff073c25481cd140d015e02b859301fe063c02e81470b95063e2e380ff0bc2015c2c989d90bad015e18a805d031e015c2dd418f84c20c5402e818f0b9d0d462fa805d0c290b961b082fb073d068e10981a30ab10a861d080a106a10a26144889f04b621a2144c25904ae21c20cdc4e303360d92119c30d0389055e1bb82e481f30c4c042c60303890036006801d84c206aa006c3d504fa0034030801d001a0f5418a81c50b2a02fc25f818d050e26e41e880650716051427a84fd02ad0076006808507aa1994144810d098a0ad400e84d6810b0184006c08501f2144c1ea81c5056a18cc1e3800d045e039400ec5050e0a14b415a8163098a07244e18469056a296c0b182a1055500361f9840b0a92157c1c48491079a007451984b1081211dc058800d021a084a07cc1c5079a02142a68595017e08cc1ea85dd062a26ac2a783db01f20a1a2a6c0850a270f5432b44fb841e0824220848688d301bc0d381c2820326c408043d587aa116602e829107d10f561ea805d0d050f560e285bf0f86153c293805d134219520e2c3d5038a144a227c9bb0ad107161ea805d0cde07142f98a4f0a9e149c11a84fb0c9d0f561ea857d0cba1b8c15981c50a0e184a0e2c1c50e0509f613e8668887719841be86668813197c042858e87ef132404a43ed804a125423384690aae0fb21f7c50b0f650dfe1f781f306fd0fbe4a481e910450f5638180850cb90f4e104833d0211090e1f48243010a1b32195c4350f0d02be1fb805d010a02bc1954371898a0dc2155c2b502f908b64d781d48203113c08084090129071602e866a817b010405e405781fe171c2e580570b26051e2e18147079e017415583d504660aea02bc05d0b2a14b44d780bf0b86071424882a900ae08cc11689a0877f1e740f68774868f0efc0f181e90fed06ae21d8111849e04420cdc0410356106c1a383d281d7066c0754385870e0e1425f43c7897e02143334249805a09220e8c3ef078e0742088c11108b219a2291c46b0819005600a87b912ba0bec4b14015802a1edc17e895e802b0be400a451f83d21df2285c1eb03e61dd20f0c1e11241072e0e581eb03c2129c49044cf9242077c40743f187e207a436144c3898607a40ef88aa89871aa43ef436586ca230c0f487e886cb07cc1b244a983aa09c4261425d921a09744bb4413879e1532157c83f1086126c42042878be2021430c419b855e086410a891a807f049c01f40e581ca0a1c1f4408d811a263a007c19b001d0ffe0018a2a877f133c407439f8a46147a11fc0e1047d068e28581e903da1d1a0c7c5c50502171a088c2850536195a07fc5b900ba16da077c111047d02860dd856f0aca156c1d08413077e06fc2b681a306160cd41cf818f014212f43b5872f0e461da407784a900ad02861f283d901fe0fa405084a90ad5063e0c783ff047606122b7c565009205022adc1bf0aca16fc1d08413077e0c2c1cb83350376156a2b6c3bf072e292a2b5c72d02d61cd22b2c1bf077e0c222adc18d0e861cec25487408aaf00c40ef81d90e55152e02e80850a5f1c5c14d86cc8a4707a4357451f8d5e076440143f187e2201a285c72b03c61c9a279c1e9099e12840f688f8899f07b4479421183c61fd20edc21103be076c3fe44c7895a128435b81db11f1060e4f980d10305118e4c285a9062d111e45981db112d07be44b81ef11b1101e41581ed12250fc60ec881087d3090c31d43d38a520f4c0f481e303b2223446587dc87a722ac0ef81db0fbe232c44740b581c202d21a3c08303a5090e07f805d0c8a090c02e8621068e153c2938a58868f26043e182970c8618f41d9863e848703fc02e86370bda19141e7834704be090a1a3c383071e0e241bd863f068e17021a7c2b513d10d1e31e89b70c810b362ae8563077a269437b83d308150a5e1f882cc83bb07742314287852e0a1a104c9e10411084e3fd821284ab0f7435a4241806207640f0876281d302cc12a40e580ba0a7414b86d081430f8c1f080a1069d025e07280970f9603cc41b409781da025a073c4cf117e20f407487948117022c120834701ce1e1212ac1a70425022e045825487bf0f7c0f484c687bf131c0f6888e86ff208c0f5880e86a7059413b4347868e16d4120434f8ece0fb21a6c76107d90d1e2da852e86571b94042864c862b178404285c685e7120c1a642f18fca07b444b42af922a087c49842a392120bec3d242a1932e0cb2075c92912ae)))) (q (q (ReplayFast.packedGroup 6 0x844598227114e06dc0414033804222cc10b8219042a20f446d89fb114d00ae0108033088e225c46b802b117e0424104843f0686010c16e809713ee283c46d402b8066235c010802b0082025421f807b012e008401980950fca235c0108033088e225c21a802d034a144428e8a0f082a236a03dc0410fca00cc010809511ae00ac44b843511661cfc18d82b3017a039c26a84d311b6156403d8165032e02b203dc033112e00b401088b300f6111c02e800d02220a2c26e81a481cf008445988cd0586099402e40bd82ea014c0e240978066066a015c033112e10d40158041804200cc2238205008100ae0108033088e225c45980950fca10fc508850d0a1e137c277802b063601960a581dc805700cc44b802d004222cc03d844705ba0b64023803d075221bc3ca825702d600ac0328138806700844598033012e05bc0ef81bd0fca020c1a18a3a815b089c45340978066080c46c80211166235c0d780d3114e126c46d822314b9020e46b8795028a2342019c021116622fc0d88215114d008601087e501a600cc44b82f1008207e445f8097091e020c286851b01f609840a583608123052c14f408383ca235a020c8d903b20032019c03303ea07f445f808311b100ce076802181ce02f445f804103f607fc44b88d90066008405680e90b6603ec286851b01a601040ff81230476286c0f4826108fa0242019c0d3006602f445f804103fe23640fd8897086e039c0918a1b04c2135452e82eb057210b43ca8a170a1a146c0f4847d01f606ca0f4c14b0cbd00ce05e88bf008207fc46c81fb112e039c18d80fb14ca1434288851b09c200cc46d8a1b04c202440ecc4cb11b902f607381f7142a02f40f7419b912e03ee12c88dc81cf20f407d88bf01ce08740dc88a681f705640fb845f03de236c0d7822b114d03b6105849511b102ee0a583e8810712ac331404181760104041819b09860d0c119807301f6076445980ed1069066e0ac8489012d02ee0cd81e901760d920f4c19b04fa07aa020c1e90082066e24684e28083066c0f481eb09161104261804105ba076445882f7116907ae0f981eb03b2236424588b283d309bc0f581d903d2236445981590fc909be137808386ca14a404180d30856048a137c26f04fb1104069852309b612940ec88b884df0f7c271834304fa0bdc1474123871610e446284ab11c503ce3b7879100ae03cc3ca40f181e2015a05bc083016d039e0738122829b04a430b40ab893a034a04ec09d04de01760a6805d0155097e18982fe829b052c32b4061818e053202ec05d00c2034c006825f149d0c1611a80d28607051c0e243018502003217fc14706cd0386070839c85d30384174418d81c20e6206bc0e101ad036607080d8824b03840c64057824a015a090c12100ad048e091805685370a6c02b426784ce015a039c07300ad01ae0358056816302c402b42f98726015a085c10b00ad044e08980568237046c02b4115822a015a08bc11700ad041e08380568233046402b410f821e015a037c06f00ad0436086805680d301a402b40cb8196015a066c0cd00ad033e0678056818f031c02b40a98152015a056c0ad00ad032606480568207040c02b4105820a015a17ac3fd06450aae0b182aa839711dc0e542b187ba0c22057c0af05610bae0cc84628587296c16142e985ea0e6a16cc2f505b10b7e17a82de85b70bd416d41c58616071216ac30503890b4e1c881c485a30c0c0e242cf859e0712159c2d103890a6e1cb81c484cf0e540e2423d860207120c3c2ff038901ce03981c480e301c40e2406b80d607120bac2eb038905c617481c480bb183c02e85ee815702ac36e40b981720f2a0a5c0d30a96052a0adc80107ed052e17c829b056605d40a5850712fe03742a1829706a1052e17c829b0296056c159817500ba1c241ac837702e2015c30c897f0a0614fc27e81c507a2268c366417580ba0be414d82b302ea061c4e2852e82eb10041d082b30296056c02e83b3084e071416a845b0b5608f430c81750506015c26282d2847b07140ad805d06ee08f4133429b80ba003414d868685f30174006829b0d710b9e4fa832a8117022c08fc11f00ad0b1e26781e903b22012050c0a1006207140ec83e507c61d743af82f7069903c63c8846f01e21f7a160c4890985084618681c504220b041ba87ae85830bdc17e87ac84230c3416081c483c707b417d83bf03c607a43b841ed83da084440642c1928e1ec417c893e851f078c44a427d9132078c46041f3912e078c45f41e1858207a41b641cf87de142c28f4181830207a40f98940817702ec2944181901a07ac40e416d90361dec4108145861a073a097c1e1125903de0628156801b003402e827d0b7a056c38b83f501ee07141e6840f0a86037427b86e881ef003402e86d104fa16f438b83f50c3604bc0b6828f01820314031805713921722006c669001a17242df80f700ae0df411d86830caa12cc1548357057503de32a8669055219a41ea800d0b9216fc341837b078e051433a839701ed051633486830b7e160c2fe40f789261ab2006c6830b7e19a411a800d00ae06042de82ad01ee0b1c0e240f78cd20f1c0c085bd055a0e5417380f707c20c4c4e38675028a0a5c1c1854314ba0374528836a830319a41ea80cf131219d420185fc81ef19a407b85bd075a0f5207bc669055a) (q (ReplayFast.packedGroup 6 0x125c0378252815f03241a58213015e15cc221840105bd032605382090882136c15884d6814f11ac24a817101f500ee069812700d600ec053812306fd029e095800c8077049c26a80d3001a01ac01d80a70412011406480ed08b201ea064c0d30212091a053c127014e037424a815300d6032418f80cd08a2070c0c48a23024103360938453143206e408f40c9874a03241e240a7814e062409040c9874a1094029859c8077049c06e84d509a6054c2aa856705da0c7c01d898d04d212ea01dc12701ba054c2b382ed063e155406480cd041200ec0c48056807700ec00f82b7048a0d4a057c20f05e60372035c0af029e055402280730386035c03581ac82d3047c0bd805682ab01cc119414f815e0432087c045031d02be093800d015e08bc06980730526053c1a582cf030a0254019810f09221734105846104bd043e00680f9021e01ec2e64095837602520a7c00d0526034c0a7846508d603e403d81bb03b5053e0b88232815f003409380d3046202bc0a780f9052601ec40a895103be13cc24a8926829f049c05784231002136c232825f041203240e940af824e083c0558461015d050e149800c826b0034069812b871200ca093c0e50161048e1a38495058d04561ec83e10691043e020838901f2082a06ec0dd069504261bc8389046a1c2a07dc34703da0bdc501405380a61f0408f40ed81da254417b894a81db25bc4a184ad12d5039e0e4805c80d701ac0ba81c481bb011410940d18b1e03e41bb40b7831600aa057c073023d02a64d7805c80f7124c0d9400981a2049403d80b701a6002416880450152037407380ed03360f3c05781970c920692057c0af13d214b44d7829505660baa076c0d1008a0024168807b016e02a406e812505520ab4153805d073e01ec06880b7001226144f9814f13d226bc268829505660b2a073c0410552176a06ec1b5024a22943c988cf11260b9c13c40a981a202a402081af07ae176402082b5049d02a615280d100f602dc1178009030e0dbc02280a9033615a41e785430a8e037427e800d017606941d7814302aa06140cb812d06e60ad4095812281530aec29289a508ea003203dc0d10152011409280bb00f60a22054c0d1024a0cd417080a880f70ec405d807b084103460048045021a034414d80bb01ce0a2405d878d07f103460048045053603ea004c045001203b4089811b06320342076c12500110346109843f0269002600480a9808a011e14480ba801303440048045008e03b40548337012a07240d540a981a2002402380ed008a0384054819481a3011c19983b105b5002606880e1008e034416e841901da01140868213021e00240e140d1808e03b40688045066e0ca404a8109028209aa084c3f901750346022804701da04240708337012a06640ea8271083611cc16f83a105d226fc0938169003e034417740b7808a0c6405b4109808e03b402281d1066e045416e8a250211074602380ed008a0656086821281db10fc07640b78426042402180b682fb1164006413585ba010c0e640fb8226046c073c0e7042503d601689e50149033e1488134808b01241508195037e05f40dd80f501f6015c0458189019e031c022832d04c6135c2268801045503d60dd8049088605f40df800d040e02ac07a80b101520b740e280d702ea135412981aa81eb049409c8531061e132c07a88c282fb003405d81bb03a206fc02481950356058c29682b5039207ec175817d01f6042a0e8c36f058a034c148819b0082065c0d281d107e6104418881850a8a04b412d85330a7a0edc2e981e8848f0624015422b81561324107422784aa0172111c20f04fe0d8c19980aa80c300440304219841e02240454217871e0df41bb421588fa034a0a5c14b090108360a58a288417052c18a4205829610ea0fbc14b049107ce0a5869283df052c1fd41eb82960c9a061c14b018507760a5844a8047052c01141d982960b220ebc14b09d502960a580a48003052c00041b3829619820d7c14b0bf106960a5864c8337052c2f84197829618920b8c43f081905be1f9815682d708dc108415184ee06aa0a2c38d027304940154123824a21b207dc125002503ce0a584d501b6030c15740f190ee221c12b891081bf1f2425387c681af05c40e24097812e0a4c14c86c8812f1c3c14686d48107020c08e8097118a0d7c39d820f0112286c07e837109aa266c04ec7c101bd025e24880d3023a168c160809d1182112406984910b46020c04b81a7111e035c21a85110a3a117429c833501cf10fc0e6409d8922034c2d181c3092a228a04bc49101a6168c04e80830026025c14d81b10399027608e84190a6e09ea04bc539087e03c200bc2fb0fcd004e00980f301ce005c24a8150802f03a4009c0e7010604740a980fb0882075c0d381fd09aa048c04e835f002604e400b809682730834125801f0972021c0bc8a0e8027004c123412389a20b0c29d827481f7020c08e835f01ce083c1b28a1b034e036c26a82ea81e706c407340f18a7203b619a82dc81d3168c06940e7810604741ef8213041202240e189b100b6123c4d780d481af145c46340bd846e034a056c4a301a5025e4f980d6810700ac07980f101ea015a03dc28902520fe2020c14b0cc900ce14e82930cc900ae01988bf00560104356402b805600844598083036e088c45340418056) (ReplayFast.packedGroup 6 0x97c00d80b309aa0c0c0c1842c804b002c029802a803700fc069800b001e08e402380250156006c1c68429025d006e00580250156011c214800f008e002c01280ab006e010c1a0824100b2135400d80b480b3003c0058239004a072c0e38924806f002c012800f047200dc097837d00ba051c04b4037804a002c0558429008d00960238159008e002c00782390686084401b8345004a0e8c35088eb098e134402c405d80160b52012c0470016003c11c8343042200dc1988345004a02842338059810202d2023c00b001e003402380ab06fe083c149838d08c2097c1024047801a002c0078123071a016426d820908c2097c0234059801e0e34006800b01f2011e1498204807f08fc007400b80b2109c023800b01ca02cc0a0803f04c609b2023c00f024a003c00580e501a60cec02c8047076a003405d8237019e21aa023c201008d0166072800880af0d3c02e403d84c204c201dc35b00b900c61308a1a8037059c02e401788da0172009c26104e10046134805c80170394005841f002200242224011801603940d4400b81ca00241b7800f00a6015c00582d301a6036c030803d098a017c10181f501e6174413a400b80ae0dbc00780610022002c02b8053001e005c06a8051002600c4029805706ba003c00580d500b20dcc4ff8046802f034c02980e5001200f4018806b03f201d400d87cb0fba08943ed81b7002e1dba00dc00f063600ec4468833003606dc37a403b805e10f40d080650a1e20d4277803a80eb0c6c3f188951162019422b88d280d700f4018805301ca002418d84f90ba228bc03a806b1076235444a807901ea07c203ac00d0fd2132c3f6406b805e0044072800f01a60034029831b00d6029403c884109962112035c2bd09da13c44c981a11136006c23d8479036e226444584550936064420b889d096a0c1a018c0e50012080c0fa84f90ba200c201ec00f01a608dc02980e500120c6c00988bd0fbe20dc0178079014a13b44c981a1037e223a008c2e9001d002e00c800b0022015c072836f001e01840b281c9098a00c6035809500a60394004831b040605e4392873d006200f439b406b801e034c11b80530e76083c262817880c301740068283050211d40ae819680af015c02981ab069e0d7c4d7405780a60394004800f0636034c174823700ae054c39d8013117a1f7c038823d118210cc196807703b1015e0d5852d001e014c02b81ab0112018202bc1c1001e014c174800d01ca002418d806b02fe25cc2e8805d04060a0400d81ef00ad01ae1e1824280c326e41a7805901b1017e0728009001e0c6c06d80c31066015e28c883a80a70494007403d887a019201dc079014900ce3c2885305f6215a00dc78f1066038c3ec400f8036003c14d82f901a6003401983d3033200ec01e8293050202c402e8213098a0724029811d038604044d78a1880a7003c034806f02ca007c1d38178807b006c007829b05f2034c006803307a6066401d81b3008201ec1f98157017e03140cb834f03ce02c4109811d01720ce403781610b5201841e0808e80670dbc117810d052611fc02f8032803706ec006803b001e034c17c829b007a039405881bf023a02fc0748491010607ac0b7801a807b00ec007833d007a06fc08e403d892a098c01e83e50e0a054201ec00f04c602ec17c8179010e027429681108077003c17c829b02260464085811b0076002401e8053034e02ec0068057092a0a1402e852d0311017e50485490abe01ec2584057801a02ec0a980d3041e015c03a81ab0522126c26681c903660104035815680af003405d80d3094606ac14881c90366010415583f301ee065a029c03d0076003c089811b02a6042c06982f905360dbc02b805f001a02ec0d580530522072424f84cd036601040ab81a700d70314155819680bf00ec01e805703fa003c14d81190236002403a800d0996254a02bc00f05360be4089810b0236034c107847700ae04dc42b82830a5a07ca02bc11b0226083c23b80d306de08d40f5801b00f60b34257403d801e046408d83d305f2070c4e6803c80a7003405d829100f606cc1aa8040807b06244d781aa8077003c08d811902260a6c01d821314060cd40f1403b801e044c08d8119053600ec01e8335092a0b9201ec03b039e0bec242818080770fc424a81e0803708d4020400f81ca0434093803b02a6003c00d812100ae032c063803d003e0c5c1d3815f1372088c098833f07da011200dc1270076003c035801b056a05a40bb81e7007a134c029401b824e00ec007806b0036017c0f380dd083e011419f82df041202e41d082630119017e262863302c614b402980a70856068c057821880a7037420f855907420b7a00dc127001e002c01e804905ae02e410982090a46017a007c127069601ac0648209014e0334007800b095201bc02f400f824e0f9c0a9834b0192082403580a7083e033426b81150076014c04c850500360b2c1228317001d026609383e702a6032410480cd084e135c01d80ff0172027c4c3813d01fa0262066c03b056a06aa064c1270696125401d852d035500ee093803b01ca03240d5805f81ba131431980cd00be0c840fe8274819b18cc022805f8412070c4e6805f0ac1032609380e500760324104804506420f9c13a81aa8193049c01d80e501ba107c0c4812101fe014404486331442))) (q (q (ReplayFast.packedGroup 6 0x934522895a802700ac0468040800f0054003854500260dbc02f8385011e01cc01f82328027003405d8291008210140cd4007812614f42998477001a001c00a82f500260dbc02f8064802b003422c801880270ff4192400780060e1410a82f4800b0274050400380560062000c0010046006c04181ff0016000c0028009000d0016005808303fe006c0118001000610d404282210009000e0418435010a02b441682590005001e04181ff004610d400d8001010a001c10e822109aa1ffa003c08303fe008c21a801b000202144e6826709aa001c1108816800f10d404282fb04421ddc08c87e0800b135440c4003810610d40cf850f09d2083405688250012207c01a80030232028c3bf4003815a1faa000c01b015a000400181070232210c00180830002006c011806f00d204640838199000a039c00f84350106001c217808301220ae426a8838800f095c1268259106204a442d40058006000401184350232041c04181ff0f9607dc03b80128007020c00080090036008c21a80ad03fe000c0028007002a0bec13c87d310c614340fb82590a3601dc00980910572135442e40158002020c0ff80030012006c0568023000a10d400a4007810607fc00d80ad004600040048003000a10d413389cd000e00563b681e503ee143403b878b0a36096418280130121001e21a8279004e143c274805700ce013c3e740058f12218429587d707fe0772001c083092a07e40e1805b00e206b2000c46b000200a400d8023015a020c0ff81f9023e000c0f2850d0a36002c002868b0062135400a82b901221eac12c8520800b11ac0314003810607fc235800b00c605b2000c01b0046020c0ff846b00160664031806900e601bc0108435010611dc3ea885f03ca07dc286850f00ee000c002807d10ca1544277801f000e0964000882f079204a426084b710b1008e011801b015a1254005802d121e00bc4728033043a213a019c00b005a008c010c103004100be02a8560805b00b4011811900361254017821d111500be24a80230232041c419402d8372008e00d80ad010612540fc8023005a0024151802f00660bec42684d50442240a019c78309aa08843cf402f9362070a016c023092a11ac00587a305f6018c482402388d6008c014c0630465008e00d80ad010607fc24a800904ce008c01689cd00521e0c10e879a805300a4017884704361354425402f8eae139426c81d7075500b605689090f4a21443fe802f0eae29340eb4023810612540fc810b0386040444e401b810607fc24a81f90016006c479800911e200b43ce82fb04ce008c0e1810114320674054402381060024478879d05f61fcc424802309da139c537402d810607e400d8495001623cc08c888e8037020c0ff801b03f2002c407802d0eea04643ef402d810607e400d81ff0016203c004880d05f628ac02687d102161f7a00dc08308d607e4016801b010600e403b8032807310d40fb4033810607e400480790066214c08588bc806701e4001808303f200b4004803905f600cc08587908073020c24a846b03f2099c5158785038627341168a18805b10d404180850016020c0fc846b00c6012421a802d10aa046441b402d805a020c0ff849503f206640838089129a096403f814b0a12000c00284ff00a2001c43e8039003e04a449984b7007a064a024c93d020e214a005c05d00ea002c04181f908d612540ff804900c62034478800f086a012c1068853020622f2025c25912890126005808308d607e402e836f0037018c108400b801e017402c804900361ecc03a89410016011447b836f010214540e1804b0ac1006e043801b00be01ea043c00f00e501260078048810b01e40fb4049821a002e02c80530016012422f80ef11c50126007805300160dbc024810508c2026424182fd010a023a024c00b00a6016402481bb080d0126005847109060dbc024813505fe035c24c4049837a045c29a400b80ea017402c836f0102250423084290426110c024808b001e002c0394075801e0bdc1b78065858a0552031c43f00c1015e21881f6807f10fc197806b010900ae092809f007e00ac04e81430012026c0a3824300c6015c0328075001a11d41f9854f05c6149c05282ba80eb027c043828700ea0e7a052c2ad050d015e04f803f00ad027e03d838500ca027c2ec80b701820ab4052806302e606ba052c09d0286028604d8009028e090a04fc07b070a015e1808139024a026c02b835f0151002e00582dc813b002c070409b8016063204cc0df01a5025e00581cc812b002c27d408f81a6002c09d408d852e034a043c00b04e5020e005848c8103026c069407b8016163a03ac58301a501c60058a3c80db002c20e406b8016283a032c23b01a50186005848680bf0e04069405d895a034a02cc4a701a5014e25080d2808f0e0c069403f871e034a01bc4af01a5009625880d280370e240694019801607a2007c00b01a60e3c1c3858e8017034c01f8053038200dc0a9800b003603742688053001e009410b838d04be051c036807100ba006402340538016003c0a28059006e002c0294059806e006c005800f008a043c0b540538606035c0ad40198036107c00c8087060e0e942ac4047857e035201fc00b001e051409c80f9042d00de069800f00160514007800b063600941be838f042e140406881250016) (ReplayFast.packedGroup 4 0x605d800700da003425e8003087e0004002c01300190006001843f001a001c25e8083000200140054003801a001c25e800300a601b4030846b0022004e148801d030a0ee400d89a68023001c03680830012096412d825110ea291447e4003800e020c0098003001210fc03580bb0022020c007810c800702ec0068083000e005c0098003003e0e1401581f9097a061400a89a6803f02ec25e8004802f004c041810c802700340038013010607fc04b843f0176020c23b84bd00160dbc0028001006e15742b183bd134a0a441b780190082282c4d58267077615040d94005805606141dc80170009002e04181ff003e00040058138803f0a4412c80190ff2242c18e89068027003405d82910176003400384bd00da00640c28041008e004c1dc89a7003a006e5228226802f053409283f8802b001c00e8259002e135448740138106002421f806b002309644874007802a020c00381c100060e140028138800f001c00a8003070a020c00881b9000a154a008c0070036082423b8011017a12440018385004a158c4d28012802302ec00e80bd12ae245c47d8229049a24ec0088934803711040d8849500d603aa00ac0070106043400a8001012a082423281b101d50056041810d00da254c05d8015088206c40358919043e25ea00ac91101e2)) (q (ReplayFast.packedGroup 2 0xa44268804309aa0064020803b042a011c12e8884800705f400181850032010402383b90336069409681490825000e000800d02fa006410a83a900060ea409f819b026602ea000c0bb01060004022849500090006003806d000202ec43b825904a2291447f4005800e01b400684bd0009000e0c284bd0175) (ReplayFast.packedGroup 1 0x30002003c0728009027100060018001001a02ec0728045001204340558213003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14532 : (runProg 6 (evenMask 217) (s14532,get4 s14532 0) p14532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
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
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have good : Claims4 f s14532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6959,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1133,(R u109 Z2360 109),(R (R Z4935 u76 76) u126 126)⟩,⟨⟨(R u65 Z225 65),(R Z7267 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u30 Z1523 30),Z2757,(R (R (R Z5183 u78 78) u112 112) u120 120)⟩,⟨⟨Z383,(R Z7442 u122 122),Z383,Z383⟩,Z1870,Z3460,(R Z5754 u96 96)⟩,⟨(R Z773 u111 111),Z2061,(R (R Z4140 u78 78) u90 90),(R Z6732 u16 16)⟩⟩,⟨⟨⟨Z35,(R Z7022 u116 116),Z35,Z35⟩,(R u23 Z1156 23),(R u113 Z2510 113),(R (R Z5060 u78 78) u90 90)⟩,⟨⟨Z270,(R Z7307 u16 16),Z270,Z270⟩,(R u30 Z1541 30),Z2846,(R (R Z5433 u90 90) u96 96)⟩,⟨⟨Z403,Z7572,Z403,Z403⟩,Z1964,Z3616,Z5978⟩,⟨(R Z906 u20 20),(R u109 (R u107 Z2129 107) 109),(R Z4516 u96 96),Z6786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7064 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1276,(R u113 Z2555 113),(R (R Z5120 u78 78) u90 90)⟩,⟨⟨(R u23 Z308 23),(R (R Z7338 u16 16) u116 116),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2970 u60 60),(R (R Z5603 u90 90) u112 112)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z7669,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1987,Z3756,(R (R Z6274 u16 16) u116 116)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u107 Z2234 107),(R (R Z4755 u78 78) u90 90),Z6870⟩⟩,⟨⟨⟨Z139,Z7155,Z139,Z139⟩,Z1466,(R (R Z2654 u20 20) u60 60),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨Z353,(R (R Z7389 u16 16) u116 116),Z353,Z353⟩,Z1782,Z3328,(R (R Z5661 u91 91) u126 126)⟩,⟨⟨(R u109 Z659 109),Z7799,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2038,Z3830,(R Z6474 u116 116)⟩,⟨(R u30 Z1104 30),(R u109 Z2322 109),(R (R Z4863 u96 96) u112 112),(R Z6924 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6967,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1142 u94 94),(R u45 (R u43 Z2395 43) 45),(R (R Z4985 u76 76) u90 90)⟩,⟨⟨(R u65 Z232 65),(R Z7288 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u30 Z1528 30),(R (R Z2782 u120 120) u126 126),(R (R Z5245 u90 90) u126 126)⟩,⟨⟨Z387,Z7471,Z387,Z387⟩,(R (R Z1887 u108 108) u116 116),Z3488,(R (R Z5763 u96 96) u112 112)⟩,⟨(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),Z2066,(R (R Z4152 u78 78) u96 96),Z6745⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7027 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u23 Z1166 23),(R u113 Z2515 113),(R Z5065 u78 78)⟩,⟨⟨Z276,(R Z7317 u16 16),Z276,Z276⟩,(R u23 Z1577 23),Z2853,(R Z5465 u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z7576 u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1970,Z3620,Z6050⟩,⟨(R u84 Z922 84),Z2155,(R Z4564 u96 96),Z6806⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1304 u90 90) u91 91),(R u49 Z2576 49),(R (R (R Z5125 u78 78) u90 90) u126 126)⟩,⟨⟨Z330,(R Z7345 u16 16),Z330,Z330⟩,Z1754,(R u109 Z3151 109),(R (R Z5610 u90 90) u96 96)⟩,⟨⟨(R u43 Z522 43),Z7674,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1991,Z3761,Z6350⟩,⟨Z1076,(R u43 Z2244 43),(R Z4762 u78 78),Z6878⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z7173 u16 16),(R u84 Z173 84),(R u84 Z173 84)⟩,Z1503,(R u113 Z2713 113),(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨⟨Z359,Z7417,Z359,Z359⟩,(R u107 Z1818 107),Z3357,(R (R (R Z5670 u91 91) u96 96) u126 126)⟩,⟨⟨(R Z665 u78 78),(R Z7813 u122 122),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z2046 u111 111),Z3861,(R (R Z6682 u116 116) u122 122)⟩,⟨(R u30 Z1109 30),(R u109 Z2326 109),(R (R Z4899 u120 120) u126 126),(R Z6928 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6977 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1146 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z5010 u76 76) u126 126)⟩,⟨⟨Z244,(R Z7296 u16 16),Z244,Z244⟩,(R u30 Z1532 30),Z2787,(R (R Z5256 u91 91) u126 126)⟩,⟨⟨Z393,(R (R Z7481 u116 116) u122 122),Z393,Z393⟩,(R u45 Z1892 45),Z3496,(R (R Z5774 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2076,(R Z4168 u78 78),(R Z6767 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7051 u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u23 Z1205 23),(R u49 Z2524 49),(R (R Z5089 u78 78) u90 90)⟩,⟨⟨Z289,(R Z7325 u16 16),Z289,Z289⟩,(R u23 Z1586 23),(R Z2864 u64 64),(R (R Z5469 u96 96) u120 120)⟩,⟨⟨Z472,(R Z7630 u122 122),Z472,Z472⟩,Z1979,Z3639,Z6118⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2199,(R (R Z4584 u96 96) u126 126),(R Z6824 u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u30 Z1314 30),(R u113 Z2617 113),(R (R (R Z5133 u78 78) u91 91) u112 112)⟩,⟨⟨Z341,(R Z7377 u16 16),Z341,Z341⟩,Z1770,(R u128 (R u127 Z3239 127) 128),(R (R (R Z5615 u90 90) u96 96) u126 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z7679 u116 116),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1995,Z3774,Z6422⟩,⟨(R Z1090 u87 87),(R u43 Z2251 43),(R Z4774 u96 96),Z6889⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z7186 u16 16) u122 122),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1514 u94 94),(R u113 Z2720 113),(R Z5165 u78 78)⟩,⟨⟨Z366,Z7427,Z366,Z366⟩,(R u107 Z1830 107),Z3380,(R (R Z5696 u91 91) u126 126)⟩,⟨⟨(R Z748 u16 16),(R Z7833 u116 116),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2050,Z3875,Z6716⟩,⟨Z1114,(R u45 Z2331 45),(R (R (R Z4911 u76 76) u78 78) u96 96),Z6933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7010,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1152 23),(R u113 Z2506 113),(R (R (R Z5016 u76 76) u96 96) u112 112)⟩,⟨⟨Z257,(R (R Z7302 u16 16) u116 116),Z257,Z257⟩,(R u30 Z1537 30),(R (R Z2836 u87 87) u120 120),(R (R Z5272 u96 96) u112 112)⟩,⟨⟨Z397,(R (R Z7559 u116 116) u122 122),Z397,Z397⟩,Z1939,Z3601,(R (R (R Z5784 u96 96) u120 120) u126 126)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2099 u112 112) u120 120),(R (R Z4184 u78 78) u126 126),(R (R Z6777 u16 16) u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7060 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1217,(R u49 Z2530 49),(R (R Z5116 u78 78) u90 90)⟩,⟨⟨(R Z297 u78 78),(R Z7329 u16 16),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u30 Z1627 30),(R u113 Z2937 113),(R (R (R Z5588 u90 90) u91 91) u96 96)⟩,⟨⟨Z485,Z7663,Z485,Z485⟩,Z1983,Z3680,(R Z6242 u16 16)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z2205 u108 108) u122 122),(R (R Z4741 u76 76) u96 96),Z6857⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u30 Z1325 30),(R (R Z2650 u20 20) u60 60),(R (R Z5143 u78 78) u112 112)⟩,⟨⟨(R Z349 u87 87),(R Z7384 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1778,Z3317,(R (R (R Z5645 u90 90) u112 112) u126 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z7707 u116 116),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2020,Z3817,Z6438⟩,⟨(R u30 Z1097 30),(R u109 Z2314 109),(R (R Z4847 u91 91) u126 126),(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7200 u122 122),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1518,Z2736,(R (R Z5174 u78 78) u120 120)⟩,⟨⟨(R Z378 u16 16),Z7431,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1850,Z3417,(R (R Z5712 u96 96) u112 112)⟩,⟨⟨Z755,(R Z7843 u116 116),Z755,Z755⟩,Z2055,(R (R Z4052 u76 76) u78 78),Z6724⟩,⟨Z1125,(R u45 Z2335 45),(R (R (R Z4916 u76 76) u78 78) u112 112),(R Z6941 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6964,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1134,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z4956 u76 76) u96 96)⟩,⟨⟨(R u65 Z226 65),Z7268,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1525 30),Z2770,(R (R (R Z5185 u78 78) u112 112) u126 126)⟩,⟨⟨Z384,Z7461,Z384,Z384⟩,Z1876,Z3463,(R (R Z5756 u96 96) u112 112)⟩,⟨(R Z774 u111 111),Z2063,(R (R Z4142 u78 78) u91 91),Z6733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u23 Z1159 23),(R u113 Z2511 113),(R (R Z5061 u78 78) u91 91)⟩,⟨⟨Z271,(R Z7308 u16 16),Z271,Z271⟩,(R u30 Z1544 30),Z2847,(R (R Z5444 u91 91) u96 96)⟩,⟨⟨Z404,(R Z7573 u116 116),Z404,Z404⟩,Z1967,Z3617,(R Z6022 u122 122)⟩,⟨(R Z907 u20 20),(R u109 (R u107 Z2139 107) 109),(R Z4548 u126 126),Z6787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7065 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1279,(R u113 Z2558 113),(R (R Z5121 u78 78) u90 90)⟩,⟨⟨(R u23 Z310 23),(R Z7339 u16 16),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u113 (R u65 Z1723 65) 113),(R u127 (R u109 Z3145 109) 127),(R (R Z5606 u90 90) u126 126)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z7670,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z1988,Z3758,(R Z6278 u16 16)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u107 Z2239 107),(R (R Z4756 u78 78) u91 91),Z6871⟩⟩,⟨⟨⟨Z141,(R Z7156 u122 122),Z141,Z141⟩,(R u30 Z1467 30),(R u49 Z2682 49),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z354,(R Z7392 u16 16),Z354,Z354⟩,Z1784,Z3339,(R (R Z5663 u91 91) u96 96)⟩,⟨⟨(R u109 Z660 109),(R Z7803 u116 116),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2041,Z3831,Z6478⟩,⟨(R u30 Z1106 30),(R u109 Z2323 109),(R (R Z4864 u96 96) u120 120),(R Z6925 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6968,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1143 u94 94),(R Z2456 u64 64),(R (R (R Z4989 u76 76) u90 90) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z7293 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u30 Z1529 30),(R Z2783 u120 120),(R Z5247 u91 91)⟩,⟨⟨Z388,(R Z7474 u116 116),Z388,Z388⟩,(R (R Z1888 u108 108) u116 116),Z3491,(R (R Z5769 u96 96) u112 112)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z2067,(R Z4156 u78 78),(R Z6746 u122 122)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7031,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u23 Z1167 23),(R u113 Z2516 113),(R Z5066 u78 78)⟩,⟨⟨Z277,(R Z7320 u16 16),Z277,Z277⟩,Z1578,Z2856,(R Z5466 u96 96)⟩,⟨⟨(R u65 Z446 65),Z7608,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1972,Z3633,Z6054⟩,⟨(R Z934 u90 90),Z2175,(R (R Z4570 u96 96) u112 112),Z6812⟩⟩,⟨⟨⟨Z88,Z7074,Z88,Z88⟩,(R Z1306 u91 91),(R u49 Z2579 49),(R (R Z5127 u78 78) u91 91)⟩,⟨⟨Z331,(R (R Z7351 u16 16) u122 122),Z331,Z331⟩,Z1755,(R u30 Z3176 30),(R (R Z5611 u90 90) u96 96)⟩,⟨⟨(R u43 Z531 43),Z7675,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1992,Z3762,Z6402⟩,⟨Z1077,(R u43 Z2246 43),(R (R Z4763 u78 78) u112 112),(R Z6885 u16 16)⟩⟩,⟨⟨⟨Z174,(R Z7176 u16 16),Z174,Z174⟩,Z1509,(R u113 Z2714 113),(R (R Z5160 u78 78) u112 112)⟩,⟨⟨Z360,(R Z7418 u116 116),Z360,Z360⟩,(R u107 Z1819 107),Z3373,(R (R Z5678 u91 91) u126 126)⟩,⟨⟨(R u30 Z688 30),Z7820,(R u30 Z688 30),(R u30 Z688 30)⟩,(R Z2047 u111 111),Z3866,(R Z6694 u122 122)⟩,⟨(R u30 Z1110 30),(R u109 Z2327 109),(R (R Z4904 u76 76) u78 78),(R Z6929 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1147 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z5012 u76 76) u96 96)⟩,⟨⟨Z247,(R Z7299 u16 16),Z247,Z247⟩,(R u30 Z1534 30),(R u23 Z2797 23),(R Z5258 u96 96)⟩,⟨⟨Z394,Z7483,Z394,Z394⟩,(R u109 Z1918 109),Z3536,(R (R Z5775 u96 96) u120 120)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2079,(R (R Z4170 u78 78) u112 112),(R Z6771 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7053 u16 16),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u23 Z1209 23),(R u49 Z2525 49),(R (R Z5092 u78 78) u96 96)⟩,⟨⟨Z292,(R Z7326 u16 16),Z292,Z292⟩,(R u23 Z1589 23),(R Z2866 u64 64),(R (R Z5471 u96 96) u126 126)⟩,⟨⟨Z475,Z7637,Z475,Z475⟩,Z1980,Z3641,Z6182⟩,⟨(R u84 Z1018 84),(R (R Z2202 u108 108) u122 122),(R Z4668 u126 126),Z6825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7111,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1316,(R (R Z2626 u116 116) u123 123),(R (R (R Z5134 u78 78) u91 91) u120 120)⟩,⟨⟨Z344,(R (R Z7378 u16 16) u116 116),Z344,Z344⟩,Z1774,(R u128 (R u127 Z3241 127) 128),(R (R Z5628 u90 90) u120 120)⟩,⟨⟨(R Z587 u16 16),(R (R Z7680 u116 116) u122 122),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1996,Z3793,Z6426⟩,⟨(R Z1091 u87 87),(R u45 Z2299 45),(R Z4803 u96 96),Z6894⟩⟩,⟨⟨⟨(R u84 Z186 84),Z7191,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1515 u94 94),(R u113 Z2725 113),(R (R Z5167 u78 78) u112 112)⟩,⟨⟨Z369,Z7428,Z369,Z369⟩,Z1833,Z3392,(R (R (R Z5700 u91 91) u112 112) u126 126)⟩,⟨⟨(R Z749 u16 16),(R Z7834 u116 116),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2051,Z3881,Z6718⟩,⟨(R u30 Z1115 30),(R u45 Z2332 45),(R (R Z4912 u76 76) u78 78),Z6934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7016,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u23 Z1153 23),(R u113 Z2507 113),(R (R (R Z5019 u76 76) u96 96) u126 126)⟩,⟨⟨Z262,(R Z7303 u16 16),Z262,Z262⟩,(R u30 Z1538 30),Z2841,(R (R Z5275 u96 96) u126 126)⟩,⟨⟨Z399,(R Z7564 u122 122),Z399,Z399⟩,Z1943,Z3602,(R (R Z5833 u120 120) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2100 u112 112) u120 120),(R Z4216 u96 96),Z6779⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7061 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R u49 Z2531 49),(R (R (R Z5117 u78 78) u90 90) u96 96)⟩,⟨⟨(R Z298 u78 78),(R Z7335 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z2942 u122 122) u123 123),(R (R Z5592 u90 90) u91 91)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z7665 u122 122),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1984,Z3684,(R Z6246 u16 16)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u43 Z2212 43),(R (R Z4747 u76 76) u120 120),(R Z6858 u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7126 u122 122),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u30 Z1326 30),(R Z2651 u20 20),(R (R Z5146 u78 78) u126 126)⟩,⟨⟨(R Z350 u87 87),(R Z7385 u16 16),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1779,Z3318,(R (R (R Z5648 u90 90) u120 120) u126 126)⟩,⟨⟨(R u45 Z622 45),(R (R Z7725 u116 116) u122 122),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2021,Z3823,(R Z6442 u122 122)⟩,⟨(R u30 Z1100 30),(R u109 Z2315 109),(R Z4849 u96 96),(R Z6918 u16 16)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7230,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u30 Z1520 30),Z2745,(R (R Z5176 u78 78) u126 126)⟩,⟨⟨Z380,(R Z7432 u122 122),Z380,Z380⟩,Z1853,Z3433,(R (R Z5715 u96 96) u126 126)⟩,⟨⟨Z758,(R (R Z7846 u116 116) u122 122),Z758,Z758⟩,Z2057,(R (R Z4084 u76 76) u96 96),Z6725⟩,⟨Z1127,(R u45 Z2336 45),(R (R (R Z4917 u76 76) u78 78) u120 120),Z6942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6965,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1137,(R u45 (R u43 Z2383 43) 45),(R (R Z4964 u76 76) u126 126)⟩,⟨⟨(R u65 Z227 65),Z7279,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 Z1526 30),Z2779,(R (R (R Z5188 u78 78) u120 120) u126 126)⟩,⟨⟨Z385,Z7468,Z385,Z385⟩,(R (R Z1884 u108 108) u116 116),Z3464,(R (R Z5757 u96 96) u120 120)⟩,⟨(R Z775 u111 111),Z2064,(R (R Z4144 u78 78) u91 91),Z6736⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u23 Z1160 23),(R u113 Z2512 113),(R (R Z5063 u78 78) u96 96)⟩,⟨⟨Z272,(R Z7312 u16 16),Z272,Z272⟩,Z1572,Z2850,(R (R Z5452 u91 91) u126 126)⟩,⟨⟨Z405,Z7574,Z405,Z405⟩,Z1968,Z3618,(R Z6038 u16 16)⟩,⟨Z908,(R u109 (R u107 Z2140 107) 109),(R Z4556 u96 96),Z6790⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7066 u16 16) u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1299,(R (R Z2574 u116 116) u122 122),(R (R (R Z5122 u78 78) u90 90) u112 112)⟩,⟨⟨(R u23 Z320 23),(R Z7340 u16 16),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1731,(R u127 (R u109 Z3147 109) 127),(R (R Z5608 u90 90) u96 96)⟩,⟨⟨Z512,(R Z7671 u122 122),Z512,Z512⟩,Z1989,Z3759,Z6298⟩,⟨Z1042,(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z4757 u78 78),(R Z6872 u122 122)⟩⟩,⟨⟨⟨Z159,(R Z7161 u122 122),Z159,Z159⟩,(R u30 Z1468 30),(R u113 Z2708 113),(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨Z356,Z7405,Z356,Z356⟩,(R u43 Z1789 43),Z3352,(R (R (R Z5667 u91 91) u96 96) u112 112)⟩,⟨⟨(R u109 Z663 109),Z7804,(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z2043 u111 111),Z3847,(R Z6486 u122 122)⟩,⟨Z1107,(R u109 Z2324 109),(R Z4881 u126 126),(R Z6926 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6975,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1144,(R Z2457 u16 16),(R (R (R Z5000 u76 76) u91 91) u126 126)⟩,⟨⟨(R u65 Z237 65),(R Z7294 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u30 Z1530 30),(R (R Z2784 u120 120) u126 126),(R (R Z5248 u91 91) u96 96)⟩,⟨⟨Z389,Z7475,Z389,Z389⟩,(R (R Z1889 u108 108) u116 116),Z3493,(R (R Z5770 u96 96) u120 120)⟩,⟨(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),Z2068,(R Z4160 u78 78),Z6758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7034 u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u23 Z1172 23),(R u113 Z2521 113),(R (R Z5068 u78 78) u112 112)⟩,⟨⟨Z285,(R Z7321 u16 16),Z285,Z285⟩,(R u23 Z1580 23),Z2859,(R Z5467 u96 96)⟩,⟨⟨Z459,Z7619,Z459,Z459⟩,Z1973,Z3635,Z6086⟩,⟨(R (R Z988 u87 87) u91 91),Z2177,(R (R Z4572 u96 96) u112 112),Z6822⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7075,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u30 Z1312 30),(R u113 Z2613 113),(R (R (R Z5128 u78 78) u91 91) u96 96)⟩,⟨⟨Z333,(R Z7371 u16 16),Z333,Z333⟩,Z1756,(R u30 Z3178 30),(R (R (R Z5612 u90 90) u96 96) u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z7676 u122 122),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1993,Z3763,Z6406⟩,⟨Z1078,(R u43 Z2247 43),(R (R Z4764 u78 78) u120 120),Z6886⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z7177 u16 16),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1510,(R u113 Z2718 113),(R (R Z5161 u78 78) u120 120)⟩,⟨⟨Z363,Z7419,Z363,Z363⟩,(R u107 Z1827 107),Z3375,(R (R Z5685 u91 91) u126 126)⟩,⟨⟨(R Z746 u16 16),(R Z7821 u122 122),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z2048 u111 111),Z3868,Z6713⟩,⟨(R u30 Z1112 30),(R (R u109 Z2328 109) u111 111),(R (R (R Z4908 u76 76) u78 78) u90 90),(R (R Z6930 u16 16) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6979,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1149 23),(R u49 Z2490 49),(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z255,(R Z7300 u16 16),Z255,Z255⟩,(R u30 Z1535 30),(R u127 Z2827 127),(R Z5268 u96 96)⟩,⟨⟨Z395,(R Z7499 u122 122),Z395,Z395⟩,(R u109 Z1925 109),Z3540,(R (R (R Z5779 u96 96) u112 112) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2082,(R (R Z4172 u78 78) u112 112),(R Z6773 u16 16)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7055 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u23 Z1210 23),(R u49 Z2526 49),(R (R Z5100 u78 78) u126 126)⟩,⟨⟨(R Z294 u78 78),(R (R Z7327 u16 16) u116 116),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u127 Z1614 127),Z2893,(R (R Z5501 u112 112) u126 126)⟩,⟨⟨Z478,(R Z7641 u122 122),Z478,Z478⟩,Z1981,Z3672,Z6218⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z2203 u108 108),(R (R Z4704 u112 112) u126 126),Z6833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7112,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1317,Z2634,(R (R (R Z5136 u78 78) u91 91) u126 126)⟩,⟨⟨(R Z347 u87 87),(R Z7379 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1775,(R u128 (R u127 Z3246 127) 128),(R (R Z5636 u90 90) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z7682,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2017,Z3794,(R Z6430 u116 116)⟩,⟨(R Z1094 u87 87),(R u45 Z2301 45),(R (R Z4828 u90 90) u96 96),Z6895⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7196,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1516 u94 94),(R u113 Z2726 113),(R (R Z5170 u78 78) u126 126)⟩,⟨⟨Z372,(R Z7429 u116 116),Z372,Z372⟩,Z1837,Z3394,(R (R (R Z5703 u91 91) u120 120) u126 126)⟩,⟨⟨Z750,Z7837,Z750,Z750⟩,Z2052,(R Z3980 u78 78),Z6719⟩,⟨Z1122,(R u45 Z2333 45),(R (R Z4913 u76 76) u78 78),Z6939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u23 Z1154 23),(R u113 Z2508 113),(R (R Z5045 u76 76) u126 126)⟩,⟨⟨Z267,(R Z7304 u16 16),Z267,Z267⟩,(R u30 Z1539 30),Z2843,(R (R Z5303 u112 112) u120 120)⟩,⟨⟨Z400,Z7570,Z400,Z400⟩,Z1956,Z3613,(R (R Z5855 u112 112) u126 126)⟩,⟨Z883,(R (R Z2101 u112 112) u120 120),(R Z4248 u126 126),Z6781⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7062 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1239 84),(R u49 Z2532 49),(R (R Z5118 u78 78) u90 90)⟩,⟨⟨(R Z299 u78 78),(R Z7336 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u49 (R u1 Z1688 1) 49),Z2965,(R (R (R Z5596 u90 90) u91 91) u126 126)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z7667,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1985,Z3708,(R Z6266 u16 16)⟩,⟨(R u84 Z1027 84),(R u43 Z2214 43),(R (R Z4749 u76 76) u126 126),Z6859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7145,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1327,(R (R Z2652 u20 20) u60 60),(R (R Z5148 u78 78) u96 96)⟩,⟨⟨(R Z351 u87 87),(R (R Z7386 u16 16) u122 122),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1780,Z3323,(R (R Z5653 u91 91) u96 96)⟩,⟨⟨(R u45 Z634 45),Z7797,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2029,Z3826,Z6466⟩,⟨Z1101,(R u109 Z2316 109),(R Z4859 u96 96),(R Z6919 u16 16)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7232,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u30 Z1521 30),Z2748,(R (R Z5179 u78 78) u120 120)⟩,⟨⟨Z381,Z7438,Z381,Z381⟩,Z1856,Z3434,(R (R Z5743 u112 112) u120 120)⟩,⟨Z767,Z2059,(R (R Z4108 u76 76) u120 120),Z6727⟩,⟨Z1128,(R u45 Z2337 45),(R (R (R Z4919 u76 76) u78 78) u126 126),Z6943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6966 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1140,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4981 u76 76) u90 90) u96 96)⟩,⟨⟨(R u65 Z231 65),(R (R Z7285 u116 116) u122 122),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u30 Z1527 30),(R (R Z2781 u120 120) u126 126),(R (R Z5237 u90 90) u96 96)⟩,⟨⟨Z386,(R Z7469 u116 116),Z386,Z386⟩,(R Z1885 u108 108),Z3467,(R Z5761 u96 96)⟩,⟨(R Z776 u111 111),Z2065,(R Z4148 u78 78),Z6742⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7025 u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u23 Z1161 23),(R u113 Z2513 113),(R Z5064 u78 78)⟩,⟨⟨Z273,(R Z7314 u16 16),Z273,Z273⟩,(R u23 Z1574 23),Z2852,(R Z5464 u96 96)⟩,⟨⟨(R u65 Z437 65),Z7575,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1969,Z3619,Z6042⟩,⟨(R u84 Z921 84),(R u109 (R u107 Z2141 107) 109),(R Z4560 u96 96),Z6800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1301 u90 90) u91 91),Z2575,(R (R (R Z5123 u78 78) u90 90) u120 120)⟩,⟨⟨Z328,(R (R Z7341 u16 16) u122 122),Z328,Z328⟩,Z1742,(R u109 Z3150 109),(R (R Z5609 u90 90) u96 96)⟩,⟨⟨(R u43 Z519 43),(R Z7673 u116 116),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1990,Z3760,Z6302⟩,⟨(R u23 Z1044 23),(R u43 Z2243 43),(R (R Z4758 u78 78) u96 96),(R Z6875 u116 116)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7164 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 Z1471 30),(R u113 Z2712 113),(R (R (R Z5153 u78 78) u96 96) u120 120)⟩,⟨⟨Z357,Z7411,Z357,Z357⟩,(R u107 Z1815 107),Z3353,(R (R (R Z5668 u91 91) u96 96) u120 120)⟩,⟨⟨(R u109 Z664 109),(R (R Z7810 u116 116) u122 122),(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z2044 u111 111),Z3854,(R Z6674 u116 116)⟩,⟨Z1108,(R u109 Z2325 109),(R Z4892 u126 126),(R (R Z6927 u16 16) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6976,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1145 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R u65 Z239 65),(R Z7295 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u30 Z1531 30),(R (R Z2786 u120 120) u126 126),(R (R Z5253 u91 91) u112 112)⟩,⟨⟨Z392,Z7476,Z392,Z392⟩,Z1890,Z3495,(R (R Z5772 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2069,(R Z4164 u78 78),(R Z6764 u16 16)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7047,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1201,(R u49 Z2523 49),(R (R Z5071 u78 78) u126 126)⟩,⟨⟨Z286,(R Z7324 u16 16),Z286,Z286⟩,(R u23 Z1583 23),(R Z2861 u64 64),(R (R Z5468 u96 96) u112 112)⟩,⟨⟨Z471,(R Z7623 u116 116),Z471,Z471⟩,Z1975,Z3637,(R Z6094 u122 122)⟩,⟨(R u84 Z1016 84),Z2178,(R (R Z4576 u96 96) u120 120),Z6823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7076,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 Z1313 30),(R u113 Z2614 113),(R (R Z5129 u78 78) u91 91)⟩,⟨⟨Z335,(R (R Z7372 u16 16) u116 116),Z335,Z335⟩,Z1768,(R Z3179 u64 64),(R (R (R Z5613 u90 90) u96 96) u120 120)⟩,⟨⟨(R u107 Z556 107),(R Z7678 u116 116),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1994,Z3764,Z6418⟩,⟨(R Z1089 u87 87),(R u43 Z2249 43),(R (R Z4766 u78 78) u126 126),Z6887⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z7182 u16 16),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1513 u94 94),(R u113 Z2719 113),(R (R Z5163 u78 78) u126 126)⟩,⟨⟨Z365,Z7420,Z365,Z365⟩,(R u107 Z1828 107),Z3378,(R (R Z5691 u91 91) u126 126)⟩,⟨⟨(R Z747 u16 16),(R Z7824 u116 116),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2049,Z3874,(R Z6715 u16 16)⟩,⟨(R u30 Z1113 30),(R u45 Z2330 45),(R (R Z4910 u76 76) u78 78),Z6932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7009,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1151 23),(R u49 Z2505 49),(R (R Z5015 u76 76) u96 96)⟩,⟨⟨Z256,(R Z7301 u16 16),Z256,Z256⟩,(R u30 Z1536 30),(R u127 Z2830 127),(R Z5269 u96 96)⟩,⟨⟨Z396,(R Z7510 u122 122),Z396,Z396⟩,(R u109 Z1931 109),Z3553,(R (R (R Z5781 u96 96) u112 112) u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2088,(R (R Z4176 u78 78) u120 120),(R Z6775 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7056 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u23 Z1211 23),(R u49 Z2529 49),(R (R (R Z5115 u78 78) u90 90) u91 91)⟩,⟨⟨(R Z295 u78 78),(R Z7328 u16 16),(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R (R Z1619 u87 87) u91 91) u96 96),(R u49 Z2902 49),(R (R Z5504 u120 120) u126 126)⟩,⟨⟨Z484,Z7661,Z484,Z484⟩,Z1982,Z3675,(R Z6234 u16 16)⟩,⟨(R u84 Z1021 84),(R (R Z2204 u108 108) u122 122),(R (R Z4733 u76 76) u78 78),Z6856⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7113 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 Z1324 30),Z2640,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨Z348,(R (R Z7383 u16 16) u116 116),Z348,Z348⟩,Z1776,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R Z5641 u90 90) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z7685 u122 122),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2018,Z3800,Z6434⟩,⟨Z1095,(R u45 Z2309 45),(R (R Z4839 u91 91) u96 96),Z6898⟩⟩,⟨⟨⟨Z194,(R Z7197 u116 116),Z194,Z194⟩,(R Z1517 u94 94),Z2734,(R (R Z5173 u78 78) u112 112)⟩,⟨⟨(R Z377 u16 16),Z7430,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1849,Z3399,(R Z5708 u96 96)⟩,⟨⟨Z753,(R Z7838 u122 122),Z753,Z753⟩,Z2054,(R Z4012 u96 96),Z6723⟩,⟨Z1124,(R u45 Z2334 45),(R (R Z4915 u76 76) u78 78),Z6940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7019,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u23 Z1155 23),(R u113 Z2509 113),(R (R (R Z5049 u76 76) u112 112) u126 126)⟩,⟨⟨Z268,(R (R Z7305 u16 16) u122 122),Z268,Z268⟩,(R u30 Z1540 30),Z2844,(R Z5432 u90 90)⟩,⟨⟨Z402,Z7571,Z402,Z402⟩,Z1962,Z3614,(R (R (R Z5864 u112 112) u120 120) u126 126)⟩,⟨(R Z905 u20 20),(R u45 (R u43 Z2103 43) 45),(R (R Z4432 u90 90) u96 96),Z6785⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7063 u16 16) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1251 u87 87) u96 96) u120 120),(R u113 Z2554 113),(R (R Z5119 u78 78) u90 90)⟩,⟨⟨Z300,(R Z7337 u16 16),Z300,Z300⟩,(R u113 (R u65 Z1714 65) 113),(R Z2968 u60 60),(R (R Z5598 u90 90) u96 96)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z7668 u116 116),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1986,Z3712,(R Z6270 u16 16)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u107 Z2232 107),(R Z4751 u78 78),(R Z6869 u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7152,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1371,(R (R Z2653 u20 20) u60 60),(R (R Z5149 u78 78) u96 96)⟩,⟨⟨(R Z352 u87 87),(R (R Z7388 u16 16) u116 116),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1781,Z3327,(R (R Z5658 u91 91) u112 112)⟩,⟨⟨(R u109 Z657 109),(R Z7798 u116 116),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2032,Z3829,Z6470⟩,⟨(R u30 Z1103 30),(R u109 Z2317 109),(R Z4862 u96 96),(R Z6920 u16 16)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7246 u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u30 Z1522 30),Z2749,(R (R Z5181 u78 78) u126 126)⟩,⟨⟨Z382,(R Z7439 u116 116),Z382,Z382⟩,Z1864,Z3439,(R (R Z5745 u112 112) u126 126)⟩,⟨(R Z772 u111 111),Z2060,(R Z4124 u78 78),Z6728⟩,⟨Z1131,(R u45 Z2339 45),(R (R Z4927 u76 76) u96 96),Z6951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14532 ok14532)
