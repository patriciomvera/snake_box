import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31596 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 65089) (lf 15969252575244) (lf 3589)) (node (lf 85667) (lf 14182024780864) (lf 85667) (lf 85667)) (node (lf 50691767) (lf 7261197895761964) (lf 50691767) (lf 50691767)) (node (lf 8811378329097370) (lf 29976715306) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4758336132710927364) (lf 200999) (lf 13492681738288) (lf 4758336132710927364)) (node (lf 31317117577) (lf 6767925729979408) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 7895480549809210) (lf 54366919) (lf 54366919)) (node (lf 28625477) (lf 31197024316) (lf 28625477) (lf 28625477))) (node (node (lf 10884489741) (lf 221527) (lf 12116920652838) (lf 10884489741)) (node (lf 12868113) (lf 6768201681630232) (lf 12868113) (lf 12868113)) (node (lf 16247378252996) (lf 17484844953696) (lf 16247378252996) (lf 16247378252996)) (node (lf 34019330733) (lf 8174062599686152) (lf 34019330733) (lf 34019330733))) (node (node (lf 9857679021583368) (lf 13422887981086) (lf 13080339183664) (lf 9857679021583368)) (node (lf 8739122729) (lf 8951007962242078) (lf 8739122729) (lf 8739122729)) (node (lf 8600134121530564) (lf 14523469160462) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31780407) (lf 12251944200204) (lf 31780407) (lf 31780407)))) (node (node (node (lf 83595) (lf 203659) (lf 7329775907523598) (lf 83595)) (node (lf 10347921624810502) (lf 17344202864712) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 98881) (lf 8880641096588332) (lf 98881) (lf 98881)) (node (lf 114271) (lf 32804497450) (lf 114271) (lf 114271))) (node (node (lf 7048438653193348) (lf 203057) (lf 16245755795536) (lf 7048438653193348)) (node (lf 10492234942923786) (lf 7261743893483536) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877872648) (lf 7473131447949376) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29151847) (lf 16246171031632) (lf 29151847) (lf 29151847))) (node (node (lf 14317311564936) (lf 207209) (lf 14315952306214) (lf 14317311564936)) (node (lf 91699) (lf 14176644799512) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 15349175054344) (lf 10892384841) (lf 10892384841)) (node (lf 66969319) (lf 6486037360566280) (lf 66969319) (lf 66969319))) (node (node (lf 79499) (lf 13216730873896) (lf 8601228238968880) (lf 79499)) (node (lf 48590489) (lf 8948672842192936) (lf 48590489) (lf 48590489)) (node (lf 108231) (lf 15972888006676) (lf 108231) (lf 108231)) (node (lf 32831035) (lf 13078728558604) (lf 32831035) (lf 32831035)))) (node (node (node (lf 39129733) (lf 206093) (lf 7331425174977550) (lf 39129733)) (node (lf 14103629349) (lf 17484863044704) (lf 14103629349) (lf 14103629349)) (node (lf 25953923248) (lf 8879268049220662) (lf 25953923248) (lf 25953923248)) (node (lf 15491736379552) (lf 16795918460976) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10346570253) (lf 209815) (lf 14315683861540) (lf 10346570253)) (node (lf 14645748269) (lf 8881874289082384) (lf 14645748269) (lf 14645748269)) (node (lf 7614145052117128) (lf 17343110508608) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31773257) (lf 18269345800) (lf 31773257) (lf 31773257))) (node (node (lf 9716662359303172) (lf 213369) (lf 16791205077034) (lf 9716662359303172)) (node (lf 64317093) (lf 11566109970462) (lf 64317093) (lf 64317093)) (node (lf 13040390673) (lf 58540044) (lf 13040390673) (lf 13040390673)) (node (lf 55889) (lf 8386543223336968) (lf 55889) (lf 55889))) (node (node (lf 10069198377856014) (lf 14044990838828) (lf 16379960391736) (lf 10069198377856014)) (node (lf 8471209515) (lf 7261197358891048) (lf 8471209515) (lf 8471209515)) (node (lf 31769177) (lf 31197053032) (lf 31769177) (lf 31769177)) (node (lf 32827965) (lf 31165797388) (lf 32827965) (lf 32827965)))) (node (node (node (lf 39657095) (lf 214297) (lf 14313536387092) (lf 39657095)) (node (lf 14107824649) (lf 8947707548285968) (lf 14107824649) (lf 14107824649)) (node (lf 28642218693) (lf 8881879389356086) (lf 28642218693) (lf 28642218693)) (node (lf 120551) (lf 14526164535352) (lf 120551) (lf 120551))) (node (node (lf 54338191) (lf 212301) (lf 6908803342692388) (lf 54338191)) (node (lf 62743207) (lf 11565304664088) (lf 62743207) (lf 62743207)) (node (lf 14651005453) (lf 17344721121356) (lf 14651005453) (lf 14651005453)) (node (lf 28087851) (lf 6484113215203336) (lf 28087851) (lf 28087851))) (node (node (lf 14430743) (lf 15415078076432) (lf 32779565098) (lf 14430743)) (node (lf 5588619561984091158) (lf 12803060560926) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15421268398224) (lf 29980392460) (lf 15421268398224) (lf 15421268398224)) (node (lf 16808995413) (lf 8317823746088968) (lf 16808995413) (lf 16808995413))) (node (node (lf 50676377) (lf 13219146793018) (lf 16795500060732) (lf 50676377)) (node (lf 97855) (lf 15415742873640) (lf 97855) (lf 97855)) (node (lf 6237280849675981850) (lf 14523475451942) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34291445487) (lf 14317562913804) (lf 34291445487) (lf 34291445487))))) (node (node (node (node (lf 9735) (lf 32830017) (lf 16383181627404) (lf 9735)) (node (lf 10276865685341188) (lf 15418975371328) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 66945727) (lf 8879679023906860) (lf 66945727) (lf 66945727)) (node (lf 24422989) (lf 55343146) (lf 24422989) (lf 24422989))) (node (node (lf 22720877191) (lf 208167) (lf 15967656661048) (lf 22720877191)) (node (lf 31321313929) (lf 6768200607888400) (lf 31321313929) (lf 31321313929)) (node (lf 54365831) (lf 8881879926227002) (lf 54365831) (lf 54365831)) (node (lf 26511909) (lf 32002333756) (lf 26511909) (lf 26511909))) (node (node (lf 9575653213215752) (lf 211297) (lf 15965226030118) (lf 9575653213215752)) (node (lf 10700453749739536) (lf 7894513913724952) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 14918915599) (lf 29966211080) (lf 14918915599) (lf 14918915599)) (node (lf 17349179197612) (lf 11425702497288) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 21649238665) (lf 13426109218846) (lf 16241447172144) (lf 21649238665)) (node (lf 16255315497) (lf 15414400696350) (lf 16255315497) (lf 16255315497)) (node (lf 48729) (lf 15349176627214) (lf 48729) (lf 48729)) (node (lf 66973415) (lf 22053668876) (lf 66973415) (lf 66973415)))) (node (node (node (lf 6836920372497540) (lf 208131) (lf 6274931931766798) (lf 6836920372497540)) (node (lf 10351222038742022) (lf 17482178690124) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740696625) (lf 8881053413451820) (lf 8740696625) (lf 8740696625)) (node (lf 48671) (lf 15349185540144) (lf 48671) (lf 48671))) (node (node (lf 71179) (lf 205107) (lf 16798732839016) (lf 71179)) (node (lf 6588487181) (lf 8950593766330384) (lf 6588487181) (lf 6588487181)) (node (lf 31327621831) (lf 8950875086690368) (lf 31327621831) (lf 31327621831)) (node (lf 62771943) (lf 16386432490600) (lf 62771943) (lf 62771943))) (node (node (lf 39660179) (lf 209261) (lf 16789862905894) (lf 39660179)) (node (lf 10770410849977362) (lf 8881050729097240) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 13040393801) (lf 14311926571016) (lf 13040393801) (lf 13040393801)) (node (lf 29153897) (lf 8174887233413128) (lf 29153897) (lf 29153897))) (node (node (lf 49100427) (lf 15419379335208) (lf 13492926052402) (lf 49100427)) (node (lf 50688665) (lf 7260510164118568) (lf 50688665) (lf 50688665)) (node (lf 126687) (lf 55394346) (lf 126687) (lf 126687)) (node (lf 66976507) (lf 16239836547084) (lf 66976507) (lf 66976507)))) (node (node (node (lf 51718789) (lf 213265) (lf 12116141563924) (lf 51718789)) (node (lf 7661178377) (lf 34134097016) (lf 7661178377) (lf 7661178377)) (node (lf 99907) (lf 13218598649910) (lf 99907) (lf 99907)) (node (lf 58981) (lf 28366633010) (lf 58981) (lf 58981))) (node (node (lf 9434640309819914) (lf 198981) (lf 6274934884556836) (lf 9434640309819914)) (node (lf 14641547789) (lf 8954167179147280) (lf 14641547789) (lf 14641547789)) (node (lf 8177645701662856) (lf 7895344989902920) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489412817325690920) (lf 15961199482888) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 76435) (lf 199555) (lf 16241715602474) (lf 76435)) (node (lf 64320149) (lf 11840987879454) (lf 64320149) (lf 64320149)) (node (lf 30253883085) (lf 29974088716) (lf 30253883085) (lf 30253883085)) (node (lf 27566641) (lf 14311925774344) (lf 27566641) (lf 27566641))) (node (node (lf 25677872783) (lf 23128240172) (lf 8177092699136056) (lf 25677872783)) (node (lf 17205419664538) (lf 8879678487035944) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765017) (lf 15346766466084) (lf 31765017) (lf 31765017)) (node (lf 34023009005) (lf 12255702310924) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 6977933276680327) (lf 213279) (lf 12116681580580) (lf 6977933276680327)) (node (lf 24874667685) (lf 7048438636105744) (lf 24874667685) (lf 24874667685)) (node (lf 30791801541) (lf 8954172279420982) (lf 30791801541) (lf 30791801541)) (node (lf 124651) (lf 15972897443896) (lf 124651) (lf 124651))) (node (node (lf 54337159) (lf 213327) (lf 14315683870756) (lf 54337159)) (node (lf 50155151) (lf 7470927055968280) (lf 50155151) (lf 50155151)) (node (lf 5984585725245949964) (lf 8881057976854606) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65920747) (lf 12116138418184) (lf 65920747) (lf 65920747))) (node (node (lf 41758355) (lf 13421544225816) (lf 14319978842154) (lf 41758355)) (node (lf 33200369331) (lf 7261196016713758) (lf 33200369331) (lf 33200369331)) (node (lf 108227) (lf 29985120268) (lf 108227) (lf 108227)) (node (lf 13097123365570644) (lf 8389841758244872) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 59081377) (lf 14044994508858) (lf 16386939738172) (lf 59081377)) (node (lf 8740695583) (lf 17477328760872) (lf 8740695583) (lf 8740695583)) (node (lf 128733) (lf 14524549197862) (lf 128733) (lf 128733)) (node (lf 17557085600958) (lf 15967641956364) (lf 17557085600958) (lf 17557085600958))))) (node (node (node (node (lf 71301) (lf 62049) (lf 16799258171404) (lf 71301)) (node (lf 10280714512909316) (lf 17343530989632) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 50165407) (lf 8880228779724844) (lf 50165407) (lf 50165407)) (node (lf 66437853) (lf 28371355690) (lf 66437853) (lf 66437853))) (node (node (lf 20573393541) (lf 199979) (lf 26348652604) (lf 20573393541)) (node (lf 8175441434724488) (lf 7050087903559696) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 9816541705) (lf 8954172816291898) (lf 9816541705) (lf 9816541705)) (node (lf 61196965) (lf 14319174328382) (lf 61196965) (lf 61196965))) (node (node (lf 28089589385) (lf 220075) (lf 6486178826052646) (lf 28089589385)) (node (lf 50684585) (lf 7472851201331224) (lf 50684585) (lf 50684585)) (node (lf 6020685853485730830) (lf 15346759126024) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17349177612460) (lf 12250333598728) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 6484940155332744) (lf 21918969886) (lf 8175854674803760) (lf 6484940155332744)) (node (lf 16257413657) (lf 17475986583582) (lf 16257413657) (lf 16257413657)) (node (lf 60999) (lf 15972886433806) (lf 60999) (lf 60999)) (node (lf 31780457) (lf 41973772) (lf 31780457) (lf 31780457)))) (node (node (node (lf 9703941) (lf 200969) (lf 8174888038719502) (lf 9703941)) (node (lf 48057991) (lf 27700031566) (lf 48057991) (lf 48057991)) (node (lf 17070641) (lf 8952246791880748) (lf 17070641) (lf 17070641)) (node (lf 114335) (lf 14526162438192) (lf 114335) (lf 114335))) (node (node (lf 4794436536768141323) (lf 198969) (lf 11429460593700) (lf 4794436536768141323)) (node (lf 14641550885) (lf 8880499899537424) (lf 14641550885) (lf 14641550885)) (node (lf 28104297097) (lf 8951012525644864) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 16799286225004) (lf 64872167) (lf 64872167))) (node (node (lf 47001235) (lf 209263) (lf 12255702310954) (lf 47001235)) (node (lf 49114803) (lf 8952244107526168) (lf 49114803) (lf 49114803)) (node (lf 13040393745) (lf 15972884860936) (lf 13040393745) (lf 13040393745)) (node (lf 56937) (lf 7330599735944200) (lf 56937) (lf 56937))) (node (node (lf 29569922196) (lf 17480963652648) (lf 6909217538604082) (lf 29569922196)) (node (lf 8471737907) (lf 8949360036965416) (lf 8471737907) (lf 8471737907)) (node (lf 126615) (lf 28368257080) (lf 126615) (lf 126615)) (node (lf 66975475) (lf 15965226028044) (lf 66975475) (lf 66975475)))) (node (node (node (lf 3936775) (lf 198933) (lf 19879973908) (lf 3936775)) (node (lf 6587435529) (lf 6765864145661968) (lf 6587435529) (lf 6587435529)) (node (lf 104131) (lf 13768354467894) (lf 104131) (lf 104131)) (node (lf 58987) (lf 15972895871026) (lf 58987) (lf 58987))) (node (node (lf 4165213707) (lf 206149) (lf 8174890991509540) (lf 4165213707)) (node (lf 46226084) (lf 10878109891608) (lf 46226084) (lf 46226084)) (node (lf 61709003) (lf 17344184250440) (lf 61709003) (lf 61709003)) (node (lf 31333140648) (lf 6483700898339848) (lf 31333140648) (lf 31333140648))) (node (node (lf 55915157) (lf 211867) (lf 16242520911914) (lf 55915157)) (node (lf 32797451412) (lf 6767927609027614) (lf 32797451412) (lf 32797451412)) (node (lf 30253883025) (lf 29976715276) (lf 30253883025) (lf 30253883025)) (node (lf 64875251) (lf 16785836374024) (lf 64875251) (lf 64875251))) (node (node (lf 7824008685366414) (lf 12806293058614) (lf 16243326221372) (lf 7824008685366414)) (node (lf 16794286651) (lf 8880228242853928) (lf 16794286651) (lf 16794286651)) (node (lf 59093705) (lf 28362962980) (lf 59093705) (lf 59093705)) (node (lf 34022746332) (lf 13492657610764) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 3359904261) (lf 220447) (lf 22322116646) (lf 3359904261)) (node (lf 31319216807) (lf 11564230922256) (lf 31319216807) (lf 31319216807)) (node (lf 8036082504795268) (lf 7472306008916026) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 100003) (lf 16795920558136) (lf 100003) (lf 100003))) (node (node (lf 2285640201) (lf 211285) (lf 16789594470436) (lf 2285640201)) (node (lf 25547590798) (lf 8948670694709272) (lf 25547590798) (lf 25547590798)) (node (lf 31863445189) (lf 17482429034574) (lf 31863445189) (lf 31863445189)) (node (lf 32823885) (lf 14315161690120) (lf 32823885) (lf 32823885))) (node (node (lf 48049799) (lf 13425302336536) (lf 16248963387434) (lf 48049799)) (node (lf 25683650215) (lf 8879677144858654) (lf 25683650215) (lf 25683650215)) (node (lf 15727897109) (lf 31733897228) (lf 15727897109) (lf 15727897109)) (node (lf 64349909) (lf 12113699413004) (lf 64349909) (lf 64349909))) (node (node (lf 30249665169) (lf 25007288378) (lf 8177093504442430) (lf 30249665169)) (node (lf 17062196791) (lf 8878991829134380) (lf 17062196791) (lf 17062196791)) (node (lf 128735) (lf 15349988228134) (lf 128735) (lf 128735)) (node (lf 33356409) (lf 27938289676) (lf 33356409) (lf 33356409))))) (node (node (node (node (lf 71303) (lf 197891) (lf 13078212672526) (lf 71303)) (node (lf 45435525) (lf 14183106911304) (lf 45435525) (lf 45435525)) (node (lf 66944695) (lf 8880503657633836) (lf 66944695) (lf 66944695)) (node (lf 113365) (lf 31197024298) (lf 113365) (lf 113365))) (node (node (lf 27022140041) (lf 208171) (lf 31985818684) (lf 27022140041)) (node (lf 10488934528992266) (lf 13213498376208) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14112033289) (lf 13769696645184) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 14527778299972) (lf 64342725) (lf 64342725))) (node (node (lf 28093784713) (lf 207203) (lf 12666679619622) (lf 28093784713)) (node (lf 23801975441) (lf 7262019845134360) (lf 23801975441) (lf 23801975441)) (node (lf 8389164252632206) (lf 15348101308424) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12886153764588622) (lf 13487288898568) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 79387) (lf 12529536101416) (lf 8317004481071152) (lf 79387)) (node (lf 10985778093510680) (lf 7048716735240232) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 114393) (lf 28358759444) (lf 114393) (lf 114393)) (node (lf 31773273) (lf 12116652214284) (lf 31773273) (lf 31773273)))) (node (node (node (lf 18094597) (lf 212235) (lf 13488094214158) (lf 18094597)) (node (lf 86569) (lf 28505337940) (lf 86569) (lf 86569)) (node (lf 25954185889) (lf 6768205708162102) (lf 25954185889) (lf 25954185889)) (node (lf 30255981217) (lf 16246162642992) (lf 30255981217) (lf 30255981217))) (node (node (lf 6044260875) (lf 199997) (lf 12254091695140) (lf 6044260875)) (node (lf 8200149541) (lf 14587887921168) (lf 8200149541) (lf 8200149541)) (node (lf 29180138121) (lf 8951424842508352) (lf 29180138121) (lf 29180138121)) (node (lf 60657319) (lf 18264627208) (lf 60657319) (lf 60657319))) (node (node (lf 11415071251) (lf 205173) (lf 14317294477354) (lf 11415071251)) (node (lf 48588453) (lf 6415121812836382) (lf 48588453) (lf 48588453)) (node (lf 25469517) (lf 16795907975176) (lf 25469517) (lf 25469517)) (node (lf 56881) (lf 6908799584595976) (lf 56881) (lf 56881))) (node (node (lf 81439) (lf 13217241782307) (lf 13493731358776) (lf 81439)) (node (lf 8202774059) (lf 7894103744345128) (lf 8202774059) (lf 8202774059)) (node (lf 23374409) (lf 29980442686) (lf 23374409) (lf 23374409)) (node (lf 65918651) (lf 15750156) (lf 65918651) (lf 65918651)))) (node (node (node (lf 37556871) (lf 206101) (lf 7330463907602452) (lf 37556871)) (node (lf 14103628297) (lf 8947295231422480) (lf 14103628297) (lf 14103628297)) (node (lf 13578312261) (lf 14180671331382) (lf 13578312261) (lf 13578312261)) (node (lf 120549) (lf 16797529598002) (lf 120549) (lf 120549))) (node (node (lf 38084235) (lf 214345) (lf 7330603494040612) (lf 38084235)) (node (lf 61954724) (lf 6555858496933912) (lf 61954724) (lf 61954724)) (node (lf 105037) (lf 14595940984908) (lf 105037) (lf 105037)) (node (lf 31332602024) (lf 8172550771186696) (lf 31332602024) (lf 31332602024))) (node (node (lf 109205) (lf 13425300239376) (lf 27938289706) (lf 109205)) (node (lf 8470687283) (lf 8878989950086174) (lf 8470687283) (lf 8470687283)) (node (lf 30253879953) (lf 29978816524) (lf 30253879953) (lf 30253879953)) (node (lf 8813030826419378) (lf 7331836686534664) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 59064991) (lf 14182432414774) (lf 16381571008572) (lf 59064991)) (node (lf 11126791401141292) (lf 14041353328680) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 48733) (lf 16247770109988) (lf 48733) (lf 48733)) (node (lf 130687) (lf 16378886643724) (lf 130687) (lf 130687)))) (node (node (node (lf 9804456457) (lf 204069) (lf 31180509226) (lf 9804456457)) (node (lf 23800924809) (lf 7048713514014736) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 8950049647657018) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 28371355708) (lf 30724709) (lf 30724709))) (node (node (lf 10876100105) (lf 221525) (lf 7331840444631076) (lf 10876100105)) (node (lf 31993711758) (lf 7190139271932952) (lf 31993711758) (lf 31993711758)) (node (lf 8318658068976836) (lf 17345794863188) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34019333837) (lf 6485212726839304) (lf 34019333837) (lf 34019333837))) (node (node (lf 9855475836790792) (lf 15413589083672) (lf 12668021796912) (lf 9855475836790792)) (node (lf 8668024526163094) (lf 7262020650440734) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6128983214411523092) (lf 29972569102) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64342741) (lf 15962004790284) (lf 64342741) (lf 64342741))) (node (node (lf 20003) (lf 13769707917376) (lf 8601230923323460) (lf 20003)) (node (lf 25954186935) (lf 12804939609132) (lf 25954186935) (lf 25954186935)) (node (lf 108187) (lf 16246160021542) (lf 108187) (lf 108187)) (node (lf 65145) (lf 32779565068) (lf 65145) (lf 65145)))))) (node (node (node (node (node (lf 5637) (lf 33342017) (lf 16244131530764) (lf 5637)) (node (lf 91811) (lf 14182435036224) (lf 91811) (lf 91811)) (node (lf 25954184863) (lf 7472304129867820) (lf 25954184863) (lf 25954184863)) (node (lf 25475669) (lf 28366627882) (lf 25475669) (lf 25475669))) (node (node (lf 4758337232222555140) (lf 202023) (lf 16241460828208) (lf 4758337232222555140)) (node (lf 24876765833) (lf 7893825645210640) (lf 24876765833) (lf 24876765833)) (node (lf 60658375) (lf 8951011720338490) (lf 60658375) (lf 60658375)) (node (lf 28625445) (lf 31730751548) (lf 28625445) (lf 28625445))) (node (node (lf 10884489737) (lf 210267) (lf 22295893030) (lf 10884489737)) (node (lf 17064489) (lf 7894101596861464) (lf 17064489) (lf 17064489)) (node (lf 16247379040964) (lf 8954177916565600) (lf 16247379040964) (lf 16247379040964)) (node (lf 31869737645) (lf 6203875186985992) (lf 31869737645) (lf 31869737645))) (node (node (lf 9857679021582344) (lf 11841668929566) (lf 13492657616944) (lf 9857679021582344)) (node (lf 8739122713) (lf 14589766969374) (lf 8739122713) (lf 8739122713)) (node (lf 7755433910044820) (lf 15348102881294) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33353271) (lf 19879962636) (lf 33353271) (lf 33353271)))) (node (node (node (lf 99979) (lf 205711) (lf 12113699427342) (lf 99979)) (node (lf 10351222039006754) (lf 27423207500) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 8740698681) (lf 8951009841290284) (lf 8740698681) (lf 8740698681)) (node (lf 49759) (lf 14523746509872) (lf 49759) (lf 49759))) (node (node (lf 7048439726935172) (lf 197939) (lf 16383194750032) (lf 7048439726935172)) (node (lf 88621) (lf 7895062595801104) (lf 88621) (lf 88621)) (node (lf 5912387943877871624) (lf 7895343916161088) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 16385220598864) (lf 27577895) (lf 27577895))) (node (node (lf 14317315498632) (lf 209257) (lf 15965226039334) (lf 14317315498632)) (node (lf 7933290003) (lf 8880638412233752) (lf 7933290003) (lf 7933290003)) (node (lf 13040393805) (lf 28355622920) (lf 13040393805) (lf 13040393805)) (node (lf 62770895) (lf 12112897269768) (lf 62770895) (lf 62770895))) (node (node (lf 95899) (lf 13770111881256) (lf 6697698987634738) (lf 95899)) (node (lf 25952612009) (lf 6556822717099048) (lf 25952612009) (lf 25952612009)) (node (lf 126675) (lf 29973626916) (lf 126675) (lf 126675)) (node (lf 33355323) (lf 13491046991884) (lf 33355323) (lf 33355323)))) (node (node (node (lf 43324037) (lf 208141) (lf 8387368662370318) (lf 43324037)) (node (lf 7663276583) (lf 33865660536) (lf 7663276583) (lf 7663276583)) (node (lf 25953923232) (lf 8949636793922614) (lf 25953923232) (lf 25953923232)) (node (lf 15491735330976) (lf 16797529073712) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 9432437527680004) (lf 211265) (lf 15964957594660) (lf 9432437527680004)) (node (lf 14642600461) (lf 8952243033784336) (lf 14642600461) (lf 14642600461)) (node (lf 8177095005538440) (lf 17480549986368) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31773225) (lf 13074970449928) (lf 31773225) (lf 31773225))) (node (node (lf 18977855382532) (lf 214393) (lf 12668289180714) (lf 18977855382532)) (node (lf 64317077) (lf 8878027877404702) (lf 64317077) (lf 64317077)) (node (lf 21271057) (lf 28362950668) (lf 21271057) (lf 21271057)) (node (lf 55857) (lf 8597649457442824) (lf 55857) (lf 55857))) (node (node (lf 5155429569463331854) (lf 15416291016748) (lf 7331430812122168) (lf 5155429569463331854)) (node (lf 16524273195) (lf 7472303592996904) (lf 16524273195) (lf 16524273195)) (node (lf 25473561) (lf 31730778220) (lf 25473561) (lf 25473561)) (node (lf 32823869) (lf 31703716876) (lf 32823869) (lf 32823869)))) (node (node (node (lf 43851399) (lf 217369) (lf 15962810120212) (lf 43851399)) (node (lf 5335924437551695880) (lf 6063276210278416) (lf 5335924437551695880) (lf 5335924437551695880)) (node (lf 30789702341) (lf 8952248134058038) (lf 30789702341) (lf 30789702341)) (node (lf 124647) (lf 15350798256184) (lf 124647) (lf 124647))) (node (node (lf 41754251) (lf 216397) (lf 8175440747327524) (lf 41754251)) (node (lf 50160271) (lf 8878027072098328) (lf 50160271) (lf 50160271)) (node (lf 12502469133) (lf 17482160599116) (lf 12502469133) (lf 12502469133)) (node (lf 62773995) (lf 10188751906824) (lf 62773995) (lf 62773995))) (node (node (lf 8138259) (lf 21915299856) (lf 14319173532714) (lf 8138259)) (node (lf 5588619561984085014) (lf 8879264827995166) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15421267873936) (lf 28371355660) (lf 15421267873936) (lf 15421267873936)) (node (lf 16807938645) (lf 8388192490790920) (lf 16807938645) (lf 16807938645))) (node (node (lf 59064985) (lf 13219121627194) (lf 16248963387452) (lf 59064985)) (node (lf 8740697655) (lf 8881877510307880) (lf 8740697655) (lf 8740697655)) (node (lf 114397) (lf 15348109172774) (lf 114397) (lf 114397)) (node (lf 34291441343) (lf 15966836646924) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 9739) (lf 64097) (lf 16248963387404) (lf 9739)) (node (lf 10280714513697314) (lf 15419385626688) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 34276212383) (lf 8950047768608812) (lf 34276212383) (lf 34276212383)) (node (lf 32815693) (lf 58488874) (lf 32815693) (lf 32815693))) (node (node (lf 27015844487) (lf 214313) (lf 16242534570040) (lf 27015844487)) (node (lf 6486041818646664) (lf 7894100523119632) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8106588688450694) (lf 8952248670928954) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62247653) (lf 32804497468) (lf 62247653) (lf 62247653))) (node (node (lf 9575653213214728) (lf 213345) (lf 6486041387098150) (lf 9575653213214728)) (node (lf 46488233) (lf 13214572118040) (lf 46488233) (lf 46488233)) (node (lf 6020685853485732934) (lf 28361953288) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16317982808236) (lf 7329775102217224) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 24870464137) (lf 13770109259806) (lf 16378886649904) (lf 24870464137)) (node (lf 16255315481) (lf 8881876168130590) (lf 16255315481) (lf 16255315481)) (node (lf 45639) (lf 28357195790) (lf 45639) (lf 45639)) (node (lf 66973367) (lf 41964556) (lf 66973367) (lf 66973367)))) (node (node (node (lf 68101) (lf 209815) (lf 12113702576142) (lf 68101)) (node (lf 48059047) (lf 14596229081166) (lf 48059047) (lf 48059047)) (node (lf 17071673) (lf 8951422158153772) (lf 17071673) (lf 17071673)) (node (lf 115423) (lf 28366108720) (lf 115423) (lf 115423))) (node (node (lf 3938827) (lf 207155) (lf 11429455875108) (lf 3938827)) (node (lf 14642600491) (lf 7262018771392528) (lf 14642600491) (lf 14642600491)) (node (lf 31325523593) (lf 7895481355115584) (lf 31325523593) (lf 31325523593)) (node (lf 64869095) (lf 16798746208360) (lf 64869095) (lf 64869095))) (node (node (lf 40708755) (lf 201071) (lf 7331428396203046) (lf 40708755)) (node (lf 10774259678340642) (lf 8951419473799192) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 21274185) (lf 14527762571272) (lf 21274185) (lf 21274185)) (node (lf 56941) (lf 8385993467518984) (lf 56941) (lf 56941))) (node (node (lf 42284693) (lf 22591369256) (lf 14317562918962) (lf 42284693)) (node (lf 48583321) (lf 7893828866436136) (lf 48583321) (lf 48583321)) (node (lf 114327) (lf 58540074) (lf 114327) (lf 114327)) (node (lf 66451187) (lf 16377276024844) (lf 66451187) (lf 66451187)))) (node (node (node (lf 51726981) (lf 215313) (lf 11289874155540) (lf 51726981)) (node (lf 14107824679) (lf 34124394563) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 8879680366084150) (lf 35395) (lf 35395)) (node (lf 51747) (lf 15349991373874) (lf 51747) (lf 51747))) (node (node (lf 9434640309031940) (lf 200005) (lf 12116655366180) (lf 9434640309031940)) (node (lf 14645746189) (lf 5921852599843864) (lf 14645746189) (lf 14645746189)) (node (lf 104011) (lf 7895482428857416) (lf 104011) (lf 104011)) (node (lf 31333388969) (lf 16236078438408) (lf 31333388969) (lf 31333388969))) (node (node (lf 55913107) (lf 201607) (lf 24711819306) (lf 55913107)) (node (lf 64309909) (lf 8878302755313694) (lf 64309909) (lf 64309909)) (node (lf 28105874065) (lf 55333900) (lf 28105874065) (lf 28105874065)) (node (lf 41521) (lf 15961199507464) (lf 41521) (lf 41521))) (node (node (lf 7821947101064334) (lf 23116940844) (lf 13494536666172) (lf 7821947101064334)) (node (lf 33604335258) (lf 8950047231737896) (lf 33604335258) (lf 33604335258)) (node (lf 59093717) (lf 28362953764) (lf 59093717) (lf 59093717)) (node (lf 34021432029) (lf 12668020744204) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 70153) (lf 215327) (lf 22053681188) (lf 70153)) (node (lf 22726658697) (lf 7189176125509648) (lf 22726658697) (lf 22726658697)) (node (lf 28642216581) (lf 7050093540704314) (lf 28642216581) (lf 28642216581)) (node (lf 120515) (lf 16246164740152) (lf 120515) (lf 120515))) (node (node (lf 54345359) (lf 215375) (lf 15964957603876) (lf 54345359)) (node (lf 62750375) (lf 7893139524179992) (lf 62750375) (lf 62750375)) (node (lf 5984586550283113484) (lf 15420843147342) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62772939) (lf 12665894236168) (lf 62772939) (lf 62772939))) (node (node (lf 48049811) (lf 11566789447704) (lf 15969252575274) (lf 48049811)) (node (lf 25684176551) (lf 7472302250819614) (lf 25684176551) (lf 25684176551)) (node (lf 124627) (lf 31193878540) (lf 124627) (lf 124627)) (node (lf 13097123769010260) (lf 8600947992350728) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 25946305169) (lf 14182433463354) (lf 16799258171452) (lf 25946305169)) (node (lf 17062723127) (lf 8954170400372776) (lf 17062723127) (lf 17062723127)) (node (lf 113307) (lf 15349182918694) (lf 113307) (lf 113307)) (node (lf 17557083503806) (lf 16242520911884) (lf 17557083503806) (lf 17557083503806))))) (node (node (node (node (lf 75397) (lf 62017) (lf 12116139991054) (lf 75397)) (node (lf 45437605) (lf 17480559688768) (lf 45437605) (lf 45437605)) (node (lf 66944699) (lf 8950597524426796) (lf 66944699) (lf 66944699)) (node (lf 115421) (lf 28374507562) (lf 115421) (lf 115421))) (node (node (lf 22720877189) (lf 203051) (lf 27959271484) (lf 22720877189)) (node (lf 8175442375036040) (lf 7190825392963600) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 14112034313) (lf 7191381591232576) (lf 14112034313) (lf 14112034313)) (node (lf 64346853) (lf 15972899016766) (lf 64346853) (lf 64346853))) (node (node (lf 23798817423) (lf 221537) (lf 12254362756134) (lf 23798817423)) (node (lf 46486161) (lf 13764327936024) (lf 46486161) (lf 46486161)) (node (lf 32132931215) (lf 28355613704) (lf 32132931215) (lf 32132931215)) (node (lf 122479) (lf 12662652032008) (lf 122479) (lf 122479))) (node (node (lf 7612489329617032) (lf 26213937182) (lf 8316592164207664) (lf 7612489329617032)) (node (lf 16255308313) (lf 8954169058195486) (lf 16255308313) (lf 16255308313)) (node (lf 36375) (lf 16385203297294) (lf 36375) (lf 36375)) (node (lf 31779433) (lf 31180509196) (lf 31779433) (lf 31779433)))) (node (node (node (lf 18092549) (lf 201993) (lf 7330600541250574) (lf 18092549)) (node (lf 60649127) (lf 17345008171086) (lf 60649127) (lf 60649127)) (node (lf 17068593) (lf 17340426154028) (lf 17068593) (lf 17068593)) (node (lf 115297) (lf 15350796159024) (lf 115297) (lf 115297))) (node (node (lf 40705675) (lf 201017) (lf 7329778860313636) (lf 40705675)) (node (lf 8199099917) (lf 8950868644239376) (lf 8199099917) (lf 8199099917)) (node (lf 31329718981) (lf 7895893671979072) (lf 31329718981) (lf 31329718981)) (node (lf 62770887) (lf 9776422983688) (lf 62770887) (lf 62770887))) (node (node (lf 47003283) (lf 218023) (lf 12668020744234) (lf 47003283)) (node (lf 48064147) (lf 17337741799448) (lf 48064147) (lf 48064147)) (node (lf 21274129) (lf 16246152157192) (lf 21274129) (lf 21274129)) (node (lf 29151825) (lf 8175024672367624) (lf 29151825) (lf 29151825))) (node (node (lf 57753754) (lf 12530072972332) (lf 8175854943239218) (lf 57753754)) (node (lf 8471737899) (lf 6768203829113896) (lf 8471737899) (lf 8471737899)) (node (lf 8670640303869078) (lf 29978869816) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975467) (lf 23634924556) (lf 66975467) (lf 66975467)))) (node (node (node (lf 10228231) (lf 199957) (lf 13076581078036) (lf 10228231)) (node (lf 14105727525) (lf 7891764060893200) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 8880230121902134) (lf 100933) (lf 100933)) (node (lf 54851) (lf 16246163167282) (lf 54851) (lf 54851))) (node (node (lf 4165213703) (lf 209221) (lf 8315628480913444) (lf 4165213703)) (node (lf 31721609892) (lf 8877339877325848) (lf 31721609892) (lf 31721609892)) (node (lf 53843595) (lf 17481623728200) (lf 53843595) (lf 53843595)) (node (lf 16042568028328) (lf 9776435043336) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 55915157) (lf 221567) (lf 16379960389674) (lf 55915157)) (node (lf 32795871380) (lf 7260508821941278) (lf 32795871380) (lf 32795871380)) (node (lf 30253882057) (lf 28366627852) (lf 30253882057) (lf 30253882057)) (node (lf 64349875) (lf 6909211901459464) (lf 64349875) (lf 64349875))) (node (node (lf 42286745) (lf 13425310200886) (lf 14319978842172) (lf 42286745)) (node (lf 16793237037) (lf 8950596987555880) (lf 16793237037) (lf 16793237037)) (node (lf 59093657) (lf 29973575716) (lf 59093657) (lf 59093657)) (node (lf 34022742236) (lf 14317294477324) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 9802355205) (lf 198949) (lf 23664287786) (lf 9802355205)) (node (lf 31321313959) (lf 8878025998356496) (lf 31321313959) (lf 31321313959)) (node (lf 8036632260609156) (lf 7894518477127738) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8530729332999330) (lf 16797531170872) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 6581132813) (lf 212309) (lf 7331428127767588) (lf 6581132813)) (node (lf 31993716902) (lf 6556820569615384) (lf 31993716902) (lf 31993716902)) (node (lf 31864494789) (lf 8954175500646478) (lf 31864494789) (lf 31864494789)) (node (lf 32823853) (lf 15964429144072) (lf 32823853) (lf 32823853))) (node (node (lf 6414433838244998) (lf 13216056901656) (lf 12255704933424) (lf 6414433838244998)) (node (lf 6697699689188502) (lf 8950045889560606) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 15725791765) (lf 32002333708) (lf 15725791765) (lf 15725791765)) (node (lf 34021427925) (lf 19074653196) (lf 34021427925) (lf 34021427925))) (node (node (lf 7894515137982608) (lf 26221277242) (lf 8317830993846334) (lf 7894515137982608)) (node (lf 17062196767) (lf 8949360573836332) (lf 17062196767) (lf 17062196767)) (node (lf 114331) (lf 14526159816742) (lf 114331) (lf 114331)) (node (lf 65149) (lf 31165806604) (lf 65149) (lf 65149))))) (node (node (node (node (lf 75399) (lf 199555) (lf 15964430716942) (lf 75399)) (node (lf 60119717) (lf 14595423774792) (lf 60119717) (lf 60119717)) (node (lf 34275683999) (lf 8950872402335788) (lf 34275683999) (lf 34275683999)) (node (lf 66435789) (lf 31730751530) (lf 66435789) (lf 66435789))) (node (node (lf 27022144137) (lf 219437) (lf 15969267273796) (lf 27022144137)) (node (lf 10492234943190562) (lf 8879675265810448) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14114132489) (lf 8880231464079424) (lf 14114132489) (lf 14114132489)) (node (lf 64342693) (lf 15971289976900) (lf 64342693) (lf 64342693))) (node (node (lf 28097979017) (lf 209251) (lf 8175441015762982) (lf 28097979017)) (node (lf 25950509713) (lf 7895338547451928) (lf 25950509713) (lf 25950509713)) (node (lf 8389164252630158) (lf 14523736024072) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288293583) (lf 14311925765128) (lf 34288293583) (lf 34288293583))) (node (node (lf 15482395) (lf 13424769657896) (lf 8177091625394224) (lf 15482395)) (node (lf 10985779033821208) (lf 7893141671663656) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 111303) (lf 15348104454164) (lf 111303) (lf 111303)) (node (lf 31773241) (lf 12254091692044) (lf 31773241) (lf 31773241)))) (node (node (node (lf 9710085) (lf 198925) (lf 14312731080718) (lf 9710085)) (node (lf 6587436581) (lf 30107562080) (lf 6587436581) (lf 6587436581)) (node (lf 25954181793) (lf 7190418176373814) (lf 25954181793) (lf 25954181793)) (node (lf 15491736383696) (lf 16247773255728) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 10339228171) (lf 203069) (lf 12666410128420) (lf 10339228171)) (node (lf 6588484109) (lf 8881049655355408) (lf 6588484109) (lf 6588484109)) (node (lf 31327621769) (lf 15418964099136) (lf 31327621769) (lf 31327621769)) (node (lf 8671741968485542) (lf 12112894105608) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11415071237) (lf 207221) (lf 15966568210474) (lf 11415071237)) (node (lf 48588437) (lf 6555859302240286) (lf 48588437) (lf 48588437)) (node (lf 13040392721) (lf 29967784972) (lf 13040392721) (lf 13040392721)) (node (lf 29139505) (lf 7331012052807688) (lf 29139505) (lf 29139505))) (node (node (lf 10069194215795726) (lf 13217242578988) (lf 14318368225336) (lf 10069194215795726)) (node (lf 16524801587) (lf 12804402738216) (lf 16524801587) (lf 16524801587)) (node (lf 31765077) (lf 28371402820) (lf 31765077) (lf 31765077)) (node (lf 8954181570909370) (lf 25517642764) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 39654023) (lf 208149) (lf 8174888844025876) (lf 39654023)) (node (lf 7663276553) (lf 6766276462525456) (lf 7663276553) (lf 7663276553)) (node (lf 5840188786643076100) (lf 8951011183467574) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124645) (lf 28368205880) (lf 124645) (lf 124645))) (node (node (lf 38084231) (lf 216393) (lf 8175028430464036) (lf 38084231)) (node (lf 31721609892) (lf 6766964731039768) (lf 31721609892) (lf 31721609892)) (node (lf 10354461197) (lf 8881057708419148) (lf 10354461197) (lf 10354461197)) (node (lf 120427) (lf 8383657005292552) (lf 120427) (lf 120427))) (node (node (lf 55913093) (lf 13216054804496) (lf 31165806634) (lf 55913093)) (node (lf 7664854567) (lf 8949358694788126) (lf 7664854567) (lf 7664854567)) (node (lf 15421268400328) (lf 55343116) (lf 15421268400328) (lf 15421268400328)) (node (lf 125557) (lf 8176261622958088) (lf 125557) (lf 125557))) (node (node (lf 30241275545) (lf 15417633194038) (lf 15970863194172) (lf 30241275545)) (node (lf 21732014455354) (lf 8880503120762920) (lf 21732014455354) (lf 21732014455354)) (node (lf 47691) (lf 16797525927972) (lf 47691) (lf 47691)) (node (lf 33355327) (lf 16791205077004) (lf 33355327) (lf 33355327)))) (node (node (node (lf 9808650761) (lf 207141) (lf 31717382186) (lf 9808650761)) (node (lf 31319216805) (lf 11839108831248) (lf 31319216805) (lf 31319216805)) (node (lf 27038279) (lf 13768891338810) (lf 27038279) (lf 27038279)) (node (lf 27576901) (lf 28374507580) (lf 27576901) (lf 27576901))) (node (node (lf 10884489743) (lf 210263) (lf 8176265381054500) (lf 10884489743)) (node (lf 90673) (lf 7893826718952472) (lf 90673) (lf 90673)) (node (lf 15146256012484) (lf 17483234340948) (lf 15146256012484) (lf 15146256012484)) (node (lf 34019333805) (lf 11288263542792) (lf 34019333805) (lf 34019333805))) (node (node (lf 9857674860046344) (lf 21917397016) (lf 6908804953305136) (lf 9857674860046344)) (node (lf 8668436978551958) (lf 14040011151390) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6128982939130169364) (lf 15346760698894) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17350255036628) (lf 16374323223564) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 22051) (lf 13770118172736) (lf 22051) (lf 22051)) (node (lf 50691771) (lf 8949635451745324) (lf 50691771) (lf 50691771)) (node (lf 128715) (lf 16795915839526) (lf 128715) (lf 128715)) (node (lf 33354337) (lf 14319173532684) (lf 33354337) (lf 33354337)))))) (node (node (node (node (node (lf 9733) (lf 64121) (lf 15970863194124) (lf 9733)) (node (lf 84517) (lf 14594341644352) (lf 84517) (lf 84517)) (node (lf 34276212407) (lf 7894516598079532) (lf 34276212407) (lf 34276212407)) (node (lf 25475661) (lf 28368203818) (lf 25475661) (lf 25475661))) (node (node (lf 4758337233296296964) (lf 204071) (lf 24738035768) (lf 4758337233296296964)) (node (lf 31321318057) (lf 12526303603728) (lf 31321318057) (lf 31321318057)) (node (lf 52792967) (lf 8881055292500026) (lf 52792967) (lf 52792967)) (node (lf 30722629) (lf 31733897276) (lf 30722629) (lf 30722629))) (node (node (lf 9575649051678728) (lf 212315) (lf 13078996997158) (lf 9575649051678728)) (node (lf 12866065) (lf 12802255254552) (lf 12866065) (lf 12866065)) (node (lf 106063) (lf 17488603052152) (lf 106063) (lf 106063)) (node (lf 34019318445) (lf 6274243931687944) (lf 34019318445) (lf 34019318445))) (node (node (lf 21649239689) (lf 13425303909406) (lf 14317294483504) (lf 21649239689)) (node (lf 16257413687) (lf 8881051534403614) (lf 16257413687) (lf 16257413687)) (node (lf 8600134121530516) (lf 14523737596942) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973427) (lf 15962810099724) (lf 66973427) (lf 66973427)))) (node (node (node (lf 83603) (lf 206083) (lf 19074667534) (lf 83603)) (node (lf 10351220159693830) (lf 27431596108) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8740698673) (lf 7895890987624492) (lf 8740698673) (lf 8740698673)) (node (lf 48719) (lf 15348380230704) (lf 48719) (lf 48719))) (node (node (lf 7048439728771718) (lf 199987) (lf 16248977021032) (lf 7048439728771718)) (node (lf 6588487205) (lf 13763254194192) (lf 6588487205) (lf 6588487205)) (node (lf 28104298181) (lf 14044574554176) (lf 28104298181) (lf 28104298181)) (node (lf 29150759) (lf 16248990390376) (lf 29150759) (lf 29150759))) (node (node (lf 75283) (lf 199021) (lf 16240104994854) (lf 75283)) (node (lf 15450533427) (lf 7895888303269912) (lf 15450533427) (lf 15450533427)) (node (lf 21274189) (lf 29966235656) (lf 21274189) (lf 21274189)) (node (lf 66969295) (lf 6908249828777992) (lf 66969295) (lf 66969295))) (node (node (lf 49102491) (lf 14182428744744) (lf 8386548860481586) (lf 49102491)) (node (lf 25952611993) (lf 6767928951204904) (lf 25952611993) (lf 25952611993)) (node (lf 108183) (lf 28363538470) (lf 108183) (lf 108183)) (node (lf 32302651) (lf 14315683858444) (lf 32302651) (lf 32302651)))) (node (node (node (lf 51712645) (lf 206095) (lf 8388193296097294) (lf 51712645)) (node (lf 6587436553) (lf 33874049144) (lf 6587436553) (lf 6587436553)) (node (lf 25953919136) (lf 7190830493237302) (lf 25953919136) (lf 25953919136)) (node (lf 52837) (lf 14524552343602) (lf 52837) (lf 52837))) (node (node (lf 9434636550935556) (lf 219457) (lf 16239836550180) (lf 9434636550935556)) (node (lf 8199096845) (lf 17336668057616) (lf 8199096845) (lf 8199096845)) (node (lf 8177644761352328) (lf 8954173621598272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 27562537) (lf 13487288883208) (lf 27562537) (lf 27562537))) (node (node (lf 18977856170500) (lf 215971) (lf 23906509866) (lf 18977856170500)) (node (lf 48581269) (lf 8948396622106654) (lf 48581269) (lf 48581269)) (node (lf 25469457) (lf 29973563404) (lf 25469457) (lf 25469457)) (node (lf 53841) (lf 13074970474504) (lf 53841) (lf 53841))) (node (node (lf 21650814607) (lf 15419380383788) (lf 7331843128985656) (lf 21650814607)) (node (lf 25550480538) (lf 7894516061208616) (lf 25550480538) (lf 25550480538)) (node (lf 31765065) (lf 32002359406) (lf 31765065) (lf 31765065)) (node (lf 16807942717) (lf 31972676620) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 52240007) (lf 220441) (lf 16237689075732) (lf 52240007)) (node (lf 5335924988247820296) (lf 6555857423192080) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 27567426181) (lf 17341768331318) (lf 27567426181) (lf 27567426181)) (node (lf 118467) (lf 14527775154232) (lf 118467) (lf 118467))) (node (node (lf 54337163) (lf 221517) (lf 13078728570916) (lf 54337163)) (node (lf 62750385) (lf 8948395816800280) (lf 62750385) (lf 62750385)) (node (lf 14649952781) (lf 8954175232211020) (lf 14649952781) (lf 14649952781)) (node (lf 65919723) (lf 7328538151626760) (lf 65919723) (lf 65919723))) (node (node (lf 14433815) (lf 26210267152) (lf 15968447265834) (lf 14433815)) (node (lf 24878343847) (lf 8949633572697118) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 29981968396) (lf 43603) (lf 43603)) (node (lf 13097123769017444) (lf 8599298724896776) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 50676369) (lf 13426116558906) (lf 16386402865212) (lf 50676369)) (node (lf 8740697631) (lf 8952246255009832) (lf 8740697631) (lf 8740697631)) (node (lf 113363) (lf 14523743888422) (lf 113363) (lf 113363)) (node (lf 34290392767) (lf 24711819276) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 4650039322884967428) (lf 64065) (lf 16386402865164) (lf 4650039322884967428)) (node (lf 5263725831013024772) (lf 25812594752) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50165431) (lf 7191378906877996) (lf 50165431) (lf 50165431)) (node (lf 59095765) (lf 28369779754) (lf 59095765) (lf 59095765))) (node (node (lf 27017941639) (lf 216361) (lf 16792290388024) (lf 27017941639)) (node (lf 8175442375036068) (lf 12801181512720) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 102985) (lf 17342305202234) (lf 102985) (lf 102985)) (node (lf 64344805) (lf 32807643196) (lf 64344805) (lf 64344805))) (node (node (lf 21647138441) (lf 215393) (lf 12116923801638) (lf 21647138441)) (node (lf 50684589) (lf 8879676339552280) (lf 50684589) (lf 50684589)) (node (lf 6020121941324106766) (lf 15346490689544) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17349179185324) (lf 8174200038640648) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 24872563337) (lf 14182426123294) (lf 16791205083184) (lf 24872563337)) (node (lf 8739115545) (lf 8952244912832542) (lf 8739115545) (lf 8739115545)) (node (lf 45591) (lf 29967808526) (lf 45591) (lf 45591)) (node (lf 64868023) (lf 23664287756) (lf 64868023) (lf 64868023)))) (node (node (node (lf 3412485) (lf 222127) (lf 6908250634084366) (lf 3412485)) (node (lf 44387975) (lf 15420862808142) (lf 44387975) (lf 44387975)) (node (lf 8740172337) (lf 15416279744556) (lf 8740172337) (lf 8740172337)) (node (lf 114383) (lf 29976721456) (lf 114383) (lf 114383))) (node (node (lf 11278859) (lf 213303) (lf 6274247689784356) (lf 11278859)) (node (lf 8199099941) (lf 7895337473710096) (lf 8199099941) (lf 8199099941)) (node (lf 29180138181) (lf 14182013508672) (lf 29180138181) (lf 29180138181)) (node (lf 61198023) (lf 16798749354088) (lf 61198023) (lf 61198023))) (node (node (lf 47000211) (lf 203119) (lf 8176265649489958) (lf 47000211)) (node (lf 10774259140674578) (lf 15413595389976) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 10892382737) (lf 14311929716744) (lf 10892382737) (lf 10892382737)) (node (lf 29153873) (lf 6486174799520776) (lf 29153873) (lf 29153873))) (node (node (lf 42022036) (lf 26216558632) (lf 15966836652082) (lf 42022036)) (node (lf 13219017609368) (lf 12529524829224) (lf 13219017609368) (lf 13219017609368)) (node (lf 126663) (lf 29976772656) (lf 126663) (lf 126663)) (node (lf 66451179) (lf 22295890956) (lf 66451179) (lf 66451179)))) (node (node (node (lf 13491068014725) (lf 216337) (lf 12114504733716) (lf 13491068014725)) (node (lf 14103629321) (lf 34142485624) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 8950049110786102) (lf 101059) (lf 101059)) (node (lf 54887) (lf 14526162962482) (lf 54887) (lf 54887))) (node (node (lf 9434640309819908) (lf 202053) (lf 6697147352768548) (lf 9434640309819908)) (node (lf 5408123594653059084) (lf 6766277536267288) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 20748875) (lf 14183087250504) (lf 20748875) (lf 20748875)) (node (lf 31332864681) (lf 11014210853896) (lf 31332864681) (lf 31332864681))) (node (node (lf 40184453) (lf 212349) (lf 13081412923434) (lf 40184453)) (node (lf 24742807700) (lf 8948671500015646) (lf 24742807700) (lf 24742807700)) (node (lf 30253883081) (lf 58479628) (lf 30253883081) (lf 30253883081)) (node (lf 124531) (lf 16236078462984) (lf 124531) (lf 124531))) (node (node (lf 7824008820896918) (lf 26217607212) (lf 14319173532732) (lf 7824008820896918)) (node (lf 33603544218) (lf 7191378370007080) (lf 33603544218) (lf 33603544218)) (node (lf 56994505) (lf 15348108648484) (lf 56994505) (lf 56994505)) (node (lf 17419646130396) (lf 23638073356) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 3359904263) (lf 217375) (lf 13078754262052) (lf 3359904263)) (node (lf 31317118629) (lf 7259544870211600) (lf 31317118629) (lf 31317118629)) (node (lf 8036632798268098) (lf 7190831030108218) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120483) (lf 16383603694648) (lf 120483) (lf 120483))) (node (node (lf 7258857692533894) (lf 216399) (lf 16239836559396) (lf 7258857692533894)) (node (lf 62738063) (lf 11840182573080) (lf 62738063) (lf 62738063)) (node (lf 5984586550283110412) (lf 8952251355283534) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17211874989770) (lf 21510518792) (lf 17211874989770) (lf 17211874989770))) (node (node (lf 41758343) (lf 11841667356696) (lf 15970863194154) (lf 41758343)) (node (lf 25684176535) (lf 7894514719031326) (lf 25684176535) (lf 25684176535)) (node (lf 108179) (lf 31197024268) (lf 108179) (lf 108179)) (node (lf 34021435093) (lf 21512068108) (lf 34021435093) (lf 34021435093))) (node (node (lf 30241272465) (lf 14594750326842) (lf 7331843934292030) (lf 30241272465)) (node (lf 17062723103) (lf 6767929488075820) (lf 17062723103) (lf 17062723103)) (node (lf 114387) (lf 28363487270) (lf 114387) (lf 114387)) (node (lf 17556546632894) (lf 25517651980) (lf 17556546632894) (lf 17556546632894))))) (node (node (node (node (lf 83589) (lf 31769153) (lf 12665895809038) (lf 83589)) (node (lf 44386949) (lf 17480969944128) (lf 44386949) (lf 44386949)) (node (lf 34275686047) (lf 7473128763594796) (lf 34275686047) (lf 34275686047)) (node (lf 58043085) (lf 29985120298) (lf 58043085) (lf 58043085))) (node (node (lf 27022135941) (lf 204075) (lf 31180509244) (lf 27022135941)) (node (lf 8175442375035016) (lf 7472300371771408) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 14114132549) (lf 7261750335934528) (lf 14114132549) (lf 14114132549)) (node (lf 62245573) (lf 16385215880254) (lf 62245573) (lf 62245573))) (node (node (lf 28097979023) (lf 200035) (lf 7330603762476070) (lf 28097979023)) (node (lf 50684561) (lf 8880226095370264) (lf 50684561) (lf 50684561)) (node (lf 8389164252632262) (lf 29966226440) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29150799) (lf 18269361160) (lf 29150799) (lf 29150799))) (node (node (lf 7612490269928584) (lf 17343522076702) (lf 7331842055243824) (lf 7612490269928584)) (node (lf 10981929802813464) (lf 6556135522326568) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 6165082517612825622) (lf 29972572180) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31779385) (lf 31717382156) (lf 31779385) (lf 31779385)))) (node (node (node (lf 5511685) (lf 206089) (lf 12663458394126) (lf 5511685)) (node (lf 60640903) (lf 17482447125582) (lf 60640903) (lf 60640903)) (node (lf 11263474171670576) (lf 17477865631788) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 12391577405141072) (lf 14317295280176) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 53288587) (lf 205113) (lf 8174203796737060) (lf 53288587)) (node (lf 14645746219) (lf 7895474912664592) (lf 14645746219) (lf 14645746219)) (node (lf 31325522569) (lf 14594330372160) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 10188741416968) (lf 62770855) (lf 62770855))) (node (node (lf 7400970914441363) (lf 199029) (lf 23638073386) (lf 7400970914441363)) (node (lf 63794867) (lf 17475181277208) (lf 63794867) (lf 63794867)) (node (lf 21273161) (lf 16247762769928) (lf 21273161) (lf 21273161)) (node (lf 29151793) (lf 12662653087752) (lf 29151793) (lf 29151793))) (node (node (lf 57750676) (lf 12804950881324) (lf 8316592432643122) (lf 57750676)) (node (lf 8471737883) (lf 7260785042027560) (lf 8471737883) (lf 8471737883)) (node (lf 111193) (lf 55394364) (lf 111193) (lf 111193)) (node (lf 66975419) (lf 23903884300) (lf 66975419) (lf 66975419)))) (node (node (node (lf 10231303) (lf 202005) (lf 12114507882516) (lf 10231303)) (node (lf 7661177353) (lf 10464719286288) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 8880504999811126) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 16383602121778) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10611335695) (lf 211273) (lf 12254094320676) (lf 10611335695)) (node (lf 31721609892) (lf 6063277284020248) (lf 31721609892) (lf 31721609892)) (node (lf 61710027) (lf 8954174695340104) (lf 61710027) (lf 61710027)) (node (lf 16042568028328) (lf 6694807132445704) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 76421) (lf 51179555) (lf 25517652010) (lf 76421)) (node (lf 32797444244) (lf 7893827524258846) (lf 32797444244) (lf 32797444244)) (node (lf 28105347729) (lf 29977240588) (lf 28105347729) (lf 28105347729)) (node (lf 65924851) (lf 7331424369671176) (lf 65924851) (lf 65924851))) (node (node (lf 42286737) (lf 13218609922102) (lf 15969252575292) (lf 42286737)) (node (lf 16794286637) (lf 7262021992618024) (lf 16794286637) (lf 16794286637)) (node (lf 56988313) (lf 15349987703844) (lf 56988313) (lf 56988313)) (node (lf 17419646130396) (lf 15966568210444) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 9804452357) (lf 199973) (lf 41973802) (lf 9804452357)) (node (lf 31317118601) (lf 8948394743058448) (lf 31317118601) (lf 31317118601)) (node (lf 8036632797480068) (lf 13219135520826) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 28369779772) (lf 117349) (lf 117349))) (node (node (lf 10876100109) (lf 217429) (lf 8175853064191012) (lf 10876100109)) (node (lf 31990041742) (lf 6767926803721240) (lf 31990041742) (lf 31990041742)) (node (lf 31867642573) (lf 15421648453716) (lf 31867642573) (lf 31867642573)) (node (lf 28613165) (lf 16376746007560) (lf 28613165) (lf 28613165))) (node (node (lf 78361) (lf 13426107645976) (lf 6697286402335792) (lf 78361)) (node (lf 8668436978558118) (lf 13765133242398) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128983214411523140) (lf 32804497420) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66448101) (lf 13075775757324) (lf 66448101) (lf 66448101))) (node (node (lf 83491) (lf 17343529416762) (lf 8177094309748804) (lf 83491)) (node (lf 17062194719) (lf 6768204365984812) (lf 17062194719) (lf 17062194719)) (node (lf 108235) (lf 15350793537574) (lf 108235) (lf 108235)) (node (lf 33356385) (lf 31703726092) (lf 33356385) (lf 33356385))))) (node (node (node (node (lf 83591) (lf 199939) (lf 11289068849166) (lf 83591)) (node (lf 8033879178167428) (lf 26886336584) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66944671) (lf 7895478670761004) (lf 66944671) (lf 66944671)) (node (lf 113357) (lf 31999188010) (lf 113357) (lf 113357))) (node (node (lf 5921439234722948) (lf 198961) (lf 16244145182788) (lf 5921439234722948)) (node (lf 10492233063875594) (lf 8950044010512400) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5912387943877872708) (lf 8950600208781376) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60132005) (lf 16246167885892) (lf 60132005) (lf 60132005))) (node (node (lf 28097987217) (lf 199017) (lf 13078997006374) (lf 28097987217)) (node (lf 25950507665) (lf 8880500973279256) (lf 25950507665) (lf 25950507665)) (node (lf 8389164117101710) (lf 15348369744904) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66969323) (lf 15961199498248) (lf 66969323) (lf 66969323))) (node (node (lf 81563) (lf 12804414010408) (lf 8317829114798128) (lf 81563)) (node (lf 50688695) (lf 11842330056744) (lf 50688695) (lf 50688695)) (node (lf 126681) (lf 15349178200084) (lf 126681) (lf 126681)) (node (lf 6777679273082794040) (lf 12666410125324) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 18098693) (lf 203021) (lf 15962004813838) (lf 18098693)) (node (lf 7661178405) (lf 30115950688) (lf 7661178405) (lf 7661178405)) (node (lf 25952608929) (lf 7894105623393334) (lf 25952608929) (lf 25952608929)) (node (lf 7931769028452512) (lf 16383601597488) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 6044260869) (lf 205117) (lf 22027457572) (lf 6044260869)) (node (lf 14642600485) (lf 8951418400057360) (lf 14642600485) (lf 14642600485)) (node (lf 31329718921) (lf 8881880731533376) (lf 31329718921) (lf 31329718921)) (node (lf 119401) (lf 12250333583368) (lf 119401) (lf 119401))) (node (node (lf 18969802318852) (lf 203659) (lf 16241447165994) (lf 18969802318852)) (node (lf 64320179) (lf 6766965536346142) (lf 64320179) (lf 64320179)) (node (lf 21273105) (lf 29969360908) (lf 21273105) (lf 21273105)) (node (lf 55913) (lf 8175436989231112) (lf 55913) (lf 55913))) (node (node (lf 10069198377858070) (lf 13767023562796) (lf 15967641958456) (lf 10069198377858070)) (node (lf 8202769947) (lf 8879266170172456) (lf 8202769947) (lf 8202769947)) (node (lf 23374361) (lf 28374548560) (lf 23374361) (lf 23374361)) (node (lf 129661) (lf 26324521996) (lf 129661) (lf 129661)))) (node (node (node (lf 43848327) (lf 211225) (lf 8315626333429780) (lf 43848327)) (node (lf 14107828777) (lf 10877036149776) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 14592988194870) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117443) (lf 29978818616) (lf 117443) (lf 117443))) (node (node (lf 41755279) (lf 221513) (lf 12666411184164) (lf 41755279)) (node (lf 50160295) (lf 7470652178059288) (lf 50160295) (lf 50160295)) (node (lf 14651005509) (lf 8951426453121100) (lf 14651005509) (lf 14651005509)) (node (lf 28628523) (lf 10188747188232) (lf 28628523) (lf 28628523))) (node (node (lf 77335) (lf 13426105548816) (lf 31703726122) (lf 77335)) (node (lf 8470687271) (lf 6768202486936606) (lf 8470687271) (lf 8470687271)) (node (lf 14390073069712) (lf 58488844) (lf 14390073069712) (lf 14390073069712)) (node (lf 16271074901) (lf 8316999112361992) (lf 16271074901) (lf 16271074901))) (node (node (lf 30249665183) (lf 24470417462) (lf 16245742149692) (lf 30249665183)) (node (lf 21732013667372) (lf 14178792283176) (lf 21732013667372) (lf 21732013667372)) (node (lf 47643) (lf 28363478054) (lf 47643) (lf 47643)) (node (lf 33349183) (lf 23906509836) (lf 33349183) (lf 33349183)))) (node (node (node (lf 9808654857) (lf 208165) (lf 12668048011312) (lf 9808654857)) (node (lf 24874666633) (lf 8878300876265488) (lf 24874666633) (lf 24874666633)) (node (lf 27041351) (lf 8880230658773050) (lf 27041351) (lf 27041351)) (node (lf 27576869) (lf 29985120316) (lf 27576869) (lf 27576869))) (node (node (lf 6581131785) (lf 214359) (lf 8177090014781476) (lf 6581131785)) (node (lf 6588486161) (lf 12527377345560) (lf 6588486161) (lf 6588486161)) (node (lf 16245767640260) (lf 8954176305952852) (lf 16245767640260) (lf 16245767640260)) (node (lf 31871310509) (lf 6907425195051016) (lf 31871310509) (lf 31871310509))) (node (node (lf 9857679021583380) (lf 26212364312) (lf 7331017421516848) (lf 9857679021583380)) (node (lf 8668436843023510) (lf 8950870523287582) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 29181184661) (lf 28357186574) (lf 29181184661) (lf 29181184661)) (node (lf 126583) (lf 19875244044) (lf 126583) (lf 126583))) (node (node (lf 26147) (lf 14044585826368) (lf 26147) (lf 26147)) (node (lf 25954186911) (lf 7050091661656108) (lf 25954186911) (lf 25954186911)) (node (lf 104091) (lf 16797526452262) (lf 104091) (lf 104091)) (node (lf 33354305) (lf 15968447265804) (lf 33354305) (lf 33354305)))))) (node (node (node (node (node (lf 5639) (lf 32830049) (lf 16245742149644) (lf 5639)) (node (lf 13566757381) (lf 14594751899712) (lf 13566757381) (lf 13566757381)) (node (lf 50691743) (lf 13217256472620) (lf 50691743) (lf 50691743)) (node (lf 32817757) (lf 29978816554) (lf 32817757) (lf 32817757))) (node (node (lf 20573393543) (lf 207143) (lf 13493755480120) (lf 20573393543)) (node (lf 31319216777) (lf 8949356815739920) (lf 31319216777) (lf 31319216777)) (node (lf 60661447) (lf 15418158792762) (lf 60661447) (lf 60661447)) (node (lf 30722597) (lf 31999188028) (lf 30722597) (lf 30722597))) (node (node (lf 9575653213215756) (lf 207763) (lf 13491315430438) (lf 9575653213215756)) (node (lf 17064465) (lf 7050088977301528) (lf 17064465) (lf 17064465)) (node (lf 14919441935) (lf 58500650) (lf 14919441935) (lf 14919441935)) (node (lf 17349179197644) (lf 6485350165793800) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 24870465161) (lf 13216058474526) (lf 15966568216624) (lf 24870465161)) (node (lf 7664849433) (lf 8951420279105566) (lf 7664849433) (lf 7664849433)) (node (lf 8600133718083732) (lf 14524542906382) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64874167) (lf 16237689055244) (lf 64874167) (lf 64874167)))) (node (node (node (lf 99987) (lf 207763) (lf 14312731071502) (lf 99987)) (node (lf 5299825683971458054) (lf 17344739735628) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071677) (lf 14591646017580) (lf 17071677) (lf 17071677)) (node (lf 65119) (lf 14524551819312) (lf 65119) (lf 65119))) (node (node (lf 7048439728771716) (lf 202035) (lf 16386415975528) (lf 7048439728771716)) (node (lf 8200149547) (lf 8880225021628432) (lf 8200149547) (lf 8200149547)) (node (lf 31325523653) (lf 8880506341988416) (lf 31325523653) (lf 31325523653)) (node (lf 27037223) (lf 16248993536104) (lf 27037223) (lf 27037223))) (node (node (lf 13380115) (lf 207213) (lf 16377544472614) (lf 13380115)) (node (lf 15450531347) (lf 14588961663000) (lf 15450531347) (lf 15450531347)) (node (lf 10892384785) (lf 15349980363784) (lf 10892384785) (lf 10892384785)) (node (lf 17486886587598) (lf 7330462296989704) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 49100435) (lf 15415754145832) (lf 13080607619122) (lf 49100435)) (node (lf 50688681) (lf 7190141419416616) (lf 50688681) (lf 50688681)) (node (lf 114375) (lf 29974151206) (lf 114375) (lf 114375)) (node (lf 32298555) (lf 15964957591564) (lf 32298555) (lf 32298555)))) (node (node (node (lf 43330181) (lf 211217) (lf 8389842563551246) (lf 43330181)) (node (lf 14105727527) (lf 34124394531) (lf 14105727527) (lf 14105727527)) (node (lf 25952346272) (lf 7894517940256822) (lf 25952346272) (lf 25952346272)) (node (lf 54885) (lf 15349186064434) (lf 54885) (lf 54885))) (node (node (lf 4830535838627795972) (lf 222127) (lf 16377276027940) (lf 4830535838627795972)) (node (lf 14645746213) (lf 17474107535376) (lf 14645746213) (lf 14645746213)) (node (lf 8177645701663880) (lf 7262026287585352) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16267907625) (lf 14311925749768) (lf 16267907625) (lf 16267907625))) (node (node (lf 40184467) (lf 221561) (lf 15966836646954) (lf 40184467)) (node (lf 64320165) (lf 6767240414255134) (lf 64320165) (lf 64320165)) (node (lf 28105874121) (lf 28363475980) (lf 28105874121) (lf 28105874121)) (node (lf 53809) (lf 13487288907784) (lf 53809) (lf 53809))) (node (node (lf 25677872791) (lf 23116929059) (lf 8176268065409080) (lf 25677872791)) (node (lf 33604335282) (lf 13216719601704) (lf 33604335282) (lf 33604335282)) (node (lf 23368217) (lf 32807665780) (lf 23368217) (lf 23368217)) (node (lf 6849877879488034876) (lf 32779555852) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 43855495) (lf 210207) (lf 22053671972) (lf 43855495)) (node (lf 23800925861) (lf 6766963657297936) (lf 23800925861) (lf 23800925861)) (node (lf 28641168005) (lf 17479207809078) (lf 28641168005) (lf 28641168005)) (node (lf 118435) (lf 15971286831160) (lf 118435) (lf 118435))) (node (node (lf 41754247) (lf 210255) (lf 13491047004196) (lf 41754247)) (node (lf 62743183) (lf 6767239608948760) (lf 62743183) (lf 62743183)) (node (lf 5984586550283113540) (lf 14596209420366) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248651) (lf 8172963088050184) (lf 62248651) (lf 62248651))) (node (node (lf 41759383) (lf 17343518406672) (lf 16243326221354) (lf 41759383)) (node (lf 24878343831) (lf 7050089782607902) (lf 24878343831) (lf 24878343831)) (node (lf 109267) (lf 28374507532) (lf 109267) (lf 109267)) (node (lf 13096848487663700) (lf 8319473013542920) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 59064977) (lf 13770116599866) (lf 16798721298492) (lf 59064977)) (node (lf 17062723131) (lf 17339889283112) (lf 17062723131) (lf 17062723131)) (node (lf 113355) (lf 15348377609254) (lf 113355) (lf 113355)) (node (lf 17557085609182) (lf 13081412923404) (lf 17557085609182) (lf 17557085609182))))) (node (node (node (node (lf 69253) (lf 32817729) (lf 16798721298444) (lf 69253)) (node (lf 10280713976038404) (lf 26222850112) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 34275686071) (lf 13767012290604) (lf 34275686071) (lf 34275686071)) (node (lf 59095757) (lf 29980392490) (lf 59095757) (lf 59095757))) (node (node (lf 27022135943) (lf 197931) (lf 25543343164) (lf 27022135943)) (node (lf 8174891678910600) (lf 8949631693648912) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14112034373) (lf 17479744679994) (lf 14112034373) (lf 14112034373)) (node (lf 61196997) (lf 15350799829054) (lf 61196997) (lf 61196997))) (node (node (lf 23794622089) (lf 217441) (lf 8174891259944998) (lf 23794622089)) (node (lf 46488209) (lf 8950045084254232) (lf 46488209) (lf 46488209)) (node (lf 6020685853485732878) (lf 14522125405192) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8882779749193900) (lf 12112894120968) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 29173822089) (lf 15419376713758) (lf 6909217270168624) (lf 29173822089)) (node (lf 16257413673) (lf 17338547105822) (lf 16257413673) (lf 16257413673)) (node (lf 42567) (lf 15349981936654) (lf 42567) (lf 42567)) (node (lf 17487962426550) (lf 24738033676) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 5509637) (lf 198921) (lf 7330463102296078) (lf 5509637)) (node (lf 60641959) (lf 27691642958) (lf 60641959) (lf 60641959)) (node (lf 17070649) (lf 8881878047178796) (lf 17070649) (lf 17070649)) (node (lf 130783) (lf 15349990849584) (lf 130783) (lf 130783))) (node (node (lf 11279883) (lf 214327) (lf 6485353923890212) (lf 11279883)) (node (lf 6051088909) (lf 14038132103184) (lf 6051088909) (lf 6051088909)) (node (lf 31327621829) (lf 8880643780942912) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 16799283079276) (lf 61197991) (lf 61197991))) (node (node (lf 40709779) (lf 205711) (lf 8177090283216934) (lf 40709779)) (node (lf 10774259677545490) (lf 8881875362824216) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 25469519) (lf 15352396292104) (lf 25469519) (lf 25469519)) (node (lf 29153841) (lf 12250336224264) (lf 29153841) (lf 29153841))) (node (node (lf 29569922196) (lf 17343524698152) (lf 16241715607602) (lf 29569922196)) (node (lf 95803) (lf 8878991292263464) (lf 95803) (lf 95803)) (node (lf 102039) (lf 29977296946) (lf 102039) (lf 102039)) (node (lf 66451131) (lf 14315952294924) (lf 66451131) (lf 66451131)))) (node (node (node (lf 69127) (lf 220433) (lf 12251944211476) (lf 69127)) (node (lf 7663276581) (lf 17488621141116) (lf 7663276581) (lf 7663276581)) (node (lf 102083) (lf 7191380249055286) (lf 102083) (lf 102083)) (node (lf 58983) (lf 15971285258290) (lf 58983) (lf 58983))) (node (node (lf 73231) (lf 204101) (lf 7330466055086116) (lf 73231)) (node (lf 31856089765) (lf 7047752515075096) (lf 31856089765) (lf 31856089765)) (node (lf 54368971) (lf 15420037840968) (lf 54368971) (lf 54368971)) (node (lf 31333140680) (lf 6202225919532040) (lf 31333140680) (lf 31333140680))) (node (node (lf 78485) (lf 213919) (lf 15967641956394) (lf 78485)) (node (lf 32797451428) (lf 6556821374921758) (lf 32797451428) (lf 32797451428)) (node (lf 28105872017) (lf 28366102540) (lf 28105872017) (lf 28105872017)) (node (lf 30729779) (lf 16373517940744) (lf 30729779) (lf 30729779))) (node (node (lf 7824008820896910) (lf 17343525746732) (lf 15968447265852) (lf 7824008820896910)) (node (lf 8740173357) (lf 13766475419688) (lf 8740173357) (lf 8740173357)) (node (lf 56994457) (lf 15349182394404) (lf 56994457) (lf 56994457)) (node (lf 34022746348) (lf 13080339177484) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 5507387911) (lf 218399) (lf 16239850215460) (lf 5507387911)) (node (lf 24876765863) (lf 7892863572529168) (lf 24876765863) (lf 24876765863)) (node (lf 7473132551373956) (lf 7261199774810170) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124611) (lf 16385214307384) (lf 124611) (lf 124611))) (node (node (lf 74257) (lf 221519) (lf 16377276037156) (lf 74257)) (node (lf 62750351) (lf 8878301950007320) (lf 62750351) (lf 62750351)) (node (lf 31864494795) (lf 17344989556814) (lf 31864494795) (lf 31864494795)) (node (lf 121453) (lf 13490527963144) (lf 121453) (lf 121453))) (node (node (lf 48053911) (lf 13423423281176) (lf 16245742149674) (lf 48053911)) (node (lf 33201943223) (lf 13215377424414) (lf 33201943223) (lf 33201943223)) (node (lf 109141) (lf 31730751500) (lf 109141) (lf 109141)) (node (lf 66448115) (lf 19069934604) (lf 66448115) (lf 66448115))) (node (node (lf 30249665177) (lf 15419384053818) (lf 8176268870715454) (lf 30249665177)) (node (lf 8471211551) (lf 12530061700140) (lf 8471211551) (lf 8471211551)) (node (lf 114379) (lf 29974100006) (lf 114379) (lf 114379)) (node (lf 8989227831901374) (lf 26324531212) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 99973) (lf 49729) (lf 21512091662) (lf 99973)) (node (lf 60117669) (lf 14045659568200) (lf 60117669) (lf 60117669)) (node (lf 50163359) (lf 14041890199596) (lf 50163359) (lf 50163359)) (node (lf 66435797) (lf 31193878570) (lf 66435797) (lf 66435797))) (node (node (lf 22722978441) (lf 207147) (lf 31717382204) (lf 22722978441)) (node (lf 14376786475) (lf 7894512839983120) (lf 14376786475) (lf 14376786475)) (node (lf 10890807817) (lf 7895069038252096) (lf 10890807817) (lf 10890807817)) (node (lf 62245541) (lf 16797532743742) (lf 62245541) (lf 62245541))) (node (node (lf 23798817417) (lf 202083) (lf 8175028698899494) (lf 23798817417)) (node (lf 25950509737) (lf 8950594840072216) (lf 25950509737) (lf 25950509737)) (node (lf 7825252091006094) (lf 14523467587592) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33349199) (lf 13074970465288) (lf 33349199) (lf 33349199))) (node (node (lf 7612490269927560) (lf 17480961031198) (lf 8176266991667248) (lf 7612490269927560)) (node (lf 10985779033828392) (lf 6767241756432424) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 111315) (lf 15346762271764) (lf 111315) (lf 111315)) (node (lf 16271069753) (lf 22022735884) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9705989) (lf 208137) (lf 13075775780878) (lf 9705989)) (node (lf 8104935117636742) (lf 28496949332) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25954185905) (lf 8954170937243692) (lf 25954185905) (lf 25954185905)) (node (lf 30257029793) (lf 15972895346736) (lf 30257029793) (lf 30257029793))) (node (node (lf 27152424075) (lf 198973) (lf 12116652217380) (lf 27152424075)) (node (lf 14641550861) (lf 14175571057680) (lf 14641550861) (lf 14641550861)) (node (lf 31329723081) (lf 8881056097806400) (lf 31329723081) (lf 31329723081)) (node (lf 64868007) (lf 21510494216) (lf 64868007) (lf 64868007))) (node (node (lf 76309) (lf 202101) (lf 13492657610794) (lf 76309)) (node (lf 8527424342803602) (lf 8954168252889112) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 10891858449) (lf 16383591111688) (lf 10891858449) (lf 10891858449)) (node (lf 56913) (lf 6697693350490120) (lf 56913) (lf 56913))) (node (node (lf 57753748) (lf 13425307579436) (lf 8177091893829682) (lf 57753748)) (node (lf 16525326907) (lf 7471891276133416) (lf 16525326907) (lf 16525326907)) (node (lf 25473621) (lf 58540092) (lf 25473621) (lf 25473621)) (node (lf 65922747) (lf 24710763532) (lf 65922747) (lf 65922747)))) (node (node (node (lf 10235399) (lf 205077) (lf 6908251439390740) (lf 10235399)) (node (lf 14107824677) (lf 8876926486720528) (lf 14107824677) (lf 14107824677)) (node (lf 11427678725) (lf 7895480012938294) (lf 11427678725) (lf 11427678725)) (node (lf 118501) (lf 16795918985266) (lf 118501) (lf 118501))) (node (node (lf 9505142734590982) (lf 213321) (lf 6697284791723044) (lf 9505142734590982)) (node (lf 61956269) (lf 6415121007530008) (lf 61956269) (lf 61956269)) (node (lf 54367883) (lf 7895482965728332) (lf 54367883) (lf 54367883)) (node (lf 31333126312) (lf 7328125834763272) (lf 31333126312) (lf 31333126312))) (node (node (lf 55913093) (lf 13420736819216) (lf 26324531242) (lf 55913093)) (node (lf 93751) (lf 12528182651934) (lf 93751) (lf 93751)) (node (lf 30253882001) (lf 28368203788) (lf 30253882001) (lf 30253882001)) (node (lf 64874163) (lf 8175849306094600) (lf 64874163) (lf 64874163))) (node (node (lf 50676383) (lf 13426115510326) (lf 16244131530812) (lf 50676383)) (node (lf 21723960603692) (lf 7895340694935592) (lf 21723960603692) (lf 21723960603692)) (node (lf 15422343712920) (lf 15972892200996) (lf 15422343712920) (lf 15422343712920)) (node (lf 34021169372) (lf 16241447165964) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 5509489161) (lf 202021) (lf 25543343146) (lf 5509489161)) (node (lf 24876765861) (lf 6767238535206928) (lf 24876765861) (lf 24876765861)) (node (lf 101959) (lf 8879680902955066) (lf 101959) (lf 101959)) (node (lf 28627557) (lf 29980392508) (lf 28627557) (lf 28627557))) (node (node (lf 6581132809) (lf 218453) (lf 8316590553594916) (lf 6581132809)) (node (lf 31993716878) (lf 7049401782529048) (lf 31993716878) (lf 31993716878)) (node (lf 31867640517) (lf 8881883415887956) (lf 31867640517) (lf 31867640517)) (node (lf 6561611424266754092) (lf 5851894024521736) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 7656974857) (lf 14182424550424) (lf 8175030041076784) (lf 7656974857)) (node (lf 8668436978558102) (lf 8950595645378590) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128138514200037396) (lf 32807643148) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66448085) (lf 14312731057164) (lf 66448085) (lf 66448085))) (node (node (lf 18979) (lf 17480968371258) (lf 8319481066606660) (lf 18979)) (node (lf 11197297584796726) (lf 7894104281216044) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 128723) (lf 15972892725286) (lf 128723) (lf 128723)) (node (lf 33356353) (lf 31972685836) (lf 33356353) (lf 33356353))))) (node (node (node (node (lf 99975) (lf 201607) (lf 11426507803662) (lf 99975)) (node (lf 85543) (lf 26894725192) (lf 85543) (lf 85543)) (node (lf 8950050334534814) (lf 14179329154092) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 129757) (lf 32002333738) (lf 129757) (lf 129757))) (node (node (lf 7047339141565572) (lf 201009) (lf 16381584137284) (lf 7047339141565572)) (node (lf 5372024290913567754) (lf 7191375148781584) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5911824443228325896) (lf 7262025213843520) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 118375) (lf 16795923703876) (lf 118375) (lf 118375))) (node (node (lf 12116140825736) (lf 201065) (lf 13491315439654) (lf 12116140825736)) (node (lf 13217941246096) (lf 8950869717981208) (lf 13217941246096) (lf 13217941246096)) (node (lf 107089) (lf 14524541333512) (lf 107089) (lf 107089)) (node (lf 34288291535) (lf 6274931126460424) (lf 34288291535) (lf 34288291535))) (node (node (lf 79507) (lf 13425306530856) (lf 8600953361059888) (lf 79507)) (node (lf 48590505) (lf 8878304097490984) (lf 48590505) (lf 48590505)) (node (lf 111255) (lf 15349983509524) (lf 111255) (lf 111255)) (node (lf 128635) (lf 22027454476) (lf 128635) (lf 128635)))) (node (node (node (lf 18106885) (lf 204045) (lf 16236883769358) (lf 18106885)) (node (lf 5513169417) (lf 17347424090208) (lf 5513169417) (lf 5513169417)) (node (lf 13288408703136) (lf 12806281786422) (lf 13288408703136) (lf 13288408703136)) (node (lf 15491736383648) (lf 16385212210224) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 10339228165) (lf 197951) (lf 13078728561700) (lf 10339228165)) (node (lf 8200149517) (lf 15412521648144) (lf 8200149517) (lf 8200149517)) (node (lf 8177645701663940) (lf 8952249476235328) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 27576905) (lf 12662652016648) (lf 27576905) (lf 27576905))) (node (node (lf 9716662359303172) (lf 211321) (lf 16378886643754) (lf 9716662359303172)) (node (lf 47008405) (lf 7048440515153950) (lf 47008405) (lf 47008405)) (node (lf 25469513) (lf 55394316) (lf 25469513) (lf 25469513)) (node (lf 28627505) (lf 8316174478635016) (lf 28627505) (lf 28627505))) (node (node (lf 10069198377858062) (lf 14041901471788) (lf 16242520913976) (lf 10069198377858062)) (node (lf 16524801579) (lf 8949634914874408) (lf 16524801579) (lf 16524801579)) (node (lf 25473609) (lf 31193907304) (lf 25473609) (lf 25473609)) (node (lf 32828013) (lf 27938280460) (lf 32828013) (lf 32828013)))) (node (node (node (lf 52236935) (lf 213273) (lf 13488899520532) (lf 52236935)) (node (lf 14105727497) (lf 8877338803584016) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 15417621921846) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117411) (lf 15349992946744) (lf 117411) (lf 117411))) (node (node (lf 27824824975) (lf 211277) (lf 6697697108586532) (lf 27824824975)) (node (lf 46485135) (lf 7892864646271000) (lf 46485135) (lf 46485135)) (node (lf 10891856397) (lf 15420574711884) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 6202638236395528) (lf 29152811) (lf 29152811))) (node (node (lf 8139287) (lf 13770105589776) (lf 31972685866) (lf 8139287)) (node (lf 8470160935) (lf 7894102402167838) (lf 8470160935) (lf 8470160935)) (node (lf 15421268400272) (lf 28369779724) (lf 15421268400272) (lf 15421268400272)) (node (lf 16807945813) (lf 8177086256685064) (lf 16807945813) (lf 16807945813))) (node (node (lf 42283665) (lf 26220228662) (lf 16383181627452) (lf 42283665)) (node (lf 21732014455340) (lf 8880640559717416) (lf 21732014455340) (lf 21732014455340)) (node (lf 38427) (lf 29974090790) (lf 38427) (lf 38427)) (node (lf 6885977045520137278) (lf 13080607613964) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 4757210232804084740) (lf 197927) (lf 23664293936) (lf 4757210232804084740)) (node (lf 31321313957) (lf 8948669620967440) (lf 31321313957) (lf 31321313957)) (node (lf 20745735) (lf 8880505536682042) (lf 20745735) (lf 20745735)) (node (lf 30726757) (lf 31193878588) (lf 30726757) (lf 30726757))) (node (node (lf 10876099081) (lf 217431) (lf 8317827504185380) (lf 10876099081)) (node (lf 17064493) (lf 8878989144779800) (lf 17064493) (lf 17064493)) (node (lf 16247379040970) (lf 17347405475936) (lf 16247379040970) (lf 16247379040970)) (node (lf 34019330765) (lf 7329637663262728) (lf 34019330765) (lf 34019330765))) (node (node (lf 5047131659050690568) (lf 17343520503832) (lf 8175442357940272) (lf 5047131659050690568)) (node (lf 94777) (lf 7895476791712798) (lf 94777) (lf 94777)) (node (lf 32939281045) (lf 29967799310) (lf 32939281045) (lf 32939281045)) (node (lf 33354359) (lf 12114504722444) (lf 33354359) (lf 33354359))) (node (node (lf 84643) (lf 14044996081728) (lf 84643) (lf 84643)) (node (lf 34276212411) (lf 7190829151060012) (lf 34276212411) (lf 34276212411)) (node (lf 128667) (lf 28366102570) (lf 128667) (lf 128667)) (node (lf 65121) (lf 14319978842124) (lf 65121) (lf 65121)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b9e4d91dc8963428ae622f582b2e68b0949dc9ee2788c01325c9927938c9649bdd8e15f9e91416d292451504f41690c93e7d04e49d4c973e79dca3259e767a4a4767b2867278d9e620fd87723a7824e197a4d641fd14e49e91253ebe4f64514f9f325868a79d4e7f3e78bd23eb4c977a4a4762649e4e2169d8e39f8c8e3259e36056853a447903645b9e927b290473e087bd39fde9291d9eca3e08e7d3b5c0ca2d94e7f39f8d2e76389927939e92216a4767b2982a3b5867e78d9dca0fd815a01a87be45b917645e90364109046447926e41f853a0658ca226c8ed22b78ae67aca4fb22688e93b5c9927939e92216a4767b280960239eb27728ae61ef9176410926e3ca8ed560ade620fe89927939e92216a4fa78d4e7f60a843639f63fb3548da539fdec22649e4e39fa3fa7afa4ff3548da193ac89622f8ed2467925e49c582b7a4a4767b2a47e93a9eb20239dca2b9982993ec772935a4b21ec64f74a4916d93cc5d67aa64ef41091761ef64eb2649e4e0ff843a3488d2e7af8e7e7b064772649e4e78d83f61a3868279d9e627a49d8e216877292f525391d8539415d05649464e74a490fd441d042441523732a905648d64e336e8535937cdca936cdce30064d72649e4e763a4d3056855214c648f44091734a59121264d17226485ba7aa4993923a482264648f0fd9e35920de36281c7667a449932649dca9239172133a47e7ac8a067b28ae6342a48279d9e92211982a34b8f821ed9176410926e3b58f2e7afa4cf3578da1281c992772a48e9209e761a09d8e7989e9209387621ac8846194914640d916e28187ad45cd1727a464cb093865145cd17278d51534119151931c3461e45173923a48279d91727aa884678583f21d99d8e92fc15a15987ae14ca4b392d916d45cde9245ca46778d85667635de31719dad45ce48e920a46678d9de245c9eca785a48e9209e761a09e621ad87725f6881a5fa51737858992772a48e92091727af84f691f9eb22b9a4b192be4b641d51737a48f82923a48279d8f2e33c899277284963519172364891a92f8ed649b904245da4ad930c89a0258d3a23864af923a48292b64bf2b78ae67aca4bb226809634e88e545ce48e920923e40f917292bde92763a46692b50b30fc8445413d04e42c64b392c9d8d60add8e7ac9a567b089fa272859660a8c322c364b74a4911d92cde923429e769198f823ca8ed649b904245da4af1ef8a071599e35264e48e0ff808e2819ec234b843a13d867e1a59ebe7a49e627b28cf23e0899192ad102929d29645249933a783fa923a4822649e75281dd8e2819e35264c47213384f67859ebe1ad8f2e3b2926a40d90fe4518992924c0121964a07056856e9249e9127eca062f389f9928e4360da648f9239eb234e859e7b09e927639e3610c815a36e85469249dca9259e621a09eca33f9eca3e29dca01a815a36e8546695a4a2493cdee065924e420d20e42064a322689b223888ea927cb9a926cc322c2649701a889a05683f61dc824e14f911e40d907642881960a189b22b788e9924cdba0fd868a19f869679d9e627b2877233f8f8a3a7853e447912640d904245b926a45387b23b2870a195648f7639e36056859e7b08dba0fd9e921518d0227280729239e621dc853e91de476447648f01c889619f86827729eca2b9819622fa48741e919b49e919991dd03691d648313ba47e7aca486015808e77286721a39e627b29e920fe824e3a78ae60a1a482428648b056856e065648713ba47e7ac83fe10e868a19c868e33a8d2e7729e627b29e927b0824e2b983fa3a78f8a3b4926a920d036451865e1dc9e3591fc3fe0258d3a10e5de321d9de191ed27a43b647741d819548bd04248b8ca9388cc1a2e58c79386ce1a32c8e2191cc3f602a844991bd08e91ad2a243364634029935550d5422a18a6a918554391aa462292954191aca7a299998d56bc71e1c2872256b55eb1c4872657a638791aa386213a37591ac856217a399919de922179e75918d556295953d917c0a63518449916d73a362981d915c5261458d2236764533158c723f38bf628a4db336c967e36196e946dd26646d644f3158ba22ac8c7936ccd8a360968136bcdb232b8dad912cc562a4899e28b43970ce8395909cc5a9096447259894e2d95abf6af9ac22d964433748e4d3aacb663008eaa3398f663c7643f1e68f6f3dc8f6e3394993351844d261c9922cd898590ec89a2bf8d3223a4dd733c8f263644dd33758dd230064370cf834201464334a791e590bcc5a240899e2a38a2d90acf5e1e564272408a35908cf6a3f5641f3158aa63078c75781de067908496794641b30f836d1e3c3020cbd0ce4a890b90c8c32e2cf83211e2c78e2ff8789905cd1a367641337ca40f37f8ce5902cdf63808ce5901c34a0e664032d68b3a04d89892eccb622ce81360a787560c94b132b28b122ec8af18ffc33a0e663fb7b19ec23979e4d8fdc3f61d985357d1c3ee1065d8b7d1806e0189d897d1df460169df9) (ReplayFast.packedGroup 6 0x7b19dae40dcdbe93c44df1379e1616f9dae78d815e1379e167a485ba40d650b2649dfe0fba50940dc5462649dfe0fb9eaa1d98532447929240d9d8d137de3615180ae79d899277f847a13785c676ba51702a83ee945844a3228c9a1058eca93c65170fb90fe44092924a590e64488416323a4f1137c99277f847a15183ee7aa86ba7a484de4a490e6942cdc210464ef93b90ed940c0c22d964532cd8b3a914517b497917993cc15e14e64ab352a539911cc3e3e863f730b8fa1137d0fe44784dd694c99277f855a0fb9a5214c9ec605785ce76b5de33568981697c58e7a44ecb92d90e502bc0ae1d7899277f83ee7a49e3619d867a1569dca7b28076343842243992924479d8e3b28531468d20e4685a5793990e549cc3ee108523f43b927a45d87b923ac906263477b1209e151b4c55e76340af2649dfe7a480ae1b3c58a76344df1d9853614c8c9a0038451098cdba37b40af1de899277f83ee19e9eca3438676772807610890f648391a243c925e42b90ee49e907a43992924479e921019a566979d8e13780ae78592721209ebe1b3866e009804e09282620a18ade2b99eb21b48d1e239a4463558ce51b4ccb248f89b223a46cf2649dfe19e9eca343867677280766959a5e1b386d236b891a911a3f502bc0ae17085ba7b19eaa6949e3549cc676772899277f83ee19e9eca343807610890e64a480ae763911e43f9e922649dfe0fb9e36056853a92f8c9a1d9a4727789ea948fc1963b2c15a78d44df19d9dca1de899277f83ee19e9eca343807610890f249790ae02b840611c850a137873e7af9e1619b8026013824a0a18ae67ac8ade351899277f83ee343807610890ee49e907a43a929648f90e64a490fe92a819626c88de2468dd51dec67a7b286767729e9202b877a3b2850a49c64ab2649dfe0fba4a93b2c6767729e9219e9eca1de8eca49ccf267af4e9b24280511dece9a2649dfe0fb8d0e01d842243c925e49c877949bc15a0654ecb3318eaf32d8da11decf823b240af101899277f83ee6959a5e79380ae11c84761299e167af86ca357846e00d80ce1de866e19d867a32d8eae7729eca49b8076343842243d8daa483891a91191a28fddeb22258ae622e477b793899277f80ae11d9e1611c86ca10184a67af8d5e11b80c676b875e19d867a7729eca01d8d0e78d83ee152815e14c912649e90ee10840af793877a02b5a5b39c9ec5456cdbe14d912649e90ee105477b78d9e922649dfe152877a4399292447915a0579dae17685d27b19eaa694cdbe8fd515b2649dfe15c83ee14e904236f876693c9ec502bde4e02b92924399e921dec99277f85721de867a7b24dc32649dfe2b8c06e763477b0fb8d0e10540af7859e4e1bf86422649dfe0fb90fe447867619e9dca7a49eca15c9e3692f877e1d9877a3e0899277f83ee01d841243c925e49c8d0e6969a52940853a3268ca237084461128eca3b480ae3c08ae21b08bc2456929e48265030569d8d93dc156079818592fd11e43f853614c8c9a92ac00e112514b1529e35411d0ee49e91761eb50430fb854a14c5037056899277f806e0fb90e640d853a323842140dd0e62649dfe01b9eaa0fb9126410914e40d9e1610884123248d0e11e9eca79d9e921d9867a79886be195503740d9ebe35790e62649dfe01b83ee108841233a84723685037439899277f806e325c3ee33e8421281c09290e49932818c961369ebe2648e8e79343533718e110d3c3520d38051281ca0619c903540fc3f61d9884a92f50377989e16325847278d83f62648a0613f9ebe3519036448903e44084461af9eaa91c9dae79385de94050377858c9628184fe7af8d4678da4f611ca52a0fd853614c8ca20038016112a4aa1974a077859e360fda4f6325847279d90462819e621ad8446440903e448914a7a487729418ca214d4a07325847278d83f678589924119e769429eaa1ae844643f903645b9e4e214a4f61a08a06945650b2649e76793a51a4119e1678da4f632584727a486827b2a50a7b08dba3e2a53a40d916e1ef650b69783fe32589921498d2294f8d52371a50a384a54294d8e15950cbf63d58fc63398e4e22785de28b653f7b1899239c9e4d94ec3f643f911e112a52f0038539411de927858d4a7b18c9a78d83f693d904614d853a281815e94b9ea9924cff21cb50472649e4e79d885a4118c967859e360fd8472447912240d903e45891021cb8442003a49279886823ca9ec9411de763269e163529ec61ae9eaa78d83f693d904640d911e14e815e94b653730d8fa1411de7678586b67989e921a09eca45b8992793885a93d904594cdec694bc5de76b652b1dc9e91924de1678d83f693d8c9611c8c9a3278d4614e9ebe448912613f903e4109e76440914e1ada4921106527449910691c652336f9ec5947d16e1eb503340c8019946c85a7a465177a49eca944cf821ec650f1d787ae7a4650b1098c95941c3f21ad865544ed0fe4a4913a184650339a9ec540ed03a00664f7264a4d7)) (q (ReplayFast.packedGroup 6 0x30b82a5781e21e1309e05951cc363e942970ad8295927cb5e2d686ed1bac99e30046e71b98b621ba57433c59733317a5552c2ceee2c241233159731043c12204380515cfcc5e3d48f162028fd15cecace92757372b288aa2ba57332e98c7d5cbce3a95b55ab1a48361531d73a531900a5cf54c75cb973a30fa5725cd8c560f48c8235c8b3a2e88ba65cc95aa95197423d48fa23e98fce3498dc636b8e163608aae531814a95dc0f277951f74a891f62ca6573408973995bcf0a3c48ce590ec3ae90e656b3e8a5673e98dc63498e1590ecc5e90e88162d88fd1958c6421b0649b2b3a499957c29e956cc3e0d851db49991d95cbd73a409972d955cf523f4655303c83018fdceee8fd654f1d48321952c75222365473fc9739946c8163188f6a9468fd10a9c2a62c248070ce880594fcad630065333578da594bcf563e8652b03c82f5943cc6294365232df8a8231a651b2d48b62943c7fa90150e346390e1942cbfe3e864d71b0915f4a2915d92fd21a430d28a43042970a5805192acc3e9206493308a4833d78fa1919cc5e205839a2ff8fd17b2c2c21f79ec990ecc5e205a3fd459d1664335ecb2e18c460cd9a5a0de5ec73d98f623395ec33458da57accace30a8b092c0cace2c248c32308b01798cc3a2a5899e27d5e173458e11772cace2c05daf0f38c7d697cdc61b35a5b0cb82f9694c2be447414f2428b65052c14a007814d5cacf524a6cc223e8525317086f5479ce3a3908ce546bc6621e2518b30f8fa545fc6621e451674a89211201cc6220182de0e650472de8aca411515b4889189452c13a262440f207840d43fcc5643f5147240898d448d29e4a6511f31487ca0cd837943fcc2631f50ef25190bf479905f4a791ad411caf20be9043479929e42f4e233548fcd370c1aa0844d733088c7d35bc0d60844d0743392a24614ceb3158e211fbcb8631a441b01f8419137cc2a2308b05111c10643f9292417442335c8d6e2d9440f3da80af3c58fd1004c99277f84de793914a1b484de79380ae798899277f83ee0049ebe129a50a43992924479146103865e005904278d440f1379e4e2649dfe0049ebe129a50a439929244786d20fb8ca211140132649dfe0fb840e0048cea347842201f9eb1004c01278587ee79d84e6933440f1039eaa1379e4e7a4884a1b490451fbc40e7aa84de7939e9221286d202b9e622649dfe1ac849e94290e643a92924a5917e459a4921fb40131379e4e2649dfe11d80ae798840e7aa86be1b483ee94290e64a490fe451844200486512b8d05a43948533458da11b4c40e9209ea91b3cd1638544df21484de1039eaa02b9e622649dfe78d87822b89dae16f9e161b486be449927a1b346d31039eaa02b9e621e0899277f88520fb86d214d46cf32483ee1b34ae31038ae22649dfe21484de33e9ebe3419ec2067a54217c4ae321484de322840e7aa80ae798899277f83ee17085ce78d9e1676b87821af80aa05784529238541214c40e7aa80ae798899277f83ee326885278586be2b89ec61739e3676b878202a845244092964489a527a44ae336f9e35214c5c29489e351b3d14e19544df370899277f9e921b380ae798899277f840e7aa87620fb84224399292447844714d9e35103c99277f9e361b484462649dfe0fb840e49e91264569e4e11d9e1617585d2946440f10390ee2649dfe0fb8ae1103d14e02b9e622649dfe0fb8c921039dca093a52a197440f2649dfe3439eca3449eb2111840e32383ee024a43a26c9d8e0569251111c99277f83ee1119e1616e85d61749e4e78d9ec676b854a40d912649e90ee94244479529e362649dfe942a5164399dae4a485de92a9ec502bde361119eaa2149e16696972a439929202b9e762649dfe1379e4e127a4aa945a531111c8527859a5a5ca90e64a4911e43f80ae79d899277f84de793849e0fb86ba111844278d8c9a94b48532149eaa696972a4399292447899277f83ee17585d29469e35696c4de935485378d80ae79d84de79388522649dfe127854a5ca90ea4a5913e1849a5a1769dae0799d8d696da5a793572b02b9e762649dfe1379e4e127a509137de929199e36697a50a439929244784de456c5ca948899277f83ee171a53d137e54a13788425ca875e4569e92411a509456c75e78da54e447929245b884294344df1379eaa456a4be951654f02b9e762649dfe0fb847a78585be76b815e14c654702b9e767a488465f6972e1c4980d92fc6625ca515b5ca875e2649dfe0fb847278d915a785a54692f515b11c9e365ca875e2649dfe0fb84e27af8cfa170915a7b1572b7aa84de02b9e765ca9e92211a46618897ea1d99e355cad72a697c0ae79d899277f847a78584ae7af9a5e9509ec15cadeaa1379e367a4a4661d99729952e4667a465474a490e694265433458d5e1388da1697c99277f8d0602b9e760fb847a78585be76b9a5e78d8dba057853a449927a43b8ae32b88421697c9926979dfd94fe4f276b653b215872992acdbe92a651b) (ReplayFast.packedGroup 6 0x5a3666302c813d997c2be996c1aa49e66573da8fd1994cfd23f387c23898382287a64f47690d9053c0c205366473e98fa23008d263738e15410cd7a2624eb341082f119acf0e19a8eb1975d5ce96f9812308980e2e482b653ba6465ff8a7a93a8c766018ba230497fa03c8d8222aa60a2518f2a97591b9991d5ce96f83b25a382be6048c226038b920ad94ee3fca41e31d98165fe8b3a3d4a64603c8fd21f0838243590c298d88325f64b2b2ca91b625065d7413a5d5991c19e991664b020813d991c1aa600899e3928a31982c94642fd0be2ba42d70b5a609990d0d6475927998fcb2624f663b2e68b0998dc2c21c5830198cc08a23765ff3498e110adc2b628fa5fd4a4c2e24a4662f0cca62b09b8369989d21291a8375986c8aa2bb89ce917d1c647a42b797fa5be2ac97fa6038d822a8980223c95ce2e38aae5ffa45e9869812308a5aa6018b963bb8d720ad9dca6058cae32c8d1e38b8e4e85365ab30488aa96a8aed988cff2605661b6048c22986661f2e5914d986c26e0db5813604980d417c93a41789cd497cc2649766171b983790b4c2d2014661322aa139983d7fa2e88c85982c66609a66072678a29980cc2232065ff917a5be97ecc2632065f72ef8a1997cccfa7d165ef3d48fd5604d00a6044cab4128ca91b9c7c21b9974260565eb308a5e72e88c751b9c7c21f986e65fa65e334788e1948d0420bd64f311586f593acc1a2e58c75938cc32934c2b23bba50a0da50a340c90a1932cf523f364bf2668a15917d80e0f3902260246e711586621b942b77728b020ad88e176bc9de30055eb3078c754a8ce2e285529f3068c7d4a5c0be2d952930b580514a2ca4a37892872738a1695c91bd49ecc4a92f52673718e15498cd0a93a4c47311a521106cd12106525f3159dad491c3f293c471f1c795e948cc3fa932522b126a45d483c3f6934520b0fda4e10dfcc520df44430fc8441196c3fa19646570fe8655197c3fa19746530fe8651112c3f211244530fc845114ec3f614e45330fd853114fc3f614f45370fd8535150c3f615048b722588b522ec89622e48bf22588bd2bdcaca2bd44170fb8415286cc4a2864af32b28af12bacaca2ba438731483850ddcc520dd438331483813efcc4e3ef4a233128a21285cc4a2854a1f3128a1d107c3ee10744130fb841142ad27a42a506749e906547fd29647f503b4a59039465d29646550a74a590a543ad29643a51c749991c5426d266426511b4999119414d28a41451174a29115481d28a4a151fb4a791f9058d29e05851c34a791c12f0d2a22f051834609261480d18249151a746091a5422d20e422506b483906945ad25e45a50af49790ad40cd29240c4cab48c8ca947fd22a32a4bc34818bc147ed20a2f04b2b47f8b2941cd2022ca505347e8b29058d072058401b4148019977cd46113c3f211365db0b2837b314837931acb8630acc4631a48c32e68c2a2304e233178e2135ccc5e35c647701ea47540dc3f640d43973188395908cc5e90848db22688d9239c89a2394eb32b58eb109acada09a443b0ff843911bc40211b4c833158c8131fcc5631f4c7b3158c7931dcc5631d4b0f2b38b0d2c1cace2c148df22688dd238c89a2384a2f3168a2d321cc563214917227891528ccc5a28c4a2b3168a2928dcc5a28d4a3b3168a393f7cc5e3f74fcf3178fcd3f5cc5e3f55dff2649dfd19bc40619b63ff318a3fd901cc62901439b31883990e7cc620e74fd33178fd13f6cc5e3f665b32e8a5b1201c3ae201641f2e8a41d473c8ca27d50cf96f95ce6038b92531900a3618ff260498163d491ce53b863e03b860a9768c263158ba231f8c760ec968e0af90cd473cc2631583ce9139dae32097fa2ce8b9628f8aa22ab80fa3f3980660097fe38988aa31288f22668a169658945433cc5228f8c569078a9a5ff980226681aa084908e4a890ce47383760e08a1e0cd87c23898fba5faa42260565db0528dae79465d70eca5d60c043a331883a1975c2be5a365d3378a115973cbd22ff836992fc3762ef8a191fbcb86311830292f87ed972c99e27f65c708c814996fe5be6024e233c48e21970cf5202b4b0b30c8ace0ac8b0996fd02260365bb31689022d965b77609f5a1269fe596ccc563078aa631e505f41791c196bcd2236965ab42f893927ccc1e2a489f1969cc520af8379968d0c20c0659f400902661a659b3d68f5633965572ff8fa946cd28a46c515b2e38301437d0de456886953cc0fa53c621f955a21e616655740aa555453cc5635c483749e914d0a9cb9e0a940af318883602b659795c91a92bbcaca2bb6593371a56d963c8f2250658b0ff869d95fc69e95f86a1412c01a48390490a9ceee0a965870af82f9960c0ee0c0440f317840d95fc08e10e522346d90c547bd22247b518f085909f463909d95ed0c242565734a891cd0c1cffa53f42f30c18b1a0bc50cb4328c4a287918e47748c32b388c1137cace13765573fe9861887d00661a582b2b38c2e3bb98290a9cace))) (q (q (ReplayFast.packedGroup 6 0x67e66e72fd8fd50b6c2c29b942d30b682d14a8ca6a26688f24a8670f307a70d588cb762e29621919c39a31f8b3a2cfa4659c6cff29c7439b2f58bd2205839a9c6671f40295919c6c8163f4671746c8f2624e67132e88ab23214b2b31288f22ca670f2ab8c819c2ccd238566ff1e3968d986e6c20e1645f30488aa91765d723ca5d596ae5aa6488ff664465ab3f8900e645616f1f887ea5b04b832e09915152e16e152a5aa89a858a7d9454b152857615c9f7196ac55a1579f9985be5aa8659f32159a16d96ae5aa7cb857e85e65ab154854e7cf425309482e58a0e31a7ed85668a052833fc99152e0c7de5c649272e0a6fd247caca24791e247ca43247d904e4a082fe2498f39696d87a3fd98854a3c2be696a5a52c4c09293e4af703c87ed248cc12266a5aa39ea619247caca2c48af624882fe42e904e47d928e2474923248893247da70749f8f39975c0f297567030b282c256866ff2dd8b92592495325b89522d966fb3568d562d966f39bc8a2d9bdd64e2e199e99bcc5de28a66ef3fc98c5036cd1a03664ef93b84159bac2c20be4aef22a8aed3bfcefe3c098c59b9c2be5ab66e305785319b7c7f61e5602718b85b544fd17244f5edb7b69d9a07ea0259b6cfe257666d7459a68153cc0ee53c66d30cb968d9b3c02204f66cb2dca619036cd1639f401b48d80da00666c72898ac19b0e64e28866bf5788ff657665831c9a5819aecf520d1a6b71ff87959aac8a230058639aa98619accd363bd586361798623f898599aae6aa61b8ff661966af1d385259aad00e3fa9869247c91e3ce66a71f088819a8c0f6084669b20088819a0cc0630a52db05883d24b6667f3d4887295a8fd599dc6220526673170888196fc8123928fd9601dec63f357f71f78336484a46a97655d33fc98614b7d02296f52db058a66e4b692de6188ff261652df4e1938a5fd52db4088ffe4b6973e61a52db57492da4b795e25fdc8129a555d3574a6a2601985699da67e5f997f63018a8a0cd87de30a91669695807574a672613a6822a28c06601a6999a8d86a1ff939a4e4a6959a7c456146517f0d18f5e45f4d9b3658d9a339669b5cf939a4e497de9a587c21ffa5da0cd97f19a5e6963d48c3e3e98d265cca5923f566973d4a4459a4cdc6339668f18888819a2c02230ea4a1573c1aa5738a1d9a1c3760cc83699a0c3ae5a4667f0eb969999ec1aa0dd66230cda62199dc3ca53f66730f294f5612c01e11b55d399c95d22e1984999ccb7a2db95d599be66e408900a617666f616a5bf405986543ed1a643e416396f81622e990fe05883c696f666b38f8e3633966673f38fd238987c29998a21917caea91789d9999d1de438837d5fed7fa0dd665f34c88d9996c9a6280661f3da8fdd985cb5a26365972408a29955c1aa0df64bf23ca4bd605cc3a798899e604c8e634a89fd073c3a2071c1c60738051603cc3e955a559602c8f299658074598c290cac12e0ca580334ea4f9487d1da48757ff2bca4324858c295fecb26286568f1f7833697655cf2ef837553bc9022af529f2e5929d432cf5e3e942b72d68a39058c1625738b92603416396f82b6058a61e6044a170af81aa43282f90add806604a5be603a65e5fe8d8257382b653b80f26028c3e2858bfe5a397fe22a8c129828eb63e8568f5738a160ce968e0af8bfe0cc8162604a5be603a65e5fe8d820ad94ee03c980a30fa6662ce8ff232098162a48fd260087c223c837a25091b64364a17058981296f980e99797fa36095ce0ad94ee03c8c566028c3e98590ee5ffa6662cb8b3a3fc8c826058a923d48fce6008c0238988f226589429658a1543bc8aa30490ee2bb6667058914e604665f0589812990cc3e4dc66231f9a5a5985d812058826e956660f30f8365602ca3e05882b653b8a8a2a1a60e60265d70af81aa0bda523430a6415facc260d9439b2d883994ddc8f206a937699057db9488af14ddd1b225053732e88c7d46ec0920d751ab0ac8369433cb260c047872fd8a011b9c08a04f41630589806604a5d696f8c722c2416396f83b29858b4699797fe573980e2e49812975a5be31b8c5628f82b653b90ce5a382be99197ea0cd81626008a9a5fe80f222a8d8225191aa46ea46a413837a0c0a6361bf86e65f641635a3a5be315a5d631b9812997a6162d182b699197ea0cd95ce0af8c523be97fe3048aca6038b9228f94ee43384724dd937226681aa0dd90d243590da47e90c245790524768f3e3d188fa23f8a1e6058e263c58fd65f687c21c5a6361b186c20be80e2112824e1e1910240e8176058661796f83b299797fe30495ce6038b92604a5d696f8a3e0ad94ee433968e0afa6226008a9a5fe80f222a8d82251a60a46a91ba3ada46a413a4aa0c0a6365fa86fe5f6833698566235ff8c122b2899a06aa6665fa8f5e994a621999cc520cd837643491fa3cf8f469949815991c3463d7a645997e5d696f8a3e0ad94ee5738aa62a497fa60080f22e388f26038d8225091aa91aa57299783b2) (ReplayFast.packedGroup 6 0x5d584b21209e095d5e22e11f9e654eed3ba5d5a28a1629f695d5c55a1579fb94eee17286a85667cd53a74e9a1d21579fe14e9c5661569f494e8e2b27df858a860536f1aa825a19b533f4cf936e7dc85627cf536f15ba7894cfdfea876855e8ae53374cd8566162a1894cddf861569f514cce1ae1d9a1714b5c4821054f978da87668a4464315ba3b9002d7323c4973e49d800a100846e00fa695002cf523f597323c4a11e49d88520028dc685592d64cc8f961908f0a2d68b3a1e28e4a4cd933e36193e24f9a56e9038d8a3ba8d2a4db98f54cfd2764b5933e4cea6954dbcfa225f8c222af862a1525337891a16a156a2114b5cf523f5a11e3718f965cc8f125cf933686692d611b874e99c533732e8cbe9a553333d48fd63e5a3f60029f9e4cc85c24b553331908f523f5800a8478dc61e297323c48f0a4db97f23858eea3e88c2283652d781ba20a1d8a20538ecf1211b8e3a8664f973d4918a5cc8f123e5885249dc74e9a34f973d48fd637192761af800a19097323c48f0a5cf8f961d392d6385878a4cd87821d8a7a68a58f364ee93be9034f973d48fd637192761af800a19097323c48f0a5cfa1564cc8886220869e3ba878a38593361e087629e9a17a18a8f954cdd3a24e9a40d4ccd7320028f523f58dc685592761af86422ce973e4cc887a1e2914e4cda7a68b253371af93361e0876285e84825d597594ccd2761af973e868a6ba4cc93374cd97454ccd7323d48fd60029276371a1561d8933286fc482123a1954cdcd8661f533322292761af800a5cc8f123c28f523f5973e4cc93365d6a40e99f8c225d5d0225d561a30028f528fd9f9e5cc8fd6371a15686fa1a28c3858a7ea61bf0028f528fd9f9e5cc8fd6371a15686fa1d615f9f4d86fc57215d9fe549dc00a5cc8f123d48fd649da11e371a25a86f88821d3a156214a39e8c8857287a61bf49da11e8968f523f58dc600297323c4a1be9df86228c062cb9e1987d86fc0da34ba1bd896cf528fd800a3de88427e7a3260368d2e34aa25a8b263275cc8f523f58dc6190878a0028f123c28e164dba7a618888514dbd36a4dba40d8c0e79610ea1bf8b2a1ea156a39d847cf5246260db40897ed7e7c84222288821d492d949dcf5246292763d48fd60029f9e3719732188a1565318496120a1be21ea0d949dcf523f5800a7e78dc65cc9276188a156872a17e1599f4183bc3d245352d710b8eea1a752777e786421e2862218a8f9683b855a8474f97120840a3d48fd6371800a19097323c48f0a2d68b462ce887a1a6869e3ba8f96385a77e866a20e0f0826e35e8f525cf8c5e90e83560f48c0249d88a2262a40e36c92d64cc93564d3933a1c59ec9883c31204e619b00e803e95b5f9f5cc800a220874e2108f5222287528838fd63719f9e855cd2e9df84397e7e1565318e8e866a3021629f9d883cfa639f8c2e1a392da883a32687b8582872632715c857a8e8620f866a326163a301855c482123a199452c03e4d68d820f2914a4d1400b5cf97323c28f123d48c3e3e9a7b69f088523e8a7aa3808e0a3bb8fd6371a77e93e85463de8842002a4ee884a20a881a1569eca20d93bc6421e28fa61518f7a945a7ae85fa2aa33e848293b67af1afa7c61d8a17a12093324cda409945c6421e2a2ca9e9a7c9002d73e5cc8f0a3c48f5230f8fa69ed88523e8a7aa3808e0a3bb8fd6371a77e93e8842002625b945a1e981bc7721e0a239002c6421e2a7c21518f7a9eba06e9e9a7c694586be896800a89165178e7a3de002cd12002606f33e800a9ef90e692d905a9ee878288e8482945a06e1738e8e8c067bb14d8ca29ee67bf33e9272105807e120a23d002c7721ec800a45d916e91ea4b649c800614f67af9f085463dea7ce1dc87b29efa7ad9f3e1ca85887829f2c6be9f1d3a24e9a4099f0c40211b803e90267bf32887721ec917645b883692da7bb197801614c400b3288c8e1dc87b245da47a20d9272002865d9edc74e18b88819ecc7621ec8cfa01f917691e92719ebd16e92d85359eac59e1a388815ffcb6e5ff67a79e987821d8a2b59e9e39e1dca2c99b5cb6e9b553b74ed93b99e8c6369cc679f2a48c759e6c3de45367970368da19e4df161569f119e3dfe215da3099e2c59285e53b740893b59e1d02261e67834e190224e4677f00a802e95b677b3558f1d9ddc3ae9d56773287a76f2ed8c299dac3ae2225ec73f58fda3c49ec5488c3460da49472e48d8203c830248889459d9ce4a90867630d183659d7e40a3e9675b2f48bd61e549af26b8051137cb9a137436f3308d9d0abcc320ab836d9d5c33a0d9675395b8fd99d3c1b206d8051049c3420cf812604480510d6c35a2f5836d9d2caaa09167477b1972f3f4972e3f54af72a08af50e7c34a0e767432cf8b5e2625f4733e9f469cfda56112673b18ea73143ed0fa22d47fb1fe839d9cdc33a0d867330f288899cbd9da06a9585903cdc6903672b30da7273828fa59c8c99a28756633fc96619c7cff256159fb67b8ff6)) (q (ReplayFast.packedGroup 6 0x3fa87b1903cc5e31597c65f58ff65f358b72f98bc646a56732f18b3219f86822c054cb3178c621ce94ca62d96721f997618dbda566bb636718585a18d8c6760da5d4738b8a5e6e2823a751634f3ff90226616347318a3465a7c7da1f587ce5a763473178c628d198861f296b58d1cc5e31887c61f496c94d4e2ea8bb861e4d485a18c9d08293d62ef2f98bc68bb83698c8d16e3e087b98c0c85e2189c518bbcc56318829e0f962eb2f18be60d962cb1a283694d4d3522f98be21e6a28b19f9ae14d4c4264d48c565e28c5e86dd7963fd978d4d4c42610c935286d625b72e8866716410f086816e04353530ff8be62f78b523178c562d58bc60da82921a2867e1bb86f288b846205b80524d890064d461b786d84265a28be63178c622f1883e73b836a19f9c961dc9c1d86dc4263178c565dc90065df568b3178c6286d8c5e318968a59e87e65e5568b3178c621f287ce5a2622f2d48c5e2d58c6220f85d21bc622b1fa87e25ae6223029a169884c7de63c620b20f85ba1bc61eb1ae90b186cc15e14e619b029844d836cc5e3158ffa105d02a4049a05082c41617d820a1685a1336f8539105e19a6a89a128368416439a4b693985466a68dbe40d853a003a16a6c7db1e17185ba6bd5b1f6c785be6f85aef02aa1696b2c0ba0145a132f98be21f087966845a7b1d3851962dcc5e31887e21f787c65a2874e5b956a73168c5e31898b65c087e25a958b73168c5e1f987de62d56771f99671532cc5e3189676532977d684e1ea6a844170fb85461068412105806201d8cfa3439ada6b29a1269ea1b26bb61eb3178c62185861a6a69aba1d9a1b75d996761f6977d86ccafe4d961af02a8449866c20a6a261933548c5a317a18b3718e4d85acd4a112615b0a783c283b5ab337e8ce56aac73e9a7576b1ce86f556cc6960da54cb1fa9745082da821098be62f88c5e3189a9a6ac80d66ae9ae209b867e0c4879a6aaa1921dc96765df95b20af8b860bd90c6426820a53290060f29765082cc5a5daa15a29882096b8cbe62f183696acdae26a684262f98be23179aba16ba16a862a19a6ac867e1e69aaa8648772868d77e3fd97756acdab285a9a122f88b562f18b3269e83260bb8fa2571619b6bb9aba6a6842610d84322f98be22f18b3219c868a1e69aaa69e8b021dc976e5de8ae6382a4fa6b2618b85a9aee3e09ab985adaba6849a9a2f98be22d58b321a386821a583266ac879a6aa9a7a0bb877256c5ae36a684262f98be2317859e6aea19a6b8879a6aa877285a977d6b8daba6b89a122f88b562f18b3219f868219c9a7a3ea9aee0c9a18a6ac619b6ae9ae22f88c562f1a1921a08faa6bb8f8a5f161936ae9a9a2f98be2315879a6aa87725dc618b3e282ee57161732dba68185ae16a3fa977985acbe22f18fa5856cc5a318967606a976983bcbe62f18361836cb4e2d48b562cc9aa26b985ca6af606f057913f44f86117efc29e0d65fbb01b8411663d98e7349c521299b9d663d98e71b84ae6e6598f12784ba6eb57579218189469c962930513f44f853941bd1a641b538b0f083594e1cb623f385d63f4537b29c93794dfca4a29599914deca5e29f998d4dacdc6383536725a8d1e02288e54d5cb7291742570958166014533330e8369462df9a86585928c4514b3a7a505002cf524628c3e00283c21d488853e5c2a22c1400b4cc8f523e88f969a59732013800a3c48f0a2d68b3a5cfa6ba19ba0ee3f58cd632e803e385a7aa9ed846e214861a226802e00f888a0f2813a2628ac6392954288aa1b28db8482452533b4cea1c685a8492780533b4ce847a12a9e194cede7a11fa2354ccce0a3d48f969a58fa200b8cba4cc843a1a3a68d4ccce0a3e5a6965cc804e0028f0a5cf93324eea6ba19b53333e5a6964e697322cea0ee40893893e5c00a5cc8b3a3d4840632f802a0ff8cda3e593324ee933a3e98e169e089e631d533b30b8c3693e53334c1a7a215197323c4862e9e593314c1c3fe1684f970ff8f964c1863616853074c1a73a4e4800a5cc8f129e594c63619fb94c1c4060ff800a4ee4f975cc8f124cea7964ce84061e28cda0ff83ea32f800a5cc8f1211ca7b64ee936a4c1a1ae8d8a34e7ef807e344841a43d91a24d5937e2728e163e5535726c88b64d3c91a3675307101878a4da973e4d987de4c186229da533b101878a0ff800a4cea7b64d3a1b68d6a3668a3855a1d993694d3ccda32f8f524d38e16462534f0ff840600293ba4e48d824dea41e40893854cec3fe101800a4ee93330029fba0ff933217d933a16894c54cec3fe1008406129848e85653330029fba101878a0ff933a5d5a19286a933218693694cec4061e2800a4ce94c64d3a06e186a2e54d3d356101800a5cc8b3a8ba8f368d1902221e914e4d3606f1018766186a2615d5dfba00a8402101803a120975612b813a1d4a2217eec4061e283fe100a1b688ba35a8d9a28e15687664da933a11d861a8bb5f9f34a8d3239f5f3730d8dfe3e95e0b5318d869165757) (ReplayFast.packedGroup 6 0x127c5a61279b9a12a9a31127c4b61279a19169dc526e784a269042d708284720b585ae1ec85a61c49bd67589cd202e846e35a8e6a75447138648e7273745a76b8820a1ec848612d84ba16b82d6169810e19f96c61c4a6a62f88be6043a6de08284723178c565ac907e1dc9a595b1c67e08287b212184b612e85ae0b585a62f88be6043a6de11c8c5e31896c661f96ae63387e65ac877241f56c719f820a1ec848612d84ba16b82d61698be22f9810e9b78c5e318870e5b187c21aca16e21f9a3a0c496695b1c20a1c38be22f9810e9b784725ac907e1dca15a582507f7259a3a728907e6f356b37079a2a6ef9c3241fc5d29ea47b308282d6169810e21085467009aa20569ae219f86967129c861dc85325df91291b8c96a36b46673178c5696a9919181cc5e318860662099221fa96c5181cc5e318860663487de5c946071f987e25ac45a711c9c5a72e84ba12d84867409a4a9459bdd0b5e69a043c20a3178c629dfa78204386660b59c5e20f86ae18185a66cb86821a585d641f45a71818c62317883e11c998e99f8d1a1198da10b5c20a9dfa78219982d611c86e2663a67e119885216946e36cd820a9dfa78219982d61ab810e6cb85d61b8907e1a587b141fc5466db9b2a6d79b566e2824e1dc8dbe41f85356cde77e0439b710b5cc5e318883e0b5a7b16cbc10e1999b660825b073fa9975199c10e19987b39a79b8e92c46671a3810e199a7829df820a3178c621ec874220f9b711ecc4721d687b21b59b711ecdb4e11d9b45199c10e6d646079a7a789043dae29daa7829df820a3178c626b8810e199883e0b5a7b2717410f0439ae231882aa0a4a7829df820a2f98bde31784021819c5a7179c5220f86e217484627129c0205b877201492e21c693c9181c4026b882aa0a4a7829df820a2f98bde2d48b566c19d620b584621ec86ee88b816e01486066cb5b076b882aa0a49b0602e84022f98bde05b805259c9b2f3178c566cb5b2301ca4f5043d6720435b07086a2ed59ce30289647b319f86e26ea9cbe12a9a4d199cb522d5a67e19f86f10b5c4723178c6220f82d6717410f151820a9dfa7826c884723178c621ec810e20f82d772f848612da671043c20a0b584061999b0672f849e12d9baa69396721a0867e04393665039d2e6cf8ae674742d72d58b320b5829e0c942d72d58b521bc84022f98c5e31583120b5810e6cbd42a5058ff65075b070828b562cc84061b886666e496721a0867e73983266cb93666c19cc61219be91ecc546082a77e9e09b223178b563188b327169c5e20f87b210186e2199a67e59c868219f9c860c99b364d99c666c1cae6503810d1eccc623179c5e20f8b523158b561bca22e71285d66c19c0271f87b21dc98e63fa98f16c8cc5e3189b227169c5e7149c6e20f849613086ae6f19a3217485d61b883126c19c0271f9c4a6fb9b356c8cc5e3189d620c4a7b220f86ae6f585d217586e27549b3a12e9d027289c326d09bee6c85b3b72e9b3a6c49c0e7239bef09390361dc907f41f86516f5dbee6f5848e7345bef12184ba6fb67b372f84ba749410f043a2ed6d9db666d6446b332846a01467af6e69a3212c9c6d6eddba63e09bb59eae1929e185ea9e8cd5e11b678b8a2a4b19e0cbe22f9879a9e09ae19e1c0ba02c85e9836cc5e315a0da92c901e3fb9a019dfcbe62f887c21e5a3461f08be62d48b562f1a77e1bb836a9e0c67e168677f6b8a76b1a285a19cec6926b8669f2f88bc63e8410f2f98bde043669706a9af18d1cc5e318a3469a5a22a884e2125b966978d18c5e31896a2626a6831f9987199fdb927149b9a11e9bc56e4e67e6e4849e6f5667f12184766e766736f89a4e945cd5e944c0ba11b650736e85396cbdb3a1219b2d754dd5212e9cdd93bc4be68664b33178c5692ca0da682900667f64b33178c56662997a3fd9981917c77214fa4b21ee645b21c9b591ecd03644a917a1ec87661dc9c5e1b89c496d9db4e1219b655dacb522d59769739dce61219bf9758e45a7589a61916c4be12d9cd190eda226f19a3211f9b99688da2211d848a6865a2368884a26e45d6312e84be6905d1b6e99c5a11d9bdd6ecc6920da5a6b69a9a493e1dba63e19bb16e3db6e3e09b8d69acf8669a5d0b7589d1a3df9d09758cf863e09d6171dcf8671d628b8a29c59756dd023e09d598a2cf8272161a38688fea3f897c1868d7ce3fd97c572cc1e2061577f45ea5114d4c1e202880fd082d35218685a208291432f98bc68b2420b0829352184c61a220420b082935218685a210984322f88be69b78842151977e72c9c16056a1a244f86123268dbe4509d1244185de1759b1a91c9bdd868cbe62f181de07981fa6db9b1a69280b2883836972cd35218685a2109a1a22f98be22f183660da88721a5867e3e89c8e72c8f823ca97cd868c5464d48be22f9a6de082861a16884265dfa1a21dc85ae39c8e8e70fa19270c61a33178c5686897715dfc8427169c02056a28a712877214ca4b23178c565dc977e)))) (q (q (q (ReplayFast.packedGroup 6 0x1db81621278b81485c6663168ff238b9959310c5666af476f127876a1db8b8373b9c1e1599ac11dbc62204394c62e0876e72f887a6dc4b833168c566f885c274a8b3338b8ffe60e476b1da862a127810e2cc88761719af26928c5a3178c566ca4b33188862a3168c5e3189c1e73b9ac215994c65a694fe61181aa6dc9b1e21e9cbe1dbc49611e84927499baa41f9a4d1dac76a1998c5e3169962315997e04381621db8a5e284823a70a9ad21599cf9284da826d5476f1998c5e316996231896e654ea2ee9a5476b0438666058849e2f98be23178bc61719c1e73b879615698f26ea87721e99c9666286823e8449f1999676127876a1db8c5e316996217085be6bf9c3e6968a0e6d5823a70a476b59d876a127876f1f08be62f8876e1f08be62d48b562f19a1a1bd476f1e5a345127cb823ff849d1dac5c23ee9c3d127d6d22e0862a59d810e3168c423178c622cc849e17085be7059a0e70f9afe6a496ca5c0969a1da876e1e98a1228397262c2970e30191fa485a171127c62a1f08c5e5da96fe5a9950e2989b5621e95161888c5e70a9c0e6ef86ba5d884921259a2a1279c31543d51e1f7950d5a9cc5a31796a664156ff3178c625a256d32f98be21f08795545cc5e54596bf40898cd545da926bd86ba6c44b8359d87c22f98be21e5862a1f08c5a3178c5631895165c695862e099da63181aa5da85be6bf55171f08c5a3158c6254596be5bf87e238b96aa5da85c270f551718a87c23168c561f987ea545990261e8e2e06a976a17085be6c956771f0810e3168be62f88c5e31587965b4862a59d87665d49b36645951664097ee1fa81aa61e9a8a69d5b372f98be21f0879659d87663179b2f3ff90226475a8b16f97695d4cc5e3158c625b28ffe5af56775b49a8a5d49b1a5b4862a3168c5e3159cba59d9a4a6cae72e6a4cc5e6a481aa6b6d0225635a933168c5e40899e1692cc5e3158c625c6968b408972159dd6d22f98be21f087965a296761708fba74456771f0810e318976a6f786ba69296765d157535b48be62f887c21e5968a0438c5a31785ce16f9d125da9bde6a49cba1ae9a4a5d88e2e5d45a4b124847a1259a4a6e9907e7405a935b49a8b21e9b6d5b4cbe62f887c21e586660438b522d581628d196d21bd86fa19c9a8a6e9855e6ae5a8b15685666a256d304386660588be62f887c21e585c216f9a766a4876674496d23ee9a5b3168c5e31896e665881aa54e56d33168c5e5b49a5a65856d33168c621f98e2e5b45a933168c5e3158c6263c96ba63998de06a9d465445a776c6856669d568b1f08b522d58472188968a8d15a836a085666db5a6321d9b89696ca0e6db823a73e5a571018799376cdda3395a3b6d69b6e15c9b4548ac3f248a445b11680d168cda561074ae32b8865d688c0ba04e47131c49b5909ac26a9eb568b93ca3461cf9689686e3621be59fb36f85355dfd77e6a89aba15c9a895dfd9fa6e6857e6e946675df866567ec5761629c595dfcbe62f1836a2108be22f186925df5673439841d199c66659c592341991252f7da56110466721086662f88bc66b88bde1a1977d2f7c8422f98be22f7577f3e8a0d92f7c79a2f751430cda5a541fcd22140903f021843913ac4ea9454bdf2d48c5e2d58c6288247b343d906a03f46e34299061199c66673b885e72f4667213885672e46073308e150b5c68e3e8420b143863d043e2ea043861a187a2ed043cbe62f182d66ec810d06cda4a1289ba5043c10e0b5873a2f88be69b7a69e06ca45a717a28a18141b306c820a11c914216d9a2209a85a7357885109ac26a69884a26eb426b129a4ed06cc10e0b5873a2f88be69b787b206c826a6d68be22f188727178fa2181426b1eca28a06cc7b20b58be62f1907e06ca2ca6ed41b3082847204382d61ce81b241f87b22f88be69b78c5e3158bc62cc8fa2181826a21c9baa74b868a2c09b3e1b89d1e2b999fa67c426b04382d61ce820a1c4868a83b41b309a87b206c8bc62f882d60438fa221c873a2f9a6de08287126db9b5619986721dc9b5d09ac20a11c87b20b5810e06c8872169873a02e846e174907e6ed868a1008be62f78b5610c867209a816e11a45a70829b4e1239b8106cd07e04382d61d4873a08284722f98b56169848e5df903e6ea81b26f8577f04382d61d4873a08284722f98b566e99bde06cc3fe10c86721a2826a06c56c702e96b335a846d40fc20a169848e40f514345082d540fc10e0b587521ce820a11c8be62d585a20ff843219c868a09a81b26a4903e6ef41b302e846e04e8d6a11a81b217b45a774085a6749507f1ec810e0b5873a2f88be69b7820a2f184a641f96b221c9d263e89d5a18156b3102871141fc20a04382d61ce840a129907e11d87b22f88be69b7847294587126fe8be22f188726f88fa23e0860541fc472746a51674047b39ce82d51c4c4726d184761299b4e9459b81169dc3240f9ad9127cc5a31589760888ac10b5c10e08284720b5998e99f8d5e12780ba9a6846d) (ReplayFast.packedGroup 6 0xdd8b1e864d1fa434616f2a68c75856cd1636760ef2669b29111d22a0298445836d06a0415a771aa8d2669d60272fe83697edceea3b791e5758cef29265d5b412910d754cee63808fa9751cfa63e88eda9025d2f47691e974ac42211b5d2732e8cca3685c7f32b9c7d60eccde33588a260e5d1f32e8cca3675d1b9be8d9d744c0f629b8d8e43b5d0b0708ab5740c0f67ad5803025980173bc8aa84d5ce78e3a63279e5cdf7e788d9734c3d22235cc7388a79572fe57a0845cbb09ba419728c97636b536f4db869d6f5ccbe3368e15645cdea18081827eb42ff2e482be0bf58c732da709276c52a3669bd5274c9d22ed89d961ed87a1f987de631587b64587ea61e5c972ce8b3e1bc5bd714a8516357a4151ffc7fe6f58c7d723c0ee7795c87109a0251bec95e978446311886f971fccc23835c772ce8b3e1bb5c6f02c8139595d65622a962d719ccb23348ef5717c2be99e573b30c868e5ce5c533c58fd96eac7a6581573b5ce9ba9712cd263bd5c3370c97c570fc91228e5c339b49af170acf523e95c1f30c8c01703c1c228c5bfb2669bef06aa6516fac1d20144b0f30c8b0d6f8c3ca0d65aab1099aa9547d51e06a990553bc98a53b89856f7c1aa9995bd72cea6556f3c3c20a7a54d6f1cd2a2c45bbf02e8141463d22629d918d6edca3228e89022b15bb31ff9b6d6ebcf6a1e55bab9308b0d6e9c3fe1a65b9f0af826e9a158876d788dd534cd8236194d15a7c7d21f298851f3d69e1f396c9451cba22a691456e6c99a06a83769938a196e4cc263d48fa69118df63808ede95b91e63f34b073098b962c15b8f272a3295d0c8325d05b8b5a6984606a94fd6e0cb962c25b732099b6f3da9b670d187956d7c2aa0d65b5b6d6a2ce8da87728e85b5b6d6a2ba1d8a2916d6c7821d9a35d6d5c85234586056d3c5c216e8fdd6d1dfb62b99efd333cbf290d8b6633389156d0cd363e65b3f10184021bc5b3b8c1a31a2b9a0a96cdc90a03447cf1f287cd6c4c98e2608d1e93e5b0f6c49b0e2d9556b29e8a7229295696cacaca30491f942fd0be24e5b1f29a8d8243b5aff1aa869a3a9866d0e7c8220e75af7208a40545fcf5220e8fd1206c81a45f4b033098b015adc1c23928a352c0cb960ac8b010b7c2de20ba3fd2bbcc122bb47cf1f187ce5ad5af32e4a58143bcb7243b4f3b2e48f3911ac40211a420b08d82091f5c7d688a4e3b3c58e394dfca5e4df5ae7020a20d5ffcc065ff52d733e92d56b8c9269bd4d332e4a635284cc26284466734c86656b4cd522145623307a79d106cb9258843ef0fb84196b0cc266a047132e5871109ac3c609a5abf2e9a7996a4c3ba91949af28d8a3224489ad6a2c3de4a75a830f3a44d4a1c99a4a1528b2668c164a25a771aa869a3a98ef53cecf021c58f3969ac89a30c8b070ac8b05698da62407900e5075a63508902a5225a5b0f2862a2235a4f30e8365692c63616d539f4e0939e37a944d68ecc3e68ae50a0d95a1b20488894e0cde237993813e5cc323e549f322688a227c5a0f2e58c1a772598f228889e2a881c228b4133226889e3328cba2e88ab225f898204c8da1640c89a3e558b72ab89f560ecf7630057ef31692155dfc4f210e53a72ff8fa54e8d3a64e8576b186a6991fbc0ee1fb57632ffa4455d4c40a4cf858e4cd57033cda185485cc3e2288ad248556ff3d78c015a9c7e69554f972e78f9559dcf5231788a22b48c3e0ce8c012f1cce62e08bc6405902e3ff948a5078ce659d96a652656d313da57d5a9c00a20587fe1f0973e4ef94724f993260b296d229796a651856d30cd950d5a9c89a2a28a724b29e6251256778fd8f5252655172028885543e6d60de54cb30f92173d783463004f871869e512f1cce651e8b8340990223fc900a520941651f8b5720480092d4d3fe22a940d2bfd36a3838dca3f34a132a883ce32047133068b05199cafe239449f209a65509acc2604841b306c876e127888e09a849e06c876e0f0888d09ac10e2d486662e041b306c876e127810e1d394c609a887268e426b2f18be206c876e1d3849e04394c609a8fa219e8be62848792532426b3178c56868a40e5f4900e5f241b3127977e043849e06c876e99f87521cea43a199871106cc4721278b5609a8d5e9e5849e2d5847209a8d5e2d4810e3e1885206c4f873178c5661b98663fd985d06cc1b23e19a6a1289c7506cc1b27164b571db8b561ce87522d4849e199810e1c4c7122e0d8b64b64b571db849e663a69a13a4b53127977d1dbc49e199810e058876e5df4a136ea9cee15c9c5d1dbcbe62f1a2ca6b8876e19f8a112ccc9e69304a1304386660588be62f88b522d5879a28486ee8d18b81284cb523178b56318883e11586f11dbc10e284843a34b876d284c08e6b8476f2f18be23e98d36742a4b11dad78e5e18ec25e4449f199810e1da849e172876e18a81624859d1270f85666b9476f12785ca2849a621db4a13127876a043876e21d8c5a3158a122cc476f0438666058a2ee284449f0438666)) (q (ReplayFast.packedGroup 6 0x1f987ca658522763787da641511738b98f13efe57291a95cd311d0da9a091da2c58a21301e6b64079279094c0c209442b7319837207782ea0f980ea2d582b51f3d69e1f34aef2dc8aed247cb8e24749472a18945248ca562484bbf30fa6452dfc5669254af72969809286cb7298248f72de97d90bde52227d42b703a82b69a682b623d81de40882f62868a6255b4a1b91a921231aa6869df42f70cd82be2bd42b723d8b860af80ea0dc8c6607783e64088a1a2a282b6435a46a430921231a8c0e9df948666880f20bd826e2048e4a3f58fda3d99d610adc99e0cd82be45083761f0819e0ad4a1b0cd82be2868af70dd81aa40599dd286e46a4848a1a66699de3038c45286e46a4848b862988a1a31a8c0e66848f71e484c7408901664642b739281a30ad8fd903ad0223ff966a03a8fbe3ffa34e4088a8a2efa46a484a17298e99f503acffe2a2837231981de0f98fbe2e182be8d383362108c3a408948e52599a603ca4d267d8c0685c950e2bd8b7e48692266e787c21f786fe9e6911646c90c242781a2069888260582f603a85f618892da09c82160528dae5f4903a36291022509e9623d858a11484c5934e4d23efd0229204a832c88fbd286ca8206a8a198d3c7926cb56a7973a44540cc1a240c4bbf5a9a5e22ef56a75a999e298896412efc3360df83761f98bbd5a9c1aa0cd96a60dd8bbf0af96691e4d0221e483be0f08bbe695d02e54c521f40b8ffe54e4bbf0d1921e3d79a561e483c230e90228d38c5e4859f363e98df295b8fce3898bbe953902e656654f317a68d8d3c7920f090228d34a1f06aa54e287653f0a79221487d0221e483c294f4bbf3f487c206a8a624878b1a2c5a6522efa619286c8f228666732988381987c3464cc653f40ba7ad8d3d02e9ea605f3918a3949ed9824019a092dfca6206a8b7e31188f24848a1a95c9279798c82698757ff1619f3d55bca8a55b4e377bb81fa8174a9753880f25e7479340b90221e483ca8d38c3a0d18f6a317a6aa488a672695826e9eba4aa3e99f363ad8df295b996a5ff8fce297995a30e92220aa83463da9a5699c8c5e9aa9e622678e362a58e3e231a53d9ebd016660634f1e483ca8d367ab3ff99859add9863fa99811e4c34631983720f987923daa6b59e7c676488678340595891e4d0221e4a42d97dd0163ff966d90bcffe59a47930dc8c660f990221e44a8f90b85ce2a347931e48f5e920d0163ff9a091e4e7821fd834630e879297d836a99c8686920a77e2a28c699e6cffe678678b2679c3d9e0cffe56365f71fd92763ff97d297d958d9dfcc0e30199f19dcc0ee9dc40eb03a82760bd67731c383016e7c2be48690c2484a46a6e765f748690c20af8b8603b82f609b92210e0e57291a81aa0e0837e2c9a5f59dbc2be0e067430aa83695adca9e5ad43272eaa7420c95d632ce9a6a758673b269816d9cbce0a16c66ab2b4a6a99ace6b21a6670b0789fe59bdca0227e899e2b066df9b783696e9c4066e9519f3828fa942bd0ae46746eb31686e96fac1ca6fa66df30e8bfa28064d330ea4d19b5cb5a03455cf06a95ce2c98a216e7db9e0bd66d318280f679466a703c80112a3c99e2a3a5959a7c8265cb668f2678e3e94f474720087469a358172678c3e3828fa639f89fe2a39815286d0da91a91da484a76e28658172ff8bf66058369487cfce3f48e261f0a6820df8bba2ef8c2a4878a1d9a6c99e2a38e4a965653f3398f6e94f57fb06a97f99a5c3765738bba95c921231a66870ac84dd9a0d0da91a91da484a77199fcc3299cc2b2488625f80989f57afdebe87e847e89766671878161995cd2a93e64170d19a5557ddac29954f9b158a0e91c8ce22856a4163e6470b1c2872257d66572ab9a4e2fe9811605ca02199c0921994a972a59815993c2ca1f483815a7c7da5a7663735c8b3a5cc4463122a2210b8c2e211865e3067a42d5adc9025ad6583101878995fdf9e93e6557031846d772cd2a3499dc9953d1de4388375948cd2a38448c3137869223065173308e11942c34669365030a7938993ccbfa0d964ef3368e1192fc2be1e3837592cc0ca940466b3b88669642c2be0b295fd63ed8fa64298fd558d57655388aa558581360489f533acaae33a646791b8211883e20e0df4c933c588323f4465f1978c9249c645b344927174bc8aa74ba44f290a4bd90ed1e688244571158f1620c86f5903cba631e48d32349a0d118cf16118625b229a259901c7ea9a05d2f74ba36b2dd8c122ba5d63758a56d8bbc1aa266a2ed3c3cf0e2d9481f3c5881e987636334a88d98d1cc3e488631b3ba8ede33963033888d9d472d10641e49d729e818247289d585bcba285b62ef0e0a64e8bb503306990318bbca4e28662eb2d18fcd8a4cc260f3a7613a6c89e3a64a6f29b8215472c20e42791c98a2d08e084625b09b871188bc8f29485d479669d45642c8aa642622b3cf8fd5275ca7a0608dea275620f91b820d6aac6166aa4b1f3148b1d882cf163f34b1f26681aa2939b9a) (ReplayFast.packedGroup 6 0x575621f577a856970586320682da61881621d683c688758639af8d4e0f095e26188842575a7f24b6586361883de9b695dd9afcd4e319a6be887a5c30f08161353c2ea0b6881a1d6887a21c8d4e002a7c699b41a306781a1353c2ea0b6881a1d688424b683d29389861206c73aa13881a1d095d9206e85e0b6873a05894c61bfa4e26138b7a97096920af881a5fc87ca694878e43594f6430830203e981e6b08d4d970e85e1ce81620b7a5c288742df0ec82dd8a2c1aa3efa289a17e4921ce8161a16c33692f6853a148fee3fe9865a14d86a404986d924d01a40998650b6e8521d38162967874e05890269248c220b697323d48fd63e98dc63c493924e6a31a91155d3574986a3ff9859574d0225745cbf03c9cbe954501f40790126166857617902a61966eb3028c290b6c2da924c74e414c1624098d4f40b98590b6c74e05882daa13969220e900261a464b30883b29d542db1d381624098c520dca8521cf87561d3816230887c211c86fe4e493964e6938e57697de0b6a49261a8f5220997f269490d2435a432430915e8fd984e2b28b7a0c0a4463e9a6ea3ad8eea932a56e3be8db637c86c21b1905260b864a0298d4e304844a2ba910222c91fd924c73e0dc874e3088fb220fa4921a49221a14e8521d3901a0586853619874ea13d02605865ff371a5fd823c95e823684b0bb805e042684724c806637a9f51a10cdde837428b91d807a2b98289a0fda32112683b02d830e04e66e71ac923194cc4e294c60df9b99f227c5856a7ca60cf833a0de15aa0d583dc5ca9324f9b83d858e3e660f783d855a84b577f021977da0de836833858a83a6837159855e83568331a2835983ce0f2159a1299b9e6e683d856684b66e7165856e83a611b844a11a3cda151844cf2a3c9a11142bd0ae9b9857e154a0e99b9df221539f1542be0e67c6856683f428b42b8289321c91a04f40e30f18c85006c0e2006435f992835d2bbe6e62bb682f23c8a5a2885bc37139c461ad9bc19b9d1e295ca44d068ce4a9b981a1a0ac3ba453682730b8c01341c86a3419a51936cc3e0d1a4da432682303ca5522198211a07cf528fd681b30fa755a05c2b292641bb06e839da04c2be1c6878da03c3d24a763ff8ffa80b2cf9579473cbfa2f58aaa473680730ea4f2280580b30f980955bccf655b400f3528dbe0036803939a4b691c8c9a49161672d38b362d78b429be850e2558da5823c50a3696087821a1661269ebd821c40a12c9ebd76de08e821893276d5e378b4893278d61f324ca1f1762c06676267ff3458e0d9fed58e3fa957d9fdc54a16881619ebd0229eb47f319887f21e267f33bb8c2e93a9a0e39f8fa234a89e63d68e159fbc7d21f2987d9facdba056819692b8539774df1a0789dd1921e48606567e70ce93124c3a4359f8cd8a552651732ba515719dc6697f66b72e3a6b51e3c0ee2de878e45067df1249dd99f6c4aa124a1619f5e24211ea1d1731cf527314a1b22a8a199f4c31602085060879c6d1fec3ba1fe67cf309a775959c7f649d5577186a7c555ccc22959552b55c952a55d65673d4972a959a4c955cd00a55c439b0eb839a9dd67cb20383ae21f67c70f48889964d72a3088f5e3e98d265cca592908557b30983b231f552b54aa7c655e53a730f93a59f1cff255c552b9f18b5654a67c740995719f0e56e932652794992452b8cc8e3288ae249c4ddb2b48ad62fa8bee37667bf34788e586ccdba86c67bb25788d9321cba632166871518e15197d12691e8836197636f9a190264088ff265f559336e853d505d41651f901251e533f8db841d3abceae3fd900e5644eaf5618fe256046df1b785124cf8eae1d6533f0c683160d653374cf9336165856a7cb4eaf14486de35588123aba7790c7c31e25e814925bc96e36b67b3057903606b908a44b67ab33e841d9e6c47a107400f112800e14e66eb7ed97299adc7069ba65532e3a55157dcc0a29d8c6933accea57d66b320580099a6c3aa0e55fbf0ce83a13e7c9b22b788aa6219ddd048c3de0484ed37748e8e7794eb33ac8aed0efc3be7ef42830938ae63a782823e78ed109ec24e09e668f241898926ac9aa28e66879a1900240b9a019a1e7aa65d571b5c48ff25c6668371f8851986d0229866647405971d986d0165f3660b5c88fea5c765e34029715953d71e4059711948d00a63064d392597c23ff97d1925d0223fc97c9196cc9e196506f41b88b58d3c3ce4a761a7028805a07881057d4ccf648a88b646591017ccc31a04e57ff07e9dd915ec57a5ff4b1b2c68b262505d63318833a9aa5b9f03d8b29641cc2631d518b372879515ec57a462857215d9fe9462c57a7eb858a462457b163859215e9f995ffd9065ff9f3216591895ffc5825ff59078699f5215fa1d9432cc3e432427f428827d602e5ce3e957db95ca46a5fe5657595963d5a7cc260f48c7d573c3b28ff556f24c88b5521e6b21a8437f0cd87ca0df40eb40880ea0f0a7a9467cc3a467527b3c58e4a20c8fd9489d226))) (q (q (ReplayFast.packedGroup 6 0x202c7e251994622268b065158ec23378cba3bd8c260f492de4ec82ca3148f02013866e00b8cca00f826a4bb93721c59432247826e521874e4d28daa0518d8e03e9ed51f8c7e22d594691f8d2de4ec93d61f894624e3945a6af92ee2e487160f4969e2cf880a4c68336887928d4e3d4622d593754b7d2de51694624e5938e51953974b7945a40394614b7c73a4b753933f894694b7c3d24b7538f5cf93773fd94693e6cf9a8334c073378ce232e8cd63328bc52f8cbee2f88b65105c4163019a01105c416662900e65f46c30af86c14b6cc2231d528b23c88aa4a2525f36f8e3148de0f27c9515b0799d6d1c8c3f235292350c1c62273442db3d4872106fc1be9a642cf0b39af5048d15a0c182da4978ffa05881220caa6d9497d15a0c182da04898262e890265a781610c1c122967915a618915a4a783060b6812209a8c2632092da4dd98566118aa22a494fe49780f24029b1e72e986d4ddcff20b652db0b681224dd43070b68122456826a0c192da4ddcff257843074568c2628f8a5a0c18c814b6c2da3fc915a4b683064a788f20b68b8a04894fe615a70e497900a360892226688aa304986e42f905e09b8eb6377980d0c1c2da048915a0f483ce0c181614b6c2da048915a2ca938e0ec83d24b64b2b03c8b8a0af93763cd8b294e3c2da048938e3fc96994e3d15a3098c7e2cf8122573880e96781614b6c1623fe9699497c2da04898350b6d15a0b683b20b6915a048925ea148c229d5525f05881220b6986a4568fe661992534538b3e202c80e57346c723c8e2e06aa6c299e43d7067a20d0b6d69245682da613929e048986a40098610c8cb8e94a42db048986a4568ade4008fe605898663089abe57692da1b182be2de937228f981e0b6982e2ab8a9253d983e03c937638b8e8e8a242db048986a3f998664568ade40081626af92da308937260795da0b689b222a9cd2621832253d80f299d9ddd0c8c12261a900205882da456862a734412304881620f5a49104bd68e0cba551048c80a0f5915a0b6812e619812253d83e29c38e1a974982d048c12e4569a925a4880a210832230781221b195da2a4983e2caa41e6074b2b06a82be2a1a22e954432304b83d6619880a45682da386982e37883d2845412f202915a6a483d6497812e494938e5f9832257782be95490ba91aa5722bd8b2a96f8b3a5a7538f0ca91592cad00a610432b2e8969d0c8c3d65f9915a20282da0f781226a28c1e608939222a938d04bc3d645682da0f8a70e9c4929e4e497e660888aa4e595de2e981222f4832236b8e2218e812e0ca938691543230b6915a0f8a70e9c4929e0c881222f48ba6202a38e782863a04b832a4e185250c8cb2a98c83214e5c3d645683e29c497e64a798229c3939222a880a0b693965318dae78280fa739539745683e20b697e14e3e10e99788da347a119202d15a0f48809494d00a53e480b4e5915a4e68ba6576938e0b6880a5f7870e18894c5202cb3e2ce880a4949c514e6d69e45653970f582da4e5951655c539745683d61c5826a577539340298314e3d15a0f482da223525f40296951b1d15a93a92da32046c32e380f24dd43d70f58f524568c221b0925e0f38b3a9c3a56a93246c3456864a40994f65a486c24e4981d1b0d39a60f81aa456826a57682be4e393963d48c56907982e2668a4e183a6522d18efa3c58bbe5f7a7ee5fc870699383828bb833643590ba2c588fe8838a1e457a77205f81761b186c285a8646756539b4568c224e4a16e6075393456826a57682be4e497f269490d6430a5521c197425f75393456939a4e4882696450bf2dc88aa29088f242f56d325d8ac5574c3ca223469f5b4869d456d15a574585b3d5a53663152df2008885456d2de0f5902e45652df4b79159614e716475556f019956d456d85a456985e40983d72d581610cac3d60ca57e318e888d53ce7da784515b3dea66d414c0fa4564d4f0cd928d2cac092237481b0b0a7710b6c2da41482da2068b56574481b99b82db20682da2ca884209a87592cacd4e0b694c6058826a309969e4dc8c822ca896e78297e29c3814a61494f2577d00a577585357694f353c9de55f8d29e6088c264dc97e67828c8209a94c662197e240295da60b80fa9705823613900a61457e7607900a60857e373b983155cd7de40297e12cac1620b6881a09a969e3538c2632093724a795725f7984e2b2981e53195da03e82c22da896e7828b2a6219cee60b4b2b28f8a92a13983e61a8f062ca5573353881a55c8ff2a1397e555ccc263208a3e058969e2da937209a929e0b694c625b8d8655ca70e2a4a84e9af8aca9b68f023fca7c5a13d72a9fcc6920d667c753f95e261180ee0b08b2955ccc264dc94c636181625a78b3a4a7988655ca6be9b69cee60dcff260d66db3fc98259afcff261565c328f90ee887c26e0d6501f22a9eb5353cd4e40798630f48161407cd4e20682da21083c61d64d4f6188d4e407a21e41495d721c8009407d01e05883c2576900e) (ReplayFast.packedGroup 6 0x80341bb362a58d013c04e00693e60b3932606e83aa94242cf06e801a4f9a50a06e804e00693e60f3879251e41bb30181ba01383b60b394990edc3da04c943e2e9944a2268cd632e8d72522880a3838de298494710b3c3da2e98fe6453948906ed44a00693e6013a29251e81ba0f282cd0e7cae683241bb4be801a4f981ba0b3da621db921506ec7e22e18a4648690c2013801a4f981ba4c9862a1fd887e1bfa21e961404f01392ca00693e61f883460b3839e06781aa1fe93250e7c01a4f982ce1fd804e4b78f6a52683d20d187f24ef804600f839e8ff81d90e7c7fa4c987ea80c42cf0138c5600693e648592de3da949a5228fee507404f00693e60b393260d2804e06788220e783a22d883b652283ae507849e3fb94990edc01a4f982ce4c98c62485404f0b39326318804e1f8801a4f983b64be947a4b28a620ee92aa208a4210eece2631892165228c0e31a921295ca7225128c3a2478f6a4aa42cf01387e200693e6011803e0dc81da4b292fa51e83ba38982cd0eec2be06a8a62311a6950b3d2ca6dc949a06a82ce6c992163fa94890b3db720b343b74859489013d2ca00693e61f8889a013932606a826a51e8a623e5947285c921291a8fbe99c83b64ef87ea993949a6ec941d0edce2620782cf38b9499013c01a4f9943651e83b60b3401b3358cde3388cca32e8bc61f8804e006928a1b193269ac949a38b8cd63328e4e6afa82a0ee8ba2747943e4a79472226802e00fa13e85388aa24c944a77aa70e04f46c7013928a00687e20cd8c3e50d947a0f4939a6af8c824dc92fa28f943e0af8b565268f462c786c6512a70e4b252ab3fa94994a2cc0609a801a0f4804e1f8802e011803e4be928a96c943e4aa9a924c9a70e4b2813e07680f206a9d994aac7e2013801a0f4928a96c943e2958c26315875e3358cde2b48cca5268e4e3dd983a38b9d620cc93260afa1461b18aae4b2528b013801a4e694720f48c2652287e23358cba5128e0e378889a4dc9d1e50f928a22a8e628fb4f270f8929d1e3cfe251441470af878d013cb824aa801a3378cba30983d24e6937274781460138ef684692be854404f00683d2309937201392aa3c98f364ab92bf1d38d8236193454abc3721f8889a00b804600f9a5a84381da04fa02a77581aa24c92bd3c9c01a4aa804e0f48c264dc9d1e05183721f8802e011803e854a7f26969cd2076813e80d9de606a92ae4af80fa3fc8b561889361051cc260f4937200b803e3ad8f26844874e0519de668a900a4bf944203e935d4aae50200652534039329410cff64c748934cb8fe24ca48078aca27215ca1810e6da92201404f006875e2b4804e3158c260f4839a6a4833a201d25260e439b0e6900a4ca439b006804e0f48c264dc9d1e0e683071d383050e6c3d230993724c58d826af92d200b803e4c081461c980fa79e8ff2a13932d013c04e408931d013c01a0e6801a0138c3e9dd404f00688061d7804e337866e0eb833a3188cd62b48cba60e8c3a3838892222861a4e79b59224c80e00643773099371006c3764098019191c0d6410401b301801a09a92f9006c3764bb93d604c92ca1f88a661838c222e893ae51c92aa1d788923358cde013804632e803e400a41e55e949a51293260768f522668c124dd87ca0cd81aa0af8a82a048fa65f688fa883a6523d28f4e4d68dde385908e46f81763c589ce084861619b93be22c801a191a0514ebd43651e93ae2268eee68354373198c0550ccac260452ef4bb8c054ecc70695452ef4bb83764ec900252653b340983754bbc3764bb902650f52ef0dd92ee0f393b298d93ad501cc2622688a23358cba62d8e0d4ecc3764bb83ce3098cba4ec93d63d4914e320a70e2ce82369328fa64999a3a906869616853d74eb83754ecc3764bb93ae0f3914e2cea4ca17285de08f53af406939740994894bbd2ee20ea80a57352ef09a87e24bb90264be52ef4e59a5243590da430909a4bb90264b252ef29692ed4e5d0264c953933fe90125274b0f0ac8b0d4e3c0fa7ad51db03e9de52d4cec250343770dd92ba2268cd63378ce23328cba4768bc604c9d1e4fd83ce8d3a70e2d4a135476c3764ae941e36093f604c8b810ddd41e1f8938e4e4826a4ba939631788a23088ad23d48c020cc8a6600b803e9f981aa0af8b2a0dd93f643590da907920647693fe266a7225caa6523988eb63c58f3a4eb53974e5941d4e6cb9669a539740294214e4cb82507538f5078ff250a53770cd82be6e6534b06a8f462998a214cdc336717531b20486114a9c1224a8d7524cd4b1f2668336312a62243490da6ca91da4a894352a0c2be2c74a2343892a643691da38b87e62a08a21291ca469ba52ef0af81aaa0852df3158c260d1a6a91f8c7e250190265184c1b0d1883d247cc620d2a6a91f8c7e22479466306945a363cc564854c1b51887e224794669ae9375247d462247900e516491f1f894620f48c261ff9391202cc1a64047e31f89466518900e3f8945a51a880a6a49319)) (q (ReplayFast.packedGroup 6 0x6be85be6ee44e71399c2616a8e7670e45ab1399c2616a8e9270b45ab68984e6709820601884a210490f641a8ace35485aa410840200a9bba0298106246892e9ef9c2116ac5f639744e768985f6494891a16a84e64859c2e354a159139da2617d925216a9c2e24684e670e52536898062128841243d906a1109afa6a581fa04180a66ee85da39c9c3916ad0ea102922616a50bf42f87b1485ce8670d4e5f43a840a16a44e701884a210490e693980fe70284626ee84e63579ec23979c3542fd0ea03f9c0a485861642f52272b3891a24c9c22279a361485cbca2cb887a31f50bf68990be485441343a8546104521b17385be70ea2226ee521743e92166a58bee2d18c9e0789c1a3f49afa1739c3a3ee97962139c11485d4ce40994e1445cd5241050fb2fb8b4611f9bba16f9b4e17085ba6be9c3a7068fba7049a9621381e254e50bf2f28b2e42f4ceb2b48ada10080ba0148bf22fa813a087816d105c41633a49d724c89d543cc5ca3f450eb7049a96162812142fcc7e08e8c75422c87a6d450432b58ad2345a69103fc0fe1ecdbfe704857210287af16881211bdc23a6d440ff03f9bba2fc8bee2fa8b422d18b4a1709b4e16f85ba70e8a3a6be9c1a0e887961bd862a1ec90421eb96c9410cfba54747b31bd862a1868bf22fb80fe6ee85ba2d285be0e89c1a6be8b422fa85c228e8b466d39c1241087e61ec9b89410c6f61868b4a03f9bba16f8bf216e83a22d18bee6d39c121eb969a1ecc58a6a547af03f9bba1709c3a16e8fba70646f770480fe6ee85ba70688462fc8bee1e58b4a16f83a26be8b422fa85c228e9c3a2d19b4e1bd87ae3ee96e51ebd2261f99b5228381aa709823a54e46f744598dd110c0a207b810510fc9325e740ff10f847a2b386f643d906a1108d123438cfa7089c4270b93666a59a2601b80a6327810603f891a0bb86666cc444310f87b217186f611086b67018ad61ab8ada19b9c121d790f245e87ad1ecc6f611086b67018ad61ab8ada19b9c121d790f245e87b21ebdbfe21685721eb47b311e86f61ec9c2201f9afa4cf9c3a172843d110c6f6439a4e610f847a42c844235280aa70e85de6be47b343d906a420843e11e840a2b39a9601b87b2704858a4109a260298c9e041891a23789b206650432b3936670b90423a29c25322cbea2b38bca32250432b3896223789e616c8121327c1e232747b310f847a02280926899b3202982ee1ec8922327c1fa6be85c66ff4c8b60488dd1bdc47a1bd443f11e843e44090ea1bdda967ee858a704443f70686ba11e8ace10f905a43986f6977844e70b8c8a9e6807e0189c224d99a251bdc47a2b38002029a79a9ea9a263449c2e4d99c2110fdc1270686ba2d186fe2d2843e1bd847a2fc8bee2b58ada1e5866e70190b21d88c9e19547b311f80620bb87b29e6502b28381af6bb910e42281ad401c54e7fa4ffb3fe90067d9856a7e65007165856e89a4ffb7eba27a159a3113f8c6964a84fbf2f999513e5c9ca74c4ccf2709d39311cace70744171058c463fd8ccd3c9cb725cd4d8f400901a6824ceb31199866c19981333cfe265e4c6b31a8a7a29c954531ad53e2a29991318d0265ba4c4710590063fe8fee67f4be740999c52e0cc8e14f4b2b36fa22292385392c7db467e84a6303c9eb5291c93222e49f33daa69d275c0667d447ff23c87fd0f7c07e0f7492301693510d2c54e0d2439b30490bd011cb8e0e640430118041247cdc678549170f29b5d224c0d6762431f144831d0b8c8320b8487f663801920ac9f2006481f2f98ccd202c60227547ff2dc89211fecc129b24043010a6891fcc7da90147eb0ac973915ec57a16d81211f8cc3a30ca4f91b1c15a92143df34490fa0fb43db871849a85743bb0ee83da78184ba12d9e190f6c3ba783a21612fa2350eec3ba0f6848a1239e790f6c3ba790849a8bf43bb12184961249e510edc91a245434b36f877214d401b0d28c0600683d20d197e90e6ca5a975434b4f583ba3638019013cb3a932401b013801a0d290264f2434b0d28372013801a1f8804600f83b609b83da4f39d1e2e28a563608c060f781da4ac81aa975839a80d43df4f38b8a23c83e23c9a70e4f689224f443db013832a2e043bb2e0804d0edc04e2e0801a0d2804e1f8889a00b87124f68c2609a969e0f492e22e88c824f39d1e28f8d8284d8b2a22a92b233a93d10e6c3de4b8434b013801a0d294364f783ba3099d620e693ca0ed8f520f643b7013801a0d2839a4f28ffa4fb439b0ee801a50d834a4f783b2309833a3188ad20e6434b50d83ba318804e0d2921651f83b60eb8fe294694810edc34a50d83ba3189216505434b0eea80a0ee834a20a95cd0d2c3ba0d283b601386c60eca50e50887933f894291b1c04e0ee834a0ed93910f6d0124fa43bb01383ba4c7801a4c292524c790424cba6ba40a93110eec01a4c28c560ee92164ca43bb0ee9312404804d0eecc56006930a0138c260f492161ff88910edcc562288ad230896fd0b3c182) (ReplayFast.packedGroup 5 0x2fc8bca56c43a30189b962fc8bca56c80760189b962b38b422cb9c420f783a211c84ce13b84f66ee9c0a70b8cf23cb8412600a4ba26389e67049c366a58596048441370b8d4668980a60189b967088932364923a939844e1ad867e70143a30189b960239c426898b422cba47e1a2843a7089c0a3489c2e2628f2e130843d01dc3de0189b9601d80b213c821e6b99b5101dc31670280626e584f22fc8bee2f283de1a59c4201d977e41f8cae34b867e70b9c123ea9c36701879a3cb8f8a5f3991a04884961e787626ee998270680ba200846d01dc0626e583de1a59c420c580860ff8bf22fb8bea2b48ace2b68bca167816e7048faa70d80523e280ba01d9bba70d9a9670280626e58bea2d18b4a2f29c2228089ca19f86f270186b662a43170189b9603fc68a0f74077600a4ba25889fd018c0fe70290ea15180620e89c2e01d9b320c5808219d9c061ec85069f48cea6be9bba12080aa4b590e6939a5de1ab86be706886e1d640771399afa01d83a270b87b216a9bba1208d4602aa73e10445ab0e89c2e1709041139d0ea10285a20e89c2e17390410e8c3a21399b310e8c3a20188ace4d99c22344807e03f9c0a14490ea1518316052891a25d927270990f646888b626f9a95139c26e0f7cbf22f283690e8db5210290ea018822e168418f2468149018c06216a84e66ff90ea1868921018c5aa0e89c2668983de6be81f20288b422fa8a2e1399bfe03f9c0a063850a42f806210494da53790f6294a0d916ad0ea139861e6ff43df68984e66ff85be6ee847e01885a90e8c4e66ff9a2601883a216f9bba11f85a90e8c4e66ff80fe702908a6899afa028818e1399bfe03f9c0a14290be01890ea1518bea2d08bca1bd89226d4841243d906a3979c220e8891a2b18ac228e8d527b0a6f50e8c0622fc8bea2d08b4a04283de0ba89b20f98abe0e885ca28e4e5f2fa8b422578d1e8238ac23548a391bdc4e61bd9bfd248da2613990fa6ff418f42f9a260189c2e12c841243d906a06381de397891a24d80f27099a9624892266be9c363948ac22899c39397dc2e39790433989c39397dc2e06381de689806212c841243d906a1399bfe42f80fe7028bf22d28e5e6be80a20429b520ba887a0f985ca0e84e5f1399bfe70b9a2601884b216ac412439a4e6486418f689806212c841243d906a42084e66ff90be43a85463979c263989c3a16a891a6a5904226c818e0559afa08aa6c5410c91a1bd8ac5397c93616ac10602880a6))))) (q (q (ReplayFast.packedGroup 4 0x6e5907e53184ba70b44630c5816201d9bfe7049a9615f80626e58bf22f284261d384d6140836a70b9bba70280626e58b462d2869619f9c4270186f23cb86b65f7431701d9bfe7049a9615f80626e583160e8c42604843176a59a2601d9bfe07e81622109c1215f80626e583a216b831670284b60f78696710846270b8f2e6d483ca538446301d9bfe12d80626e5843601d9bfe6b4a4ce70e9bba44e846119dc46212291390e8c0766ff80626e594c612f848a12d9c2e6ee9c0a3488d5e1ce984a10e416301d9bfe7049a9615f80626e583a20078432021842a531816268984be122885a2129c2e6ee9c0a70686d69e843a301d9bfe7049a9615f80626e583fe2fc8bca0e883de19f868a70283662168162109867610f9a2607e84b653383ce1bdd78a408978d10fcbf22fa8ad22b6843d19ddc0a70180766ff8b462d29bba1bc84861ad974916ac21a71b443f02e805204e821a05b43a30a783dd01dc0626e583a210983160189b960e8859e70d9c126a580766898bf22fb8bea2f2843e7108faa3e285aa0f7867e701879a5de87627068c9e5399b5208e9c2627f89c25ed45ab0189b96702807668984921309bba70b84e7357844f3488da110fc0626e58413) (ReplayFast.packedGroup 2 0x6e58bf22f2a2ca2fc8bca0da80626e583fe01d9bfe7049a9615f83161189c0a1b585ae058911611880626e5831602180760ff8bf22f2829e0d985aa10f85e9058dc0a11880626e5831602181626a580766ff9c2e12e83de1a59c423cb9b520c485aa0f29afa07994e11b5c0766ff8062)) (ReplayFast.packedGroup 1 0x118c4922ca443f3e29a450c5c3126da416302184fa7cc40773eb9231018c062)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,34291942078),(3,5378642594998538279),(4,27952979976),(6,105667),(16,27553502854),(17,2784586084132881),(19,34291965145),(24,108074),(29,21791872935445),(43,34291150495),(54,66441957),(56,59089049),(58,4582881094558301713),(63,55407269),(67,114349),(72,88108),(73,6837403560780425),(75,674370982311033580561),(76,30251779729),(81,785105595571998831121),(82,13766483845257),(83,4439367835581750919),(88,6520469196968582),(99,11565311005257),(104,34279881743),(107,1025200829231714276358),(108,114340),(110,5911824444034404872),(111,27824827537),(113,6836922119429764),(115,1792762621682012202116),(130,8212346883627145),(148,6414433838246543),(149,3500503850672786564),(152,6561611423455139883),(154,115353),(158,18973426985476),(159,397288140450902393228292),(160,1145809340381305776644),(162,8050397425685),(165,7507624615810182),(169,66431641),(171,55918725),(173,7223873141223953),(179,4258723830093339153),(180,6836922120737924),(181,17419639812773),(182,17557484845256),(183,59076255),(184,34273584263),(188,19248976242696),(189,2328567414023475532972),(191,5048292744135714824),(193,59081385),(197,14520384033340),(199,16040811896969),(200,9856644067895313),(201,4186426006743361672),(202,59085505),(203,147225),(210,10492578945065515),(211,6838640511356036),(212,17349448419500),(214,82068),(215,2032750367912719618694),(219,31602362568),(221,59085472),(222,19662099985430),(223,19662509981198),(224,14536653850295825),(225,10066995192540174),(229,21516594318),(230,4088545417140809),(231,4256613390003505724),(232,44386860),(237,15833180736585),(238,8175442374234153),(239,78481),(245,1320385537884763464204),(246,2143142813759340562441),(247,108180),(251,20075359784997),(259,66942647),(260,64333477),(261,34157478080),(262,14595412521561),(263,20079519484420),(264,8142874722520726),(270,15691170269828),(271,7433265167522312),(272,4758337853920645636),(273,1894047872303763972),(274,20217226874374),(275,31333109925),(276,20217230544390),(277,17548210688662),(278,6978139435110535),(280,2001606773200131081),(282,15896651830404),(283,15829951401606),(295,66972859),(305,33871675962),(311,28642218644),(313,31316856485),(314,31320526473),(332,20486200251914),(333,20492646373419),(334,20492642702858),(335,10492234943190538),(336,20492646372874),(338,46221357),(350,61956260),(361,31870767271),(362,5922058785329796),(385,16317580155052),(388,25953923245),(400,4258721903255246349),(401,7613663612555785),(402,66437791),(404,21035958691346),(405,21043475934259),(406,21041998489106),(407,5388349358524867588),(409,32935873173),(410,33618242231),(411,16655125669522),(413,2001853407536357385),(423,2254708166550431815842),(432,1876317633397928465),(433,11440149525961220),(435,16317984118956),(436,14311925773832),(439,17005033648777),(440,142089),(441,7050432593597062),(442,8811239547181722),(445,15418976665640),(446,16039743163012),(450,4041639283470139961),(452,30254925972),(455,6767926818665001),(456,7335878853892539431),(465,50687657),(474,4547100727991107624),(475,114368),(478,1921456566119264700936),(481,17280321821380),(482,49903282),(483,8950875489104460),(484,8950256611160640),(491,46221356),(499,8949636802314815),(501,6768202503454263),(504,30659676804),(506,28641948325),(507,896327230841352891409),(508,6768205724679711),(510,1948551218563944980),(511,5851778945556),(513,7330466055084586),(514,3242263575798286),(518,9857678891561489),(519,1163698121162213146823812),(522,31734471363),(525,203571),(532,31870799016),(543,59082385),(548,26349670917),(557,11406618723912196),(558,11406619797654020),(559,11406619798702596),(560,28642218681),(564,16798347274957),(566,15696548434117),(567,14595962014340),(568,15695473642116),(569,15696547383940),(570,8178677569393288),(573,2092913033848825864),(581,50668165),(583,17349448422060),(585,15421656855129),(593,2182315359256980497),(596,4439755275993715350),(603,31329723048),(609,15970888681608),(612,14315832778760),(618,16386830994574),(619,2198916836179791387780),(628,11688643994617868),(629,7225763712521),(630,593518626070358726422905992),(636,17554119161506),(638,31730014916),(641,32936921749),(644,59088529),(645,266379987861218873837889553),(646,1071787896534285455880),(647,1016014860589587770385),(648,2649399901189596528142),(650,16383207118022),(651,14321487285390),(652,16383207117966),(653,16383207115918),(654,16383071587470),(657,5840366359381545476),(664,2143357926889411850769),(667,4902630614198654984),(672,1126911498020117295633),(675,27836912305),(677,3608800588128596489),(696,1929584844704326660),(698,11970670340647492),(699,3876132708717076),(700,11970670340647444),(701,6026877271229082641),(703,8989365270595788),(704,64078549),(705,59091652),(706,66433237),(707,64072388),(708,15696548432533),(710,11547631627283976),(711,4402421487757451276),(714,2001149307240846345),(716,16314620021413),(724,3825926647516031552),(725,66976449),(735,1078518944019884937062925),(736,10491891345806858),(748,33204556441),(751,8916930101606060),(752,7444245549811274778),(753,8530729333014690),(759,20142064946694),(760,17281662946454),(761,17482160576577),(769,114883),(774,8950050333473947),(778,24202299093072),(784,1163697976692145187478059),(785,17209721459866),(792,13765120655902),(794,7895345002488392),(797,30256771280),(798,15491466895520),(799,30256771232),(800,30256767136),(801,5357938585176137),(802,14527779408516),(804,66974903),(805,20080191621636),(810,276136600307031751799606276),(819,4258835430657787917),(833,600638190227451559449),(844,19257708261896),(851,1587452561877381652),(859,9579574526485006),(860,17557482746016),(867,34157424705),(870,4367733621030212258),(875,61182120),(876,13766485398046),(880,4902736579635454472),(884,8425243860378778),(885,12674428250394664),(886,8390129283606178),(902,33885100204),(904,34291176167),(909,3753197108367465481),(910,8989020731297959),(927,66447596),(934,7085755747341444),(938,74784054865502219011070316880934038),(939,8954177921282576),(940,1533938094001367048),(946,153381),(948,15966582935560),(949,4439367835568381575),(959,8952248132759136),(963,4385324640052539030),(969,11970670339856969),(974,13237654558633497),(987,8847113526539938),(993,4186142944763338760),(997,3808369918563359245),(998,31718457389),(999,3608518558708175368),(1007,17482177903692),(1011,34291182830),(1012,34291182782),(1013,34291178686),(1014,34290130110),(1015,17557085609150),(1016,32945285677),(1022,31721545773),(1025,8310940104939020),(1031,2143357926891024847368),(1034,1025254872427242722310),(1036,3589081871039508782596),(1037,20493313791503),(1038,7081983121665035268),(1039,15691170269833),(1041,2092913038010362900),(1042,7298155903778819076),(1043,221977),(1044,9856648233628182),(1045,208749),(1046,199475),(1047,261619953289292855430646852),(1049,203529),(1050,207625),(1051,9330740770671108),(1052,7786378383466204182),(1055,31317904009),(1056,207629),(1062,217873),(1063,221969),(1064,4992312894565125124),(1065,201493),(1066,203541),(1067,46219309),(1068,20217230544935),(1072,215833),(1074,66443451),(1075,9857681042977288),(1079,10102389892739120),(1080,221983),(1083,1876493624525727752),(1084,17557085609649),(1087,59093152),(1089,203559),(1093,16455825729186),(1094,217897),(1095,19662509981206),(1096,213885),(1103,978832084474884268042),(1104,19662107328025),(1105,15973171958408),(1106,10774465837557287),(1107,34016178336),(1108,204595),(1110,5638851964182024),(1111,215863),(1113,181023),(1114,204601),(1116,201515),(1118,204605),(1119,34291969183),(1120,208751),(1122,16318107055770),(1123,6362500855786379272),(1125,201541),(1126,203589),(1127,17419646114477),(1128,207685),(1129,14389802781321),(1130,57780890),(1131,49903287),(1132,215881),(1133,217929),(1134,15144767796357),(1136,213837),(1137,217933),(1138,151309),(1139,14114511200901),(1142,4184979313560670745),(1145,8988677133927586),(1147,219989),(1149,7444104811786046486),(1150,7516303143849202714),(1151,7083676930625537058),(1152,208745),(1153,215929),(1154,20493049026603),(1155,20486201562637),(1159,17480554693136),(1160,57767572),(1162,39487557129),(1163,7155734524663464994),(1165,31180509229),(1167,20151465702444),(1169,10492233063878159),(1171,586580704477760980259844),(1175,12886153763527723),(1176,2237909832024754692),(1177,16455824414892),(1179,9434640316897796),(1180,20079520532996),(1181,50691241),(1182,66952887),(1184,8952248669618234),(1185,1016519721563463126084),(1187,1587452352362197524),(1188,6838365632402564),(1189,4439367835568378503),(1190,34022746337),(1191,59091616),(1193,61954212),(1206,34016178384),(1217,46226083),(1222,34276208813),(1228,53818516),(1229,10068167183053329),(1230,4185825808144715817),(1231,2003119425784651268),(1234,10106652781723153),(1235,31333140553),(1237,2093475991198667276),(1241,31328406153),(1242,17349448419532),(1243,8601641915870372),(1245,739295614445572338193),(1246,14183645102673),(1247,15420595675727),(1248,14044990863981),(1249,34291142295),(1250,50672276),(1251,2143357926889411858969),(1253,33874049089),(1254,59091651),(1255,17344739760237),(1256,27960320045),(1257,66443419),(1260,5046604515971968017),(1261,30112564790),(1262,23933772845),(1281,17349176821393),(1292,1059843060325487896240260),(1330,17415879103675),(1332,7048438648984080),(1339,2143865151686605611144),(1340,2996169743513440806),(1347,1750392832935080982),(1354,28491950096),(1360,14183645126737),(1368,2328115997146575047184),(1370,15420849431117),(1371,22279223282185),(1373,30249680045),(1374,59093151),(1380,10492441101620746),(1386,16865848279194),(1387,6415121025106489),(1396,25952346257),(1397,17557474341537),(1402,30255718605),(1405,24202295128593),(1416,30255718093),(1429,2346562741221358864920),(1432,8952244106215448),(1436,26676589251076),(1437,34291943071),(1442,17475986571806),(1443,38401764895),(1447,59093185),(1449,66447508),(1452,16448426692230),(1453,34279887505),(1455,17479207797302),(1457,16448426692233),(1460,8213379964543113),(1472,8174060574102564),(1478,17484853329950),(1482,34291968225),(1483,8989225404431522),(1484,34291969214),(1488,66976439),(1493,11440145759998980),(1496,66447515),(1498,25952349869),(1503,15691842407049),(1526,7442766772962079761),(1530,59064474),(1531,34011449019),(1533,47394352671),(1534,3085761198471752987665),(1535,5638853448966669),(1536,28507736741),(1537,4602343361617167522),(1538,66443412),(1541,34011454125),(1546,34013024916),(1556,3092013497195602152516),(1558,17418840562348),(1566,4583551327031819807),(1569,14595962014368),(1585,32677140652),(1598,2328115997152212191802),(1601,59093200),(1602,8878989144768023),(1605,16241439037969),(1608,153353),(1662,20493317462059),(1667,32808217284),(1668,20493313791498),(1670,34276204704),(1672,5922471102452356),(1676,20285677914628),(1678,66447520),(1682,16243745966225),(1683,53821594),(1684,19662509981209),(1685,13213498393104),(1687,16455825725612),(1693,8882776784849044),(1694,8176060850326692),(1696,30256763537),(1706,31186573993),(1708,2236333553466789681826),(1712,59085457),(1714,3500680253165605508),(1716,32140284584),(1718,17474107523600),(1720,15421656838740),(1721,5922058382938758),(1723,20218434833935),(1724,9859944751049745),(1727,6556962062936210),(1731,2272847610314550177806),(1732,1996074744839839223940),(1735,4263160532183048),(1736,9434159951912461),(1738,7516303142908367898),(1739,34140111418),(1741,7083486392946823),(1742,4402421487757457456),(1743,16929735394966),(1744,8918857743186085),(1749,16317842282664),(1750,16243344595003),(1753,65633467),(1755,66944187),(1756,130747),(1760,66437845),(1763,1921998405724320063501),(1764,8989431160199842),(1767,285798432680011037745097745),(1769,48318100),(1770,2069391371005626440216),(1771,34275423898),(1772,66945723),(1773,4295322396969738382),(1775,7048441742037636),(1776,3807524265697766960),(1777,16315023723157),(1779,50672264),(1781,31863167139),(1783,1206513730503194565162001),(1784,50669713),(1786,7296518382493316),(1787,1206513730503195102030865),(1790,1206513730503195504684049),(1795,16383207117969),(1802,34291964124),(1804,160001680983323423639778745396241),(1807,16383071558791),(1810,17350255041236),(1812,34288008375),(1817,17350253717676),(1819,5921439236297348),(1821,14937676148402),(1823,33885114060),(1825,31726066345),(1827,4184979313552273937),(1829,14936870577318),(1832,31327604873),(1836,4829407945452687876),(1839,739186787666307326478),(1841,34291962536),(1844,30249676976),(1847,17414535352517),(1856,2143357926889411858961),(1858,7895689151455887),(1860,2182738192483231761),(1862,4205392174315573398),(1865,61179560),(1866,2051487103507484191878),(1867,2183831177381321289),(1873,2337664474165199592098),(1876,8918856801299117),(1899,2310120247737570400922),(1901,2199348791139014054414),(1906,16317309628629),(1908,6203462870114831),(1912,4205497314038876296),(1919,14311925762056),(1925,17349179200172),(1933,3753900386864370218),(1944,34290130107),(1964,16796599294612),(1967,2143575159334322085929),(1968,16317849112744),(1969,8988400770710690),(1970,1749476389053805076),(1974,6203463698489870),(1997,34022738637),(2001,970293083384113794052),(2023,66439877),(2029,8989433856361634),(2031,25543126158),(2057,57775764),(2071,15902035250318),(2075,978832084474884268047),(2081,2143575159334315774473),(2103,61947949),(2107,7516303142908893722),(2109,17557488238257),(2119,66976492),(2133,4602378477791957157),(2134,31870799048),(2137,16042291978889),(2139,30256766665),(2146,17486887374030),(2148,5174431337616544794),(2150,10351222039006729),(2152,17347417013800),(2153,9293627406424585),(2155,20217226874383),(2156,20493045356047),(2157,8950047224135720),(2159,6203733590430247),(2170,10351223251423271),(2172,1921997983236976035849),(2178,34291178679),(2179,738988346639628114956),(2180,2346201817042747686455),(2183,81941),(2184,20218434833929),(2186,34288008315),(2198,30254860821),(2199,15146256009364),(2208,16791205077037),(2234,34291178707),(2235,1425851497592925201),(2240,17557082196168),(2246,8918513877615778),(2248,26678876468268),(2249,14253043859855876),(2257,66418324),(2259,59091601),(2265,45437604),(2266,11971017158466116),(2267,66699456),(2273,14319200804929),(2301,66450645),(2302,16455287541928),(2304,8706509853774489),(2306,4566173758381447842),(2307,15491464773785),(2308,4566173758384342178),(2309,65631907),(2311,59087561),(2313,16383207117454),(2314,34006988442),(2315,17475179692568),(2316,213845),(2317,13353362459780),(2318,4602484373706075810),(2319,4151347050741056666),(2320,2347050046295766572186),(2321,66450676),(2322,15489719176334),(2323,22967089928777),(2324,8988400374095521),(2325,4150361199649049736),(2326,20075359783428),(2327,2237519157361923594),(2328,8880231463292992),(2329,10103418794548232),(2330,211743),(2331,147217),(2332,10351220562611727),(2333,22280833894933),(2334,203557),(2335,26486067365),(2336,34157424737),(2337,11440149518095364),(2338,9436912354597380),(2341,17484855964200),(2342,32805857940),(2343,13700725567154),(2344,7753915220167812),(2345,201523),(2346,66447547),(2347,153357),(2348,8670640303840903),(2349,199467),(2350,28506688165),(2351,1587239527471389704),(2352,27432946341),(2353,33604335282),(2354,34291969262),(2356,34150109224),(2357,7588217796536591382),(2358,8918857607128251),(2359,8354875116201114),(2360,129749),(2361,199463),(2362,59091664),(2363,17349177596067),(2364,57775776),(2365,9432784883685892),(2367,32139233448),(2368,98969),(2369,20493045356042),(2372,15829951401609),(2373,33885114028),(2375,26671762928684),(2376,8881879388569654),(2377,1913118077396995599),(2379,34021172956),(2380,16042292241063),(2382,10981861083336728),(2383,57767577),(2384,31870771879),(2385,34022742221),(2386,25950240921),(2387,17347414388766),(2388,9856648229432337),(2389,15829951401615),(2390,33999107220),(2391,33999107225),(2392,5590769657777778198),(2393,50689705),(2395,8989020060222626),(2396,211791),(2397,4184979313560662545),(2398,144145),(2399,17414535350916),(2400,49903267),(2401,9857679023157780),(2402,32797451427),(2403,5912387943879447048),(2405,16383207118025),(2406,8918925657080994),(2408,14818675486108680),(2409,19662099985433),(2410,8954177932292666),(2411,16042560671909),(2412,30252831392),(2413,8174200027107852),(2414,8670227180917398),(2417,7367300252774537),(2418,16247379041997),(2419,128660),(2422,19662106279450),(2424,8881876167344158),(2425,30256767177),(2426,34016174281),(2427,34291965118),(2428,10281058111080964),(2429,17488609853976),(2430,59089056),(2431,17350254254764),(2432,34016174240),(2433,16383207119558),(2434,8954169056608798),(2435,66404506),(2437,8706511870202504),(2438,33866957352),(2439,53835412),(2440,19670831480345),(2441,24262142864398),(2442,57750549),(2443,57685525),(2445,17557482732704),(2446,66431689),(2447,5911824443227778568),(2448,34016170656),(2449,17338546045470),(2450,7047339814490758),(2452,1206513730503195102030862),(2453,16315023723140),(2454,16247378249867),(2456,7047339143139972),(2457,13217934114860),(2458,4602202692574348450),(2463,109243),(2464,17349178923176),(2465,16317982808109),(2467,8178677567555720),(2472,4902736167321215502),(2473,7327705999880721),(2475,8176060850326664),(2477,9856649445257748),(2483,7047339142091398),(2484,4185542263514092049),(2485,8701967509033095),(2487,16247378249876),(2488,20486200251919),(2489,10770754985813525),(2491,8952248132747318),(2492,14321487285439),(2494,8213862748890262),(2495,812721562863855217672),(2496,10878109904407),(2497,7426197619424145464),(2498,8169929207717385),(2499,30252810385),(2502,17488607769104),(2503,8952243032473616),(2504,11759150178277902),(2505,17419639823021),(2506,34022726317),(2507,34010913444),(2508,25953919121),(2509,29569924756),(2510,27555077259),(2512,57750661),(2513,8987851014896802),(2514,7226632557372040),(2515,6836920374337156),(2516,4602061611485199522),(2518,58031291),(2519,2338025255404732766882),(2520,57767584),(2521,34279881915),(2522,24876505749),(2523,19662099984910),(2525,57770655),(2526,17487962428086),(2527,17345793802845),(2528,17336666997264),(2529,31990026887),(2530,16383072345223),(2531,7330454775552549),(2532,11291485035020),(2533,34018282664),(2535,29577015987),(2536,16036109831814),(2537,15968447264307),(2539,33873248832),(2540,2002345645007969798),(2541,25953917609),(2542,8213655246444741),(2544,4602589652758660258),(2546,25952346271),(2547,59081375),(2548,12736898866825),(2549,3752846776486359593),(2550,5851883828957705),(2551,5638853451076135),(2552,7046786156089872),(2554,3840325154773508),(2555,6556816276487711),(2556,64320160),(2557,25816025152),(2558,8952243033534480),(2559,17349179200204),(2560,13689750181400079),(2561,31729223840),(2563,59091649),(2564,785159744526801973777),(2565,64073941),(2566,66404511),(2567,66976469),(2569,4566454200288515226),(2571,11759150042456590),(2572,48581280),(2573,22053673485),(2574,6520674013221508),(2575,1840989839199308804),(2576,41998893),(2577,3842321375579657),(2578,4758338403678032390),(2582,1587346799245663240)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31596,get4 s31596 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31596 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc418b0558189064d46a2cd9621001c19200181993b5c1da0308ed560dc3ce9c34ff73fd972560cc35a97388723f54107016810560bc832714580735d98050c2c0b6a0e813a0c2888d609d5d20f2a831608c3d20d6581f731a36d606dd82080899116bd81a76081e6769455716b85553abceae9fe9589606c1ee07e9ee5604c1fa7a7580f39f869660257ff09a832a05244bf12f848a89140c303081d95fec872179516745995f5003e4b600357f35fc9e9612da3795fcc4be12e9e69128c4a277d84be87544a312984a27a557ef2468ab95f9cd42352a2455f8c91a23857df0bb8279472c55e472526f25a89f9062c05a0788189472c06e49b418b6bb91ca062570725d97055e7c5d62db579b8fd98015d4c95e930553f25d953d29fca8a29f574b34b859e5df573fa0090e60fb570f01ca48622d5707354850296b4a7f29c8a7d54fc2362b14a7f29f953d5bec15672c56f7151863d567cc2270a537f4df999629a99ad565ca6a55652ef4bb959e03d95954bbc0ee4bb54375bd94365c156ef5be970e22a96ed5cec3368644cb732d8cd2384569703c8b8e46c90c25a551d331491fa43491d25fe5737a10a12d15dc576835572f7f2a1ba157a2955bfcde637a994d5b2e1de7fb855e8af51d738b91d55b0d7fe7c8569b3629de55a5e63e0c8569379181e281555f374b985291349532548d9d57bd5ee22a95f1572cdf69028d9a9a3528b03c80f6572428301e828126bd32e26b4f1f3588f1d46ec8424a24a4733d8a45276c9ca46e404300c8041145c5162764f9f2468f9d207c01a2074a233d18a210a0cd0a0a05377293937559fd85a39f55eb035a085578cf729364a5b1f2a8111b0ca5a1b055df36192e1456deda77481ee45655db06aa20d573d00259a4ef320e9139234cef223455b340099e156bd00256344df66884de67055735998706632463318c81214ebc89e22893ad44ed13a5cb551f1f498d1545ca869a954ff03b871a0c054fb28b801953de4de38454d703d8011531c01a9d3549f37793a5521c1e27f254838eda1d2120a24151fc9aa2ae546b2a4a605519c4268d9546330785b228089fe2a9a4b9145c4020ff8515516cd1694c54574069589514ce066ac544317f860e53d543722a96e950bcc363d49f363e98fa237c9fb69f054173078a9297253ef40b97114fad01a67f53df9328df695b53db16b8121479ce4a00691e54f5c6160484a578918e7a89241bb29581b9147d02e40697150b5c51e0b58525475ca4a9c8449f1278b3a57a509f6ed8abd250cbce2fd8fa1084ca862e380f206a86c23988a8623ca82e47591de46c909e2508e8e08453d3399a30d4f3cbd22fd89f54f2c1fa83e53bf40597094ebca3a006539330983b232053734dc99b640299b14dcd9b24dc8ff266e53734dc8b56650537340999b14b8d2e25f353471209e0d06ecb8e03e81b9201c8064d1855a9e353474d1a1d13c7cfca3a88f1d4d8defe75d82ee7e5535f3d787994d6e3067e8856689b53531368d5e9555347201854e867532f22788a228a8019155c556048532b4e9a60d3c9cc123c9531f312a0ed401e2824019ff2154a2c1401c57e1539f8d3fecffa7169aa21599c013fecffa705857e6a64ffb154854e6ae45573fe85564c78552401531f155a2ba15f9f85155c58216185567dc53172b3a8254c4ca6a22a89d1289ca262db46ef2d28b461bb530b26687f94c0c5f608181ee38d52ff852a13a24aa141013c04e45352ef03c967d4b8cd825e852df3fc94e94b5da4e2f5cbfe2f5a7254b4ca8a29c94d54afd0165f552af4ab97c23ffa61a00297d14abe496002a61a40297c54aac7521d381494a8d5f60afa6251f1e7ee5ab87c65b0528b32b95ae1c6870257e50cf8c6a59a911493f2e391b243090ce24f51bb340807222d4caf32b95b656b95c132bccae5d287165e34caf1c195ae5d64c8b34b859e5df89e6322421f2d9821e0898bf26934c8b167a4ba91f84f6263421f2d98cae0898bf22f2822a08791ba2b39b12322525315785666e84caf089822a2d992526de460732b8605111c49a11152532d9925208a8bea2f289f608789820898c7a4a29a166dd892e26f992640b99914a2cb66494822a2fa8bca27d821e260822631e863a18d9a166dd892e26f942e5e6981a664937a28a85daa109b4a6e1849a4459b7d494c22669f523b30d89fd111c05a111425f09782e548ce50271b522734884f63684b6f006a74639349276b889262db8b7a596521b4059659485de8a78a8782797513b3d88f66479a751347cd1e78450fb157a6669fd50eb402994942fd0225c741430098141422c1e27844d1f347a245410e7a68d64faf1688f9715281210bdc2f63864e5f791849a8c34d1f12ca16133ad7ee00649232488f967504ccf0c68149327cd1e9ee4ae37529d5e3cb9cd52b4cf8a7554a532fa8ace2f2980292e895e27f492326f8ccd212cd0e49c47b3684a32644b46d72fba2e910dc436048465f2b8865e14f443310c8121) (ReplayFast.packedGroup 6 0xd6887a5e29a5a6a58dbe0569aa2295859e171863e21a8d2e10e808e00b8022007974a0ff9bce973925291181da1a08ede28292c29048a8e34f8dae4a98fba497925a495910645c85421e0a226797922a8d652c3048847a0609b5658d8e6203b9e9517cc5f221b9a91494c3ae0d6438f44c838d487e56e601451f20485e511ec51e11e404b96e82e601290cd44cce6e3a5a3150e3ce728ef40b73eb80b618980b6188838e1719132461e5ee613513302d86228db50fb3a28e6e8f246df01892526ad438f17c80b618581221888a568db883a6138f529328b5a3c4838e1bd83e630f8fa234986de2ec89de2798a3a9008ac12ecce16373909d1b7cbb285640b702d86de21a4fc38759fe6157a2b5347e1ca8aa855e7f6486b6aca4d11b7c6de3eb482f2148dae25ea6f91bde8367c846df02d92be02d9a6a728861a0e381211b6d02290b451f3ff9ad911ee71e55f447711da21a86fa30d02dc0b616880b63e5430f38093dd02dc47a02d902661593e902dc30e02d447b02d98520c3c5c697ba36d02dca560c780b66c6a03e6c5a03a688847a1209da681aa07a36b88528db897a9be982e0c387590c7c6f6409902e5f0420b3f0902e40097c902dc0b6663831e082438f4e88e6e5b2431f406902640b981e67f40b717c831e295863e08285f24eb8d160e3851e85986da02d81ea39b9fed1b6cd1685990f9147c7c217d94f21bf886a461a46a406902e60784166dc982e20e9912630968e147438f406902e40095824b093de561420b17c820a347984a0c7d86e34799920c683e620b8759082c5f22958d16082831e689a24e8779fee859847a07a80b68e0a1320c69b050c7ca5608281de18f8d1617c8e6e44ca16643e80b70779a7e73e9cf60c786de2d9a12602da83a0c386da0e380260b95133422913211f81e27cf5133295908a3529a1615185f278a990236f9132460921e54d8a0a38c8fb28db55370778abe6558e0a06a841620e96d9487c1de4058ffe4978a0a06a8abe382841620e96e143ed53e25d89de665508b4229f59082ca5634593ae487820a877a2be43e9fed082ca564eb8d16487861e0488e6e4e8820a682521f18f92b654b901648793de54d5b4b812a03a1579ee56c1c97697157f35fca30e8bc84c279144a3128a19679184b28c35af76c19dd9685daf668554871309b0621e948681a569316b96916d1cb629b55b332049aa16c9c1e680b46438ac86427f85b133d4a7296c1df22078a02d6bddaf66bedfe2078a0756bdc1fe07c9ee507bc1ee81b529702d9295397ce5e123848a7a544876bd848a1219e696bdde46124a2f16b8c0a60415ab320492ad126c49a8385a97893a3821249e9d6a4c876838a7de8425a631e18fa5696df5a7f28492760599728e8ac158fd9967d6563758f8ffe58d47872f48785682c23a698598f347984b08b99915e2e2068a5849278a449b84a849a77652bf61b887a6644fc386d9789374cdd23588fc2393526f890a376125a3b53f6cac29e28ac53a0e1a24af97c9295c55629585b26b89ab1295da5a155862a696855618885b23a09aa26968556186881204899524ab8fda6129a0a29584966a44fdb6a58fda3c492253a0da5a15593a6603a60e602887621e8e824ab986e49b998d6b8cd5e4895abf348a3f96aede2a7a6856e760526f53c88860c4986e53c814a25d926d6acc5c26a55aa36a8a4826808fe667f5aa33fc90224029a056a6dbda72d86b67245a976a2a3c6395a3c96a4e37e39ea3796a2ce6239ea3d169fe7d68dd5a6b53c887a698e0e2776847e8355a2b68a9022402958168ae78255f598f155953e036a4fe68a4e836638e8235486229e55a5b8dba11e613d85661393ea65d584f409984d31aca8631a54f369694f288c5a5b696847e9f6a1b9696ddf611e9e6968ada26395a1da892847e7a65a27893a1de11f9e9d3a0ce828ee8e7a8ed4e833a08e8a8f1598f663a3be395a3b9663ce6e3a0a3d161bd86e663a37a11ea1d5688e03a11fa03d685de9276081ea76959036409e9d682e3c666ee2b615b9fe566dd9b68ea89367a359b724a892e7a559b361a999607aa07a120a039665df3e1209fe5664e0d6838848284a598f663986d12ac4aa8759df6130a1b912ad99212a84ae7a559938de84b279a45638aaa1ca158a3a1663c496120a1b965fcbce80959531a2887a0d658d37a5a70a81e4d1f34798d2120849a77d5943125849a79a590378a903676958d38759e9611fa24562de3aa7a3849a88f586f891a16212ba2314a9e39e88e849a7a245b316c92a5164e3ba87485927f8586b7d681ea80f58678bc888212585d6886570f272970d618c87283f56935a49f99617e2f288686b68b9581b60e9819129c5de49d44771298476123a1d5129e162129a245616d5324029535615d02e9eb58539eb9976613d00a65e584b348a4fd611c3ca08f43970b48395610d8460799841611dfe61239f59610e07a123a03d60fcfea671583b08181fa7f852930219a21066d292)) (q (ReplayFast.packedGroup 6 0x60ba4ca0c7981e2ce84a202e9d29072cf522d580222958dc617581363f480da0c78f165b184a105ec24a760404b05e802201281ca18a85ba46141cb8db862a012ca56008817a13484fa3eb8d2e60b804a02d81c913ee36e134d8263eb41cb3eb843a007a7a2072417b00885c20088a5605e8fae34b8dc604da36d012c626012449b1269d81129c066291404b0128fae00884da072417b00885d69cc413735a8402392979d012c04a0088d6a2958e4a17584f9012cfae8db802213495d1008c17a613804a3d4813605e802229584a6144851e18f831e3929cc61738e0a2af84fe66c9481147ca56008804a05e81363d484a6144981e663831d144cdc6167a15643c413705e984e129804a3d4817a0088a563928e4218985ce172861613f8fd204d81222ce8b5a3c58f0a347851214793a2685986a141972e21586ba2a2988d147c01a2af8ac2279a412262840614193ba5cb86b24ed451329581363478dc6345850a2db972e215941a4089411140cc3e0cf8c0113fc4fe4089a5513fd52e409957d129c02201284a629544fb04d8fad129ce4a0068e42371882e3eb425f5848716623417b0128a560088b562048e4a390813605e8622186891e4af9ab105eca56008804a2048e4a390813649d850104dcdc60ff8d2e2db404b012a36e09784a6008404b8db89820978a0a04d84fa223804a05e823213f417b0978136109898211e82d68db825e282813613e80222958d2e012884211c812249989b22798602886a0568bc9f9a89aa30e8c183f2351815602a817a91c8f362258cf6440910a465903a45a88be1cd872e09c985e19fa0a904de36e097898269e804b28289826a8a36e0978a560088dc63458d521448746393a15a2208136047897a2558976203851e28b8bea2508f1e0124a0b260a36e5a4984611e49838db862209745e38ed9e9224ca3a513fc4fe3a58e8a8c344ff8c28e8e8ed44bf4de937d126de2a1579df511ddf5a7f99d822759fdd0e3e2b6157a1d5097ca560089ad2934849a11da36e6098a560089ad2934849a11d825e021a36e11e92328db80226109f9a178898221c838d126e36e18aa4d28db9ad211e849a16792bd126c12217384be5d2a5b6126887a13f9942422a03d13fde96078a07912fd86e58f887aa0d42d712f82d613f4983619a30d254c5527f848a330ea25d20bcd2e0ff90cd179c33a306451f22788a253e44bf12f9ee5140d2ae214847513fe05607aa30912fdf9a07d9fe1121c68e1a296a50e4c0329b3438f6c9a0fd0b5c202079a0750a0c2820b5a30a60e9e910b5c1fe0809e450a0df9a60e9d81097ce5e0a0a21902dd84e9328f123c28d2e0ff8df62f1402300880b6072c38e0e440b707280b629585022148dae728896a0979cc638893ce9a0425f07280b6140907e0438a5602180228db85ea6099c6e0c2a54a0c483de20b41cb008825e14781ca008825e0e48282613831e3d48c3e0b543938c58e628c3425f07280228db825e0a0a6ae934438f39c8e8e8f2428339784bd097e36e8868e5e93485e66188525072c02202d81ca09782820e48d3e295885236b9cc671f8aaa0e3439302d8022072825e12182820ff8a56613831e3d484fe388a4560e48a9e006830e0488e728af85527fb44872958d2e0ff8472121885236b9d267319c7e7b1984e21ca7490a0c25e07281de0088a5602d8d2e0ffa21a89aa3167919f9a056828211c8b2a8888546443906a6b8891a8568cc2355a4ca78542837498e6d097c0b6008a36e60981cb00881ca14781ca3ec80b62a384fe11c80222958d2e0ff984e3d4a4ca3888f0a0a08e722f1a2be7fba3820978db60568552219913d0e4e4ca3c28b5a2ce8f520ff932e260a4125e64283886a26a8c59e46352a22236f91322f191128c28df24608abe2828e31072c47a0728e72097d8127fb424b1549e29072c0b6008847a2a385ea0a084fe8db888222383926a884722958d2e0ff9c5a715a21a89aa3167919f9a0fc80a6056a2220168b2a4438746151825e37c89e68c18896412824a0728cca3378bc5072c3fe0728d9a3b7967d072c3fe2b081ca074842a014425f1519aa28db86066318e162afa77a3738dca07483c230f89520978c012a3c02229580b634b83fe7498a8e39bdcc67b188126134a8f934a36e11e84862a3a36e5fea0fd12fc4be7844d3f13f95d12ecdf067f78ae67fc44871219e1288c84b68864a8f17988725b042836069e467e681fe8c24023008862a0a045f359896590a0c0220a0822a4cb8a5602d8d2e0ffa36e1719ec50a0c0b6008862a4eb8a565d2859e34b83fe8db984e60b89f23dea4ca1898b3a2d6a1563c2843a91f831e7318df226a8026023898a62d866e2ad85f21a3875a0ba90fa8f0a0c20a0a35517cda9639b926d008c0b600884f61888a565d2859e34b83fe8db984e97b8f5293285c62ce8b5a3c28f124eb921e90489aa5e68bb253b95428ed8e628ef402329580b6167974a34b83fe10e863e00b808e21a85f21719ec6) (ReplayFast.packedGroup 6 0xca83d23098c7e32083765ff8b3a25b83625a095a252e87361348db21829e967948f8221b9ed63f48bfe56a43631d383d23098c8231f896e2da97fe0dd8c0a1bf83621b9861a1c7ca963b446e7082a6fe1b9441b10695291b9d69a63d436358287de0d8441b557954a341901d0d8d5c252a860a4aa820a36b900e589432b55f965a67a97c264390fa5c442ff402832a1d49be21a29a4a18d829209b930624583ca1d386fe22283623099ac25018a12320841a28fa74e204823e1f580d61b9871e0bf90c646d8a8e3fc81ba66a436344c832b319874e1d4832a29d83d23098c7e32083765ff900a25b95de629975e47695fd0cacc661d4874e0ca900a5c594be5a195a60f48c2631f8c825ff80ee1828d8625b8f850cacf0231987521d38c0a1bf82ca0ca900a2dd87523198f020b2832a4028ff609b836269383321bf8b924a387c2446c61a2224ff71d48c663c082ca0ca874e30286fe402835a2ddc3d2644958267b90fa5f143631d48c663c082ca0ca874e0d897c65398c2631f8c820dd97fe25b95de95d97a10d8c7523198f020b2832a30286fe3618b760d899ed2ddc74e3098c7e32083765ff896e6219c8e558938e553436342290fa560432b1d3836209b900a59794ae57196520ca83d23098c820dd8d862b28b762a48a3e58a9b9e59143631f5874e402965e52b95c60f48c2631f8c820dd97fe1828d860d88b3a25b962a2ff8fd203d8ff5319c7523028c66408911a44cc6360f29a1a6a8511b9df8c6624984c60759a2a30a968e9914c2b91a92122a28c2943ec7de05150f34a0990d422d90e4029911403cd8a7ab8ff721b9e513fad11a4314fbb96a990d3ddca6a66745f31b685f13dccff252c45b739f868e16d432b0f494ae58e96660ca929e58a9d125944f1f4b794e139bd4c23fc94b9302c7f69d6a79e1e24af32de8af129dce5e62f47ef0af8c0a29d87ed397c1d6948474760f99c11b9c6e61d14e333ff9689050c03605046131fd8611370c60a9a84dab982900e3fd4d572d6a4c934fc40696241d740581d5322cc6696a8c8a6464d07534a7e1330cffe5af4c8b3fa991d286cc122864a232908a21083ca4a083470b1519441097c70a09748bf29088bd144c71a1444c6b0778c69140cada1404c1b01696f92eec4d64a446c715b86c52dbcc8a60041d740898c9071c1d600681c52afcf721e54aab3829c852a7e0ba8cc8ae68d047f31fc927a0064a8f5ef92e296397a129bd68e62f480b3ca8945083c60206081aa266820e202908e2ee97d9295d0265624a471f28d05288c8aa2dc88f257c48bf22a8c1222f4a0b93285ca5cc4983209a76525ec99a23c8a4247d91be273405f01797dd25cc336474495724f90d5247d5ce58548bf23c928520bd02620b486b03c8a6d20bd00a3fc99891f5c7d65998fe659a480f64e8ff264c47f320c9139185c6164028fe6661461718599891f3ce4a06444ab1f384a91f5d00a3fc966d1d2d58e3f995891d1d71e1cdcfe65c8471f4028ff267946e73fc900a5c9463f585900a58646173fc998117bc6e627d439702fa4490e4d33691b85e1066db3e6b281990d7c33a0e4803e0d743930ce835e0e4801e00e80b20e545e32998dc1169ca7a2a19925147cc160cd8a81144c2ea1c7870e624436f32c836d13eddd64f29f1d12ac4aa88498990e1c336288838512ac7f212a44d35ba80f252e44ab1f596a1128cec24dc44173308cc63dd42cf29e8dea0b3430b07d8202759424b07f9ee1086c71e32b420b08280ee03d9625082d54a03e94a9072d28a5e9410f0439ef607fa089043c1f2078a01102dc0b67df81f27b740b707881fe813404b2468da9008c02201285be008804a08281ca17485da02d918610540b7043820a008804a02d81cb17480c6072888208681623eb420b008804a176820a60b824a8db420b295804a0088fae34b85d2092810e100a556332913a105804a0088fae0438a5634b80c69e8a5563328402174913a121824a04397f2082424b0928022012810e176840229585d23eb8d2e6a8982e44e8cca955424b008804a1748fae1218881072c5d2222413766d85e1043c02201285d21768136008804a1749275012c04a008810e17085ba04dd1868db404b008810e170804a295974a18681220928135012c1ca043862200885c24eb85ba092804a1008a5621a9a2a6a89af67b1887a34b84a9072cb56043862200885c2092804a21a847a63494863989e9d04dcfc239896c9043c10e613804a04384fe5a484a202dc022295a36e0728d2e40f8df604d80b5043c4a201280220439aa2144881202e88822229ae61349831043c0221288b56012847a5a484d23eb82d602e8a5634b808617b9bbe0c2843a20089720438e0a13e9d29134c0ba17596b23eb88821d29291128c02213484a2144c04a5a49a29128c022134804a128804a2d5969211e44fb2fa909d134c4d63eb424b0928a561698021128d69213f424b00884da1388fad072cc5e0088b563d4938607286d6))) (q (q (ReplayFast.packedGroup 6 0x9284957006a435249c01a3db48c30068ea9227c01a90f489b006a411222c01a902487f0068ce5014c01a014481732fa4ed164c81616441d700681d5205c81616385967d2486710886f1218dbaa597482b863858a7e2481787f858a803479724c84451e4c4c6422478f55a878e2978a66556478f55a95562a299ad1dee2767e0857e8ad471f3daa415128cbd604843e30ff93063e5429b0afa76e1d290d6219a5a104ccc260eca73500fc58a861402f00697ea0d6829a90d401b0068cd63378ce23328cba4e68bc5006c01a406801a00f9395006c03e04c942203e801a301803e3358cba1e5401b04c803e00b92ce006942203e81223378cba3bd8cd6387944e060939e808402f21f8c05006cc060068a1204c803e4b3942203e81225228c0600b8cd632e8e1220a939e513818216c991610e8f2a13b9fd504cc71e1de900a03e81223798cd632e803e3848c06006889a33284a22a881320f88d9e4bf943d128cc0620a84a203e81224b281823e09fe91dec71e2d4941d1c7c77a1e3871e40294491c7c71e301478f301803e3358cba1e4878e03e879738488291e3c78e51247931e4941d1dec77a402941d1deccba00f89b23358e0e3378ef603e81224e0a3d61e98cba00f89b23358e0e301887e03e81223378cba00f8ef600ba02216c818210ea5664ac44a312894491d4c33a0ec97e91c7c01a3378ce22278cba47994691bdcc2285b403f1bd8cca3388cde32e8cd62f1801a308a16e00b889e00f8a1209a813e1c7875251a8a92392877a50f92ca54592f91decff240994291d4d44a40993fd1c7c01a3358cba03e83d297e8a9238593a65fa46f70068cd63378ce23328cba26c8bc6308a16e3678a1209a871e1bd80fa0f48e164ca471f3328ce23378cba3358bc60068c2285b826a00b803e284813e33a889a409900250f92ca4f992fa51c949a29a88aa03c96767a39326217895669446f700b803e04f889a507940e4fd92ea4ae8d8222a8a6119ac92a7ab4637218802118bd8e263588aa636461b070823d0e9c33a0e9a55d184cc2e75445b72ae92d915cd5ea7af877a77f451b1539efa2b99f79145c57e159a09a2b9a26d109df2e7db84ae7e0441b8cba0b62b9a33d0dedf1a7c885727c44147a0da7921bd40fb051863603e95d10d8cbce93c41c307094c50cbcf6219a432b31a8a7e5659545051c71e051420b4d29141051c61203e976a0d881ca08283c217c82be186a4e22498c5211e8c3e0cb837a03e8842205832a18ba7b61098aaa4c187c21d48ede3ba9c8637d8146680990e51e99ea66fa6223c18f461e585164d28aca30490e241c845e67584de23b851a26596d29bc41473ff81450cac5f2072847a934870e10683290cbc71e0cb836218481c90cbc71e0d8837a18680fa11ea4e208283c240885f224992820af83365da987a3bfa6ee0cb91421c5a4d2435928e10985b50cbc32e0cd928121bcd025c3441b03a8419205ccc262f47ef30b9d451e5e59a9d7475394b936d1d2e4669db473b0ad99c1186c71e186473706a91d51c7c3d2082469b3ff99c9186c3626a8461303e861a9f245b709b915e9588699137cc525ce91410dec0fa184436303e93190d3e71a1d2420b18682090c0ca86370420b03e888d075cf6a0d3879503ec36203e83aea0681d5051c14664740fb1d380f9072ce325c6414759a99c613798cd03ec7361d481d616d80fa05183d24a7914e9808ba225b97fe7378db239b92ee7ad96ee3fc9435051c0fa1cd971a1cd8e3203ec5b61cd875207580fa05183d24a7914e9808ba225b97fe082861a072871e57041cb3b48ff2072420b0759cde0c0820a1868ed10c0cd863fc9c8e5959d0258b41471cda4d21d4873603e8c0a168873a07586fe0de9a0259687e60afa62203b814643599ea43083022da8b090dec7521cd80fa30285a21ce83360de85f11cec5b61bfa4d2106d0223ff966a1fb99c503ec7361d481d620583d24a7914e980873a54a8ba225b97fe7378f1e1068f1e3418f723fc956655480fa407441b0828419205c73611e45b70758e0a1ce887a16d473b4b581d51cdcb5607545a36cb90f1137d7f657d44d33228fb90e0c2be29383828bb90ba2c583010dec73a61e832f0af9af20cb83790bfd02258241d7075a7ce07583ae6a8881644641d71ce82fe1cd84d20bf84de075a80e62f44df0bfa80e134a54e3028752134886e9c082fe1bf85a267f991a5629eca5a3826e435a46a430921295495f613745a33028752134886e9c082fe1bf888a5a390d64308a7655fa55266788c21fa861a1684a775a38b863038c2a9e0488b131990d21bd21a59944d30bf84d21cdc2b26f844d30bfa80e39782fea039022978874e40884d2302900a0b0958270c99111b9c2b20d644d31d49022402965d0bfc2fe0d8c6369da9be10bfc2fe319874e1d48c0a1bf84d20d897ce5c7991a56299f243e9665134c74e30286fe54298be57e98ba61f975a5ab81461f095750d8c2fe31987521d38c0a1bfa702) (ReplayFast.packedGroup 6 0x3eb80fa15f85661cb82fe89fa20235287291cbc57e159a2651cac0fa2ec88421ada19a442916a1ca872e3198f2a1a59005467d35a1539f79460d1827e2501f7e0901e7f951837ec854e7fb515f3479f761569f41453c87a3eb49538ac89528c2513f03e874e10e513b5b2882b20a85661569f5544cde021569e39446d7c61e9977143ec14603e4d3f34f9fc943cc93624ba001437e37e15b9fc9433dece7a5856a78e4e3724d8e368e24267099866d428d2d25eb8a7a53741d324481d228b509334b908f1638439422dcd61259bf141fe37e125a249163c08e0d640d32d28b422b680d1158c58e15850738f19e9a130a37d417e00e159a2dd416c35a6938082255505334b808e10e500f4039f82165a2e1403c56a159a0153f0e29e8de85667f4403f3f0803e159900d40fe1767db858a8a5500f1569f4d3c8c0fa16285665c0494336c8dce2508d269a1469f4178f221a74c2f403857e1598c2e3cda265403d00e7e5854e7db500f4038f36407c54e7ea500f3cd9f8134fdf6e1569f3932bcf068564c4b9908dad00fc03e7e0458f163856a156a1ed163e17e163a2cd2bdc71a4144ad321780210c7d2ae0c749d3290930900bc3c600b497b01fa459101c4063a9887d1bdc956300469f31289790e1c7e60e1457734f869d144c0f23e7421b08691ba32b851258540d303480510c2c92a24d9e321569df9092dbf26fd8f8a6f642072fb8bea1bd8ad273f4143909814226b41f708189920c281f6767420709282050aac2aa0a480510dec9d20de857e15d49d30dea0fe162a0d1005e4b641686521958016328853d201c9e67e8470b36f815e150430b0c2930226446f77539d4a300430b4c0830917bcd263979f9a7ec854a39886967ea8e021a38c650e5cc1e24681de0ba899e2a4951617b80b20e5419303c82be077870a2bd900206499e25178b75064ca8624681de0ba8a9206496225458b3691285ce9988086201421707782be0ba86f664c82126568216652899e06496222a48b365458a2e99885ce0218fad085ca8603c860237a8182085909242591c24309312274832289699691bdc6f6907995a08399492bdc5e2423a46a95c8af53d8e2de7df89ca8b44e3724c892a79d41f707d81ea75d424b07c8f61081ce3608182493fdca6a64b4fbb27a9dad289c5de2894f977428ac53e1ca5e7984f7340993ed3dbcf5e6d94f634c08e360789fa53d1cd2e3394f1f2ab8c1e2684d9b34b8351098cd0209849a327e89f634b89a23394c2b7728d992efca965ca45471518bbd146c54614648171518c290d4c5460d446131518815048c612048401b006812103ec0fa0484f07151a5153c0db120484eff1519a5d32dc54632d4bd72f581213bcd4660484ed351881212e1cb860484eab15194f50c3c30e0484e6f9ca8121181c54618142f715182f51b3c5461b34e5f151926538cc5465df4e1f151a5fd1a7c5461a74e1b1519c65385d8160484e136aa8121382c5466f54e071519b552a3ca8e0484e03151907d37ec54691f488b222812137dcdfa0484dc337d8121167c59e048443b1518439187c61e0484db31518e19366c5463874d07381812133ace020484ce71518e11338d19e0484cdf3828121335df9e3b99a0d332e7f25d84cc31fd9b6532ec62201d4c8b0d1a4aa8d186864d74c6b1f290de4474bbf92a90ca34992661b58bbd2c7e72e04846db82685667bf46b358287a659945fb67f87a6643458301d80fa3e543fb2d5a4d1037df1a1609f2901dc0fa2c786821a581220d6938a0f4802201d80de1ac82ff0bf9f921539f690bfc57e159a261037c0fa2c786960d68d3610e89168d1938a0f480760bf903e008805612181220fe87721ac8bb21b692f256f94a603785fa899a09a7d9805e093817242846db2c786964e280762d586d91acc87600285f10bfc2fe581407703e8b1e34d903e1a5835a0f480228d186821218f7a0488c6621d800a01d86b21598c6a0bb9fce1d985a131ac0fa04885667c0877216846b331a82ee82786b28294c6b8a6a2861acc762168407703e81222108c6a1599e2676e9e2278b86b21d8807531add7a75c9d7e75a9d861dc86b201dc0761ed4c673198bb32ec857e1539d71319cc6a15f85663194c6b4d8854e7db82ee7be4c6789982ee8264c2f7ea856689d4bb32ec9d7530acdae9079b552ecc5667874b1f03e8e7e34b843a02396a52a7e37e3cba3c51fbc7ee2a7857e160a0068088ae67c3451740185166ce8bb2154a0a22b9a2ad2a7ca9e1658b1d146e41e3854517145851a2c7400f939800d1fbdb3a2ec8586832a3ae2b9a3d5006c01a1fb4c0f0069be9066c01a0664c0b006921d301c01a7b14bd700695c92f1c01a3bc4b8700694512ddc01a50b430f006830d2dac01a43341cf00681cd2d4c01a44e4b17006a3190b4c01a0b449f300689f12aac01a90e4a970069fb5049c01a0494a8f0069b91095c01a0954a7f0068d9929dc01a99a4a63006a5990a5c01a0a54a5f006a56d25bc01a)) (q (ReplayFast.packedGroup 6 0x34f86962f28faa0ff8ad6222808e2d08b2e3578d75040c0622d18b4a0f7868a19f81021bc86ae1ca8d3e0e8869602383fe066811672d9ce27359c8a3a7877204186564459152736912a0d2419b7209c567118772005a321045c3de19f8b462d2868a04086f234f83a21a5808e24683fe2d08b2e07b9d06066898a25f81160c58bb9066cb462d286f21bb8bf22fa8ada44585d205b819a11041ef1ab80fa02383fe2b3885a12d9cae72981ee72784ba1da41ef2d18b4a1bc86ee2fc8bea2b6911672a85d236f816e06681ed12dc85a1dc80169474103018872a34f83a20f7867e1a5868a02383fe2d08b462d28b2e4f686760409aae7139cc2056807204191164d49cda1ec9b0d041cb422cb898a25f811602e9ae66d841030ff858a0f7808e1a2869619f8d3e0e8872a19d93da10d891a2d08b2e04081062629c7e94441072fb8bf21e680fa0ff8ad64458d5e4d4a7a213a887e0278db6110885a07b8772041976612d9a7107bda366c284b607b444373c9ab66919d0e6c5807205684b6684992211041072fa8b4228e83f614d912644a906645e870e6ad9a4616b84b6041470f03e8ace21687ba63798e25d993c63b18ebe12d922e38a9a6d040c3fe0f7808e1a2869619f8d3e0e8872a19d93da2469c827189c567119a9e3a780721dc8ec244593529e884ea71e9b020279a2e078870a44988364198656041870e0404ec31ca83de19f86960ff808e1a28d3e0e886762d08b2e35dc98a25f81160a78bb919dc0fa19d848e25dc29e086448f2fb8bf21e68ace72d9c4e7389cce7229bd21dc848e5db977a3b0977519dd3da445848a2fc8bca17a829e16ac5aa0d9448b25d86767159ab66f69a461229d0d25ddaae7139bd268f9cda122c15a1228b2919dc0fa25d86766a949772fb8bf21e6877235d885a6f0897535dd76661c9bc21ad84b668746777119a366f29caa07e885a19d49775d198721c6829e579472b34f84360e883de19f86961a2858a24683fe2fc8bee2d18b4a2f2859e018879a3ea8d761ca86f21b19d067359ca66b79bf21dc86b661d9746248849225d9a651cacd5e1708dd91b1c6c673c872a6ad46c72d18b4a1bc90aa43e8f8a46e86c66a9915e6a351bb7269be6457c7721ad988143edd3e1b19ae942adaae1b19cc135dc3de1a58bee2f28d3e1678faa2fc867e1e680620e8868a162891a43e90aa35d50fb2d08b2e26283de2fc808e0ff8bea2b680ba01485be05b50ab3c8908a1b19aea6a99aae6b582221dc8f2e646508b2d18b4a1bc9d3e7309c9a6f99d363e2903f1ad8f2e6324f2373c9d1672d9cfe6ad9bda2728f2e12597b134fc3de19f86961a28b422cb86ce368898a5d28cb334f8cb215b806132cccb27414da3348857535dc3de1a29cd619f9ca66fc86b62d18b4a1bc86962d08b2e2628ae275284f2422975934fdab632cc062322c56a1599add276dc5671c85966a746c701c89ca1b189d9312e4b6941486f35d8dd920ac60a18397851edc222272878f74f8f8a73c42236ad8f8a6ba41172fc8bea2b68116088816e014472b056886d162cbf22f2836a2fa8bca280867e1a2858a1a58b422cb8d2e1ca898a15d86cd1cac58a5d286cf01886ce6ad854e6a746cf1598552715458b1628aa62fa8bca03e8a02337984d162cbea2f289f50c7c31e0f49cd2221858a1888c49162c0fa00f85ca39891390c7cb560c7458334f856640f432b1569a850c7c0fa152a50218a86220028c3a9dd80fa210802207285f2168847a934814621d80ea01e87661f9903e1c99a0101ec31e85f858a457400b00280fa0ca8fae01e9f6634b8e5e39c91810cac7b601e800a3eb86ce03e86961a0835a0f283d234b83e215f8db29a18e5e30f858237384721d388820ca909e20a896e17480861ca432b89c832a965878d20ac4722b1909e04780c61ca47b70028fae1b386960d685ef0f4802101ec00a3eb86ce03e86960d683d201e854e008407b20a800a3eb86ce03e869697386822109f9a7bf9f921dc8db23de979a1ed935a45d807a42a85ee09e482b03e800a3eb86ce1a5835a0f4856600846cf0028fae34b80fa3fe86ce36ca68630f882a32285661549c56937835683f4c8b03e8db200286ce3eb8d2e9a18c3e3fe8c8a6a7a4de0d59f19322c0fa0028fae1b38d2e20a8db29a18c3e3fe854e6ada4de0d59f2120ac0fa36c800a1b38fae34ba68630f8ffa018a4de0d59f160028fae1b380fa36c8c3e34ba6863fe80629378356839857e83a477b1de8566154a30d1b3e5ce03ea44636c44275929022593400b03e800a0d684261a59a3a36c442700290f90c7cd1e159915d002c82a0f4802221d887a03e862236c80760028c8a45784261b3831d109c0fa36c80764578c8a002860632c8da20c7c5a20c78766109482b0f4802221e80fa159862236c860601d903e3c88dc620a885203e8f2b398803d3c8c87603e8566162a17e36c8c8a00283ca0eb83d21b38f22168847a07287e606099c51cbd35a154857e8ab472b) (ReplayFast.packedGroup 6 0x5b787de624424b1f198e9088c222092868a608424b16c83d200280fa0d2972a3078c7e2ce824a34b81450d2c22203e8d260d2929e2d58e190d2c0fa57588720c5c6120d48c05098dee27b9854e7b7424b33983523d98fcd088c8120f48885087c0ee0e442071e88a4507bd01a29541cf0ac933105bd4aa05b900a52b416f52a816e40994a105bc1062d594b1045c26e973410703f90023fc953103fcfb20d38fb211e83d203e97ea60897621a58145034c6963e6405b0168b2e5a78bf22fb8b462f281ce21d8fd20da86963e89aa1016cbf22f2836a0418ace005a4ba01680fe2fa8bca28093720408b2e03484f208d814a0c48c7d034c08e2b3801692e805a03f8bea2f28a024dc81020ff8ada073823a2ae8c0e2fa80fe2f28ace005a4ba280805a4dc81022ae83fe2d08a3a17080d1041cb4a2cb8b422d18bda0058ace92e80fe0168bea2f28a024dc81022b1821e2ad8a3a0058ace92e81022fa8bca2808ab60ff8bee2b5a36e6139b4229d41032489ac66b789ba6b340ff2d18b4a03f859e0f79052133867e1bc808e5d283fe2fb810201880d217185ce0418fde045405b0f7805a16786962fb8bca05b8dc63e88f45073cbf22f2836505bc3fe016974a023859e41484ce03485c62d1805a16790521338b4a0ff808e040806203f867e1bc8bee3f7810618881172fc8ada2d281ce12a41072d08b462d28b2e3109ce9034cbf22fa80d1040c67e2fc8bee1e6405b0c58059034c16e034405b01680627419ca603f9cd62b3801692e9d3a2fa8bca2808bf22fb84ba1dc879a03e885e18b405b2fa8bca2b3801692e8a022fc8bee01680621e684ba0f786963ea8102056810636e9cf2726878e9174107133869603e806203f8072272826272d81163df9d15040cace005a4ba041405b10483de2fa8bca2b3801692e8a022fc8bee04080621e686963ea805a041dac66ad9aa6088877263e405b2fb8bf21e680622d18b4a03f86f22fa8bca2b3801692e8a023ea805a0419cf246e9cc1041cb462d286f201c89ca0989a9a62a405b2fb8bf21e68ace005a4ba03f80622f28faa1b1815a1ed824a041805a1e3826207b846272d41ef0168bca2fc80620058932098820674384f66af410310483de2d18b4a03f86f22fa8bca2b3801692e8a022fc8bee04081ee0d286961ad8faa10f859673c9a46272989e62a8932368820510fcace005a4ba6b1822262a88aa62944130f78b462d280fe1bc8bea2f28ace005a4ba2808bee13c86963ea8442380834a3c884121658f8a10f444303f84f211086962b3801692e8bf22fb80fa018879a1b188ae22a84660989aa6088877263f44672d18b4a1bc801672d9c926f686b65d3988a1c6829e57b4263056a48a41d908692d905656482621dc8f8a72b44431a580d609b8b462d286f22b3801692e9ac673c9c9a74f9be673085964228f8a1ad80fa35e811662989c243b434b6ab859672d41ef72485966a941036f685966a340170d280163de81020258ace60083fe2d18b4a2f284b637e80fa11981ee2798062122896a11a869619f84ea12386f2110821913acbf22b68bca02e80529ce85aa2f284430c48441122c4b604081ee0188ace60083fe37e8ad62e189e61198bf22d08b2e263911635793322d18b4a19f86f212241ef04084b637e80fa0058f7a2b381ee600446b0408ace6008bf24cc446704080962b3980234e83fe2fc8ada2d08b2e2db8466294896213a85c216f8dda9ce846913acbf213a85ce9ce80d113acb422d1886d12dc1022b38b422cb84b62db8cb20e844bb3229d0615b9ab512dc6ce0e844136ba85967574017104834a00544672b398022fa8b422f28b2e2db89fd110e40e613434b0408ace6008bf21a29331005c0160c5c67e0f7419b625871658640172b38102600801617d819a0c589e60d284421199cce3a49cc9119c19a0d280fa0e8821a0a786a1110c0622b3810260083fe2b58b8637d93664458a7e357848a1a8434b2b38102600819a0c583fe2b58b862d18b4a11986f10c5cace04098022fb819a33880fa07bcbea2f289fe2a9984d066c01617d86cd005c1022fb8ace2d08b462d28bca2cb819a0058dfa07b8b6e36884ce3ea9cd67298ae21bc834a6fc41ef040819a1b380172b398022fc8bee03e8ce207b9c4e7159c46018879a1dc98ee1ee83a245b977a1c0801507bcace6008bee3388bf22d08b2e2db9d067298a52018879a2b88772646419b2b381026008bee2fa8bca3778faa07b9cb60c580fa06643171659aad07bcbee2f28dde3ea8ace040980234e8b422d18b4a2cb81ee37e83163688e32133898e1bc8aa610f8596008443f6ba9aa66b5903e6a3434b1ad98c90c5cdde27641ef03e8bee2f28dde3ea81022b398022fa819b3b4984d045d94e5ed871a0a79639041c43e69c410334f872a041810237793d9041cd3e0f7867e1a28f7a018810672d9c8a6ab877205687ba45ba4b614c41070f7867e34f83a21a281062d18b4a1bc80fa25d41072fb83de)))) (q (q (q (ReplayFast.packedGroup 6 0x16c99525bd9e9a16fa24a029876a7fa85c68aea3a236f815a14e912644184521af86728d7477b11c85b21bc808671b826a008476b35285be892473f1cb850e6a2a3c51cdc0220f4a12d1cbc6f25ff8021050c142536472b24b89be41ba1a506bc0aa06b471702a90291c3cd1a10146f384b86ef0f380210e7c68e1a2839e8f546c793a80211b0c91a24c88e28eb46a33da8c224a69c2a34989f119ec6963eb46771db931519acb4e1408e990fed7c240583fa5f346576138eea19d866a3349976613a36e3d4a11e371a3f63f3865665a46775068bc68db466b8db941a297984e8db8f523f3941a2a546575b7941a3d48c3e3e8a11e3498c5e2d18f123c58a5e226989293795e265282ca0cc824a29c950d104d9164dc43db104933a0f6934677c43db12c83d9190de7e79c89ca75f462f08e8ac5185e30a4f4a315160ccbe3368e0e16045e72cea615026c09a25545af5479725165c0f20e44587190905e165856a7df451387c9dfd139c4e67aaa3da24ca3e1139c4e67a989368f744e724b8669132ceda3b9887d12bc7727d94263098a046159a055123e2721599fa511ac77a40740df037a12e841857e7ca40df11a8596037446b83f85867c8442754a84260ad93bd10fc9263598be1104d33a12b84110e1cbce30e909d0e0ca723fd437701c8d02272924d0d7c4da13942eb8bda2fe24c9e410a6cd262d48a5e83d42173fa84c9064cf2a44e41178db8382045826a24741178db838204581921859986652a41e60d880e04187525b782160848e166564193045a36e0e090022f981921d49721064c3828db983656b900290799a636381920848e1656c41178db838226c81164008d8e5248c220d795ae29e860e0ba99a62e8a16e55e95b25c8899a08381aa0af837667d8c120a6991e0cd83922968a1e5f68a8203597d239591be3cf89ce3e9929a2298ede2f5429b67d8b7a2e8957a5c882be30894920d190ca92aa7423b7a57e0e188561c6829a5f480d62f543873088eb60d1a62a41143770e0a36e6e08d8d0bac3828db8d8e40082ea6e099f50bac3828db835e56b80f2246860e29e8d8e30889b20ba8ade22a9cde0dd83868c1a32a792885e213a5c63aca2f68c7873e09b848d0e1d0020ba835e56b860e03c89b2363891a2b79cde0dd83b25c888aa29e948e52583867a3885e24f9e724359a5211a991d0e1c8aa24682ea052850e11c850613c8386215885e8eaa39639885ca8ec43870af88aa03c860e29e8eb28e39cbe870827209d8d7e40c96710ddc8aa246a1023e7a122052885e141a10d0d7d0020f39ac2284a34e66995b267da21e1ff41178db8c260e099860ba838604181165b783b24a7837665a880e0d785110e1e36e309838266186160f39ac2284a34e203995a65a8e2e0d9949e22f41178db8c260e099861858a7a0e1995a85b880e10f8bb616b996a22a85e63ad929a92a98ea98890d60459695179c0f20af8f2623d91e209ba46a8d1a62263a443f8db8c260e086166618386656a16e2038a7a313843e17990ca3e998ea3cfa6224349b2a16b9969179c3828db86166618a7a3098386656a16e203843e3138dde16b996a2b288aa30489ce46fa46a2f08fb696945af8db9b82185443f30983320cd98ea4328dde0da826e1fe9b8265a438729e82be38b873626681aa4778a1e0e190e20cc98ea9db87c290a438320b8ff2409a36e30883823988e8a3cd8d823cc993a2e8a16e9079a826588fbe54e899a09a957a58796e60af8a1698b8a1d0e0c5ae8db882e0e08e6e33784a2907933239f86661e143838db90263fc882e3ef838210f83ce983949e18b43833fc90268db83821d496e50e0cff23ef902619599728db826a5878a7a16b882e30882be0e0a16e20380f222a880a28643833ef8a7a65c8c122b2826a5879426308996226686c264e8ba219d8dc233a8b6a33183821c987165e5989a3658e110e0d9722b28fbe3048a7a658899a19d86c264e8b92509838203580ee5e58bd66f185e519dd0ca3e998f23cf8971195e36e6e0882d179c99a2e492225a9836a63c8eb60cc93765f68b229c1438365881aa0e0a4bea1687c20cca42a63c45af8db882e30890263fc85ae3ad85e63ef8dea1d496e618b953a0608a7a083996285b880e4d59b8265c462f8db90263fc83ce6b08a128d3835a203996265c826e27445e7409a36e907880e3fc826a1d4983658796e654e8396084996116be36e4098ff220b85e6907880e09a87525a9983658796e609b953a01185ad179e36e4a68f5a39fa6860368d2e00f45af0e5996116ac61e186407b01e8d1d162c29e6e945830ff857914dcdc629744eb3039c3e01444c31cb919d12ecc2648844b72d68ed512ad9262939929125c3e6051448f1798369122c8260d18abe3e1446b92a834619e935d119dd7e1599e25118cc3a9b74443160972d10fc10654e441312584c277b434f0d3841215b85968a544137db856a437434f8a89fd6159a37d0d2ccf633c8cee8fc424b09287c6) (ReplayFast.packedGroup 6 0x30ea77621080ea36a41af03e891618e8439068da2a062c14232e8161050c02205881a212188821f0807693880d20028d2e0ff81ae22383ae0f283c203e818a200845e17c847a16881ca0ad833696990da180909a09285ea0988e4606a8141092c6ce3fe819e0928e023658c662eb8252746424b180846a1498e8a35b42033d18dca3738ffa1b38c01068c0d20588d2e00289b203e80226cc88821d386721a3868a44f8dfa01584c20bf90061458e9e3e09261058cfae18880fa0518022034800a05880fa21e83c2068886244687921e980fa3c1885267f87263618fc1068d016034800a05880220eb83ca0f085f603e90220fe86b2562971e03b831e1ce40d308080d203ea502068874e092857a1a3868a37e8b0e0d692521fb83ca54a8426104424b06880fa21e99523e641a3092862a092a50208080d2131862217d802203e88421e981a297d8eae3a080ee0c7832a0eb82ee36a432b83780f90c7d5f6060918d068c02203e87a620488869869a2a0eb90be40883361ac82b603b99c20e492a206899dd0bbc0ea1a6424b574888222383ae1f0a50208080d2210881236a84d23aba5f640880ea45091661d1405f01786e2a12420303e81b339f8fe260240d303e81b2080855606c80fa39fa11e058990e68099be37a80d221d83ae6d697121a087e615840d34e98e7e03e80d2956420367f85fa379800106cc55616c862201d83fe03e99520d38f360089aa240388123488b5106bcc3629881ae3b78fa106bca62226a545062c07610a842e0ff8c363d49c2aa078fa237c8ede1a58a5e21f8fce3888a7635a85260da896e2fe811e50c416332e8119050d9d63fc99d9046c03a3eb85b2050831e046887a33241433d78cc104fe3b68b6855a87e403b00e8b1e3eb814608e93a204f8e8a00f413f00e8fae60da36e1899cc500ec03a2c78fae5bda36e3d48b7604f849645f883a2d88fd61739fbd04fc756162403b0458b1e01885b205889de06c94ca09a8a923eb96f61d4a41e30d8f525ca82da3248b763ee850200f803a100802a04f82e614886920d68c7220781923f2807a0508249058cfae4b68b3a2828115050d02636093f1018c0621b785660ca411b693887a0c740ff60d836a25b88a247388d62eb40e329995d9028c3469378f8501aca4226688f22b28c1222a869d00bdf5a15ba205000c6f2000802200b8c2670a8222616802200b8c2670a80021bc81ed00bc736045400f01ba5f1000c5561cd80028f4802e0289fea003a24a000a3d21bc81ea078a3ba84b9e9a16c84f25c1a2ba8f185ca01a907e333868e24689620d2a3ae01c8386464a4b69b886726d6406b8e880028f497068f18d468ae815602a83f2a00a526112916249a8c8e3298ca2440910e45ca6e26d6867e1a0a0ca8f5806a41280e219ca37d038c6ba3cb8ece09c8731028c6f25bd80a27a680bb13c85b1028dfea000a3d2078802f173a07d003c002170a3d1000c6f216c800200380a200b84ce1cd96f5028c00e00085b21bc811a13380a1003c0fe8eea24a003818900be31203fa3ba0809fe9003c0021bc802e00380a302e96f5003c0fe8ee800e7a685b213da3c624d802e1119fe900bc00e7a680fe8ee81fe7fa400f00085b238986f21cf84f25bd400303fa3ba00085b21bc9fea028800e08081fe8c49e9a84b876a02c8162171a2ba8dfa3a236f815a14e85be449a24a441a1e9003c0a20038142892400f16c802e7a680860289fea03fa3ba00086f204684f28ae9c6e003907600180e226c90a100bc1ae892802e8ae41af028814305085be8c4414317d8555028dfea03fa3ba00085b238986f281f815628381ea06ba24a0509e9a028a7b28ae418b39da311050c3fe02184d605040ff03f811b39ca31103fc00216ca2ba03f84ee13c84f6133a37e7a6a3c689297e6029a222443911241a9202046818a8eb8cf624c8d92a128a9e83286968f5418b00085b20258d3a1b0a84a8328696375a3d5046c5b28ae80fe13c9e9a133a24a000a222440917213d84ee36f89b27fa815a150811a171818a81f411b000a222442916a8df85b28e89b5a1ae868219fa3d68328a9e0bb873103fe12e17b80021bc802231b811a7a680fe533810653a9c2a5389012539411b16ca12e17b86f25bd9fea0568dbe000811a8928d4a9499a1281f912602c85c644181628e890b21aea37d046c5b200886f20f18bb903fe12e17b86f25bd9fea00b81e289285be81f40bb00086f200880fe08894e900bc0022ca815a7fa400384b849281f84721bc85561af872e5bd9fea8ae800200ba3b9000d03644b90820558a0e07a8186000a7b100bc4721bc85561af872e5bd849281f85b28ae9036449919a7fa80860ff8e2600b80ba046814a6c1891a258a3c68eb907e01c8cf60e1c39e22e411b09a811a3f6402f04e895600b9ae60e183691afe2ba16c8556124a07e1af9e9a7fa903644b908230646bf11c86f25bd85ee654908e3489071124c5561de9e9a11c85be89284928df86f2)) (q (ReplayFast.packedGroup 6 0x51546f316a945654286f2041958e1b892c62a346f31b8826a05b85aa1c185fe1bc951a1e78a461d494b91bcc6e2041958e4b185aa40686a256246e355f902e16a46df1738fad1b0ce368e44537567972a349973214da5ed040c016040400b002985919dc00a19d46bf002882918fc00a18f44ff00284fd086c00a08646b3002891d1a7c00a5bf469b002876d19bc00a500465700292b518ec00a4c34637002934118bc00a506462b00296f50f9c00a0f9462300292e517ec00a62545f300293a917bc00a64f45b700293f916ac00a54c45a70029501168c00a544458b0029525158c00a52d4547002995914ac00a65845230029781145c00a637450300298e1134c00a65a44c7002940912bc00a65744ab0029979125c00a65b44930029981121c00a653447b0029679117c00a5e3444b0029791109c00a5e5441300296150fec00a58643d700295b50f4c00a63a43cb00297650f1c00a61c43c300298d90efc00a58043af00298e50e9c00a4f0439f00299890e1c00a5b7438300296d50d3c00a5ae434b00296e10cac00a566431f00287590c5c00a20f430700299850bec00a62442ef00298ed0aecbb224c84c10adcbb27918e767a74267002957266040172b3801692e426326181a1097e5b2068425390781a1092c00a43a42330e88529088d1e610b936d036cf52036a301068c1a2081c75201d41a30688c6206882060458076409901a552943a66883ce0944207068820601d826a4099625081c0760af81a21838116088824a08c98f6628943a1c1820631a99a21e78a8d092c1a240981161c7825e1a899a1045c00a0454223088824a0689026669425f40681a1092c1a240697420689026668423340981a1088d002068c07600287525b3826a58382226498232068825e54884aa0af899a06a826264d824a3d4a6522ce85b5098c00a4029931097c00a64c93f20f3900a0929936094cbbe013423308c824b002880d08cc00a08899261d496ce64c8a1254885a64029936847972a34993f26dc8e4a2d498d6932830e1f083362d6818218089420f58a39088c22200287ce045422300287525b398365488c264fc81a206a81be64e8222180823270a8dfe37c8a5e5cca4ca17285de0984233002a46264c422300281be64e99323c0a461072e5ce2aa41bf0028fb204541af1e98001068d99a002902664a419b0028199062c2c24ec40fb8c29e4624ba30503ac34609940d37e0a01a2ca9f6102bc3ce16a40a30afa55101dc00a01d984e8db803b2dd800a0ff803901dc00a02880ae40980760458f5230fa11e3e88d2603a8ede03440eb00280a202b8116317902601d8022151879e64340d351d91e60c340af40b80a3002807630f80ea3d48fa2028902219540a3002a36e01d80a20028c3e3d48fa25048a95028c00a65180ae655899a03496da65d807630f8f523e8a11e3498c5e504802246186d63f380a2882830e06287c23be98e6623833293899662b28c1203e83be584825e0b2a5da13790d61dda4d503ec00a08384fd02bc00a01d8c3e3d48fa28478d26317994650480ae008890203e91861b58fce028a20a0c3818a3c28a5e639833e5ad89aa19b84fe17182fe060860212b40fb0028c3e3d48fa28478d265048dc603e418b31786d63f3a4de29740d3002941201d8c3e3d48fa28478d262f140af00280ae01d80ea3d48c3e3e88656408800a02b997601d80ea3d48c3e0b680d28fd9965034c00a8478f5230f8fa23ad8dde64b8d822e299460e08c5e2b78c1222a839a3c99cde8fa9d3665591ea46d91c624e89ce23b89963008e4a03440af40b807603a8f52409818a8fd80ad062cf7666f40af409807603a8f5200880ae09b818a8478c3e3778fa23ad8d2666f99ea51d81ae3048f2647aa346471990e273879e266830e3b78a76675418b409999d02bd026667807673790262b480ea06280ae06881af66f88aa67a41a38e2862e84340af01d8f5230f8fa23ad902667a80ae66f8f26478a46a0e9a53e1d08f7229b990d02bc07640999be2dc8f5230f8fa23ad90262b48f261ff91f2413965a96181a202b8f71068cb723ac82fa961a6b603c82ba5aa98ae06f9505062c07630f80ea01d8636737818a2b181a2824a0ae08c9dbe24c82da82d41a33d4867a3e8418b3d48fa22b486368be869282c40fb38f8b6903ac00a8db40d32ad8bfa3e58a3901dd84e002c07603e814601d914e00280ea03490ca06b40eb0f4832a002c07603a800a0628fae03e8f06088a41e1889ec200f81923a28dc63938a924e8418b002807604640eb03480ea1fd888503ac0d20028c3a0d1836a03a8f5e92a867a21d868693140eb034800a01d8fae06883466d98876693407706283d203a807603481af6ec9aa1068cf6a6a8418b03a80fa424a0dd058c56689f41433008f923aa40eb49d87f60c180d3050862205880d234b814206b81a2062974a0089bce0028c3a03e908e9dd88760c580ea218911a03b84d21e9971668187e678b856676140eb) (ReplayFast.packedGroup 6 0x3080df00884f636b92262ac8ba2778402f017802e13d862a34880de08e908d037c05e00b84f618a80c20598002095858624b80de068402f0308002095822600b8166a1199b9095dfde15ba2ad089c05e133862a095822608e9735095c05e133905218a84fe089c0c20954167030805e12681660899e12776823a095c35e04d42270599e2a0fd9aba1268d2e0309e8e2259d82017828279782267a88d0a3a7825677190521a2857611c9e6a04d9e9608a8d46769a472440a4a647f852e45242577a88e9e0309e8e3428d2e225807209382562b989b20a18e5e42d9e9e36f8721089c28279781667609e2a05683f612680c27a3889601c805e1a5868e7719e6a09386b60a980aa769822677642a7412910e455865a11442831268682126867e771816678a80c27a39d82017825626f84fe7a442570309e8e7a881de05680725d5a475059dd8278a815a12680c27a3805e002862a060847213d84ce13b9e967849e6a351825676985ce1719e9e7a28dbe1ae90b2440917246585420599215095c05e126862a13d9e961339e1235180c27a38cf613b9e6a11c9d82002818278a815a0fd889601ca47202a9102929919640e82567a785ca0a09e5e485914a0939ea21a59dc50a0c0c20599e8d095d19645c83f60309e8e2258dbe1c291fe1939e5e059c67e1a09dc691d9ea1030c05e030862a059800209585b213d8e7a7f942570308166000856e017862a16c84f639ea2b5076dafa7a440c303080921bb8359030c1da03780c223741db1bb86e5059c1da36c89e61b18165076e4e2059cd2a059a4ba23689e627b89e207641b72a19e9206d8a8681d41db06893a2046849a24d82f60db803d05ee2061579f59059cd2a05989e625798023978191059c17a27b816506dc1f20789fe105ecdb212d8167979802103fd1a243d841d03ec6022a1a309037dac2008405f00880fa01783ce03740fb3eb80fa0598b3205981a203f846a19c855224c8179059c0fa053805d03fc0fa01780fe053cab200840ff01780fa3eb8d2e0db816503ec05e090814e09580fa0768cae06d8fae92e82a627b83e22c28afa03f41db03e825627b81da01740fb095805e3eb80fa3c7802103ec05e09580fa0a081a1095c25636c40fb25480fa154892e05e42570538efe254825615281a203e82b624b85537f785528ab45e71818da5152c05e07684b730880210a5cc3e1bd42573eb816b930a63a600414f01782423eb8d2e1b38ffa0f8813602584b693098021798b9a23a814e152870260a82560a5816a19d470312d8db1152cbd23728a6230a44b704d8fae01789ee00881da93aa4b9113da4673c893273f438b3da83463ee428330d81db6a08021059e686050caae00840c360d8021017c00a5a487021138556017828227a89de0088c562a98a923eb90ae31c84b634b8142059838a07680c200780c610e868e746852512dc00a008828201785562798aa6068870632b972a045405f1558fae0028702113805e36c444f71581fa6ad405f34b800a9a18dca1818ffa1c09692008979a308929a937867a1a081661a384b61138d9e0d78472246854a029860282aa2e6017a2f112dc0223fe800a5a482821d4835a31c8706068914612d89891c1c60219c470305e9e451bce16e06846e3776a12a24ca12119cde4619ca30d152de1288681fa7d644fb025a4c260087e21798b9a0ac869a053896d08fcba264141c381e893281c4037002814a00d801e0f881c102bc0ae01d414b08f915a00240af3eb80ae0d697ea152869610d83e2163895609a90fe2e8814a60d9762155936a9e140af0d6858e5fa854a1a283e2255867e0cf80ae00284fa45680c609a8c2631f9c96086454b0d6854a4148555120cd461209f4519cc9328c146577a7a3b224ca3c9194de1288f89328914137261813606846470fe87a60ef44ff08e835907bdfe607b8dfa403974a7648646802898613f464707b862a08e9f2513fd0f206841ef07b9f62187865107bc61e7e0859e8059fe6191912644a81ee13f910645e87661dc9ef27fe9fc602a85ca1a08672806a01e7f48d4a6bb8f8a11487021ef465318a859e16e86561949fc5195e0167e09ffa7f98772195912644a883645e87ba3e2a01e1a386967f4a6e67c2465767ea1b280685da7bc465318a9fe67e0859e80586828078f8a16e9ffa1d987ba45ba4b667e85c280644ff18a9f82167a01613f81ef44a917a44988367f987ba3e2a01e1a0868e1a59fc67f49f0a09381ed13fdfe61d984fd191cdba7f9920a49187667bc84ff1719ff907bc6b6194416f24c81a1002c00a13f41070e8831d002c106045800a05b9026195416f05b8535002c1ee00245a704781a1168c59e27e458b24081a1158cba2068416f1f0810620c88261b8972a3ad864a3d4826a05b856216985a22a58b766e08fce162952a2ce8b5a45090d2435a43248190c23c9a36a3ce8d3206888a619146e3409810516ae5e60684107041958e1bc8832041958e1b892c616a8536))) (q (q (ReplayFast.packedGroup 6 0xe28fa21a5896d03fc9a605040df254848e15f854e7df40db01e80663808fad027c26a01d406701e8fae036807a01d8066025808e1558d2e008838a9a18e5e3d68fa21a380de319842a2e88e0630b83262628d561ac406701e855634b80222ec83fe0e2843a11c80da9a189423d68fa25e6867a1a0868e13082fe3198066037891a01e80222ec86ce3fe809a002829602786020429062429827a1b640df04980dd036c07a01d80222ec855637ca41e06880fe05184c224c846a036811503fc076907a4ea92e80fd064de3624a893678c411b8b6a2d624b9e39030c986068811a06480c2793419324a8936792411b261811a068414734a89e69a1412700881a293082b9046e336794892e8cb409b0ea807a0f8809a02ba60e163833e0498619037cd2e9a1836e11a409b0de807b01d80de01e93a2051811a16c8942089862a3158e0a018838a0458f5214d8c0217185ca16e835693281922d8850e0b6895e6cd8099051c0de051422708980df037835a0e3862a0eac3ce01d438f603838a037a5ce0ff8fa20e38df20a681150e3c076037a5ce0e2836a2fe8342189838e0ea8b364b683fe2ae842a24481410eac3fe10a86690e3c07613d980e5d280de973838e2e8a41e5e689890e3c0de973838a3e8862613d980e5d28d2e0ff807a06883aa0e381162d4829a17185ca0f2cdf251f40df0f280dd110c9e6995441f261838e06843f319f82390f2cf52045413f008813e26181a278d855a144438f00881c205b856678d41c38eda00a159a2d905ec466008407b0e381a201e8a86002407b070817a0e381a201e8d1634a830a08b81450c2c0220c283ca24ba1f6156a2d50f2d132008430b0c2802101ec07a05e8e5e070a686373838e28f9c0e12f82270f38145070c62605e807a34ba6863738e5e0e38a3e70384be0f3909105ec07a0e381a216ca4c20708dae0898179070c4f613c817b008817a43381c224b856a8b543af1e780210eaceee92e438f01d8a3e97a438b30880750d7c23613c862905bdffe763a00a261816d0adca9a06842a70ea833a5fa80750a0c31e6bf42570a082550a2cbaa06842870f487a612442831e787aa644425712a87a60eb420b0f283d6148847a082842508fcd5a3548a3508ec3461e6422708ba0dd070dece24ba3ed05ec93624a9eba15a9e3105cc4e609841673178389053cf1a21941430aa896d03fc8a24f38c3a26880df1a5a445030e32a24ca33501ed83601d405f8bc9fca07e9e6900bc23e0684023030816600b8142037807a053a03a078815603f81364e88d16017a162070913a1c58472008405f03080fe0508136950805d03fc14e00b80de059807a80e81e200280fe017414f037814200b8166017814e12c847e0e3a54205e414f037816601e802e6d281e2002855e030a2ae3448892017872a4e880ff08ea83501ec0de05980c200b889201785be1b785c644e807a03f822a002862a11c814e157817a8aba2223449a31053c4720608172224a1ce85ea16236f80a6275a2220e39102442910e1429172465916a41a844215086ba1e0a1aa05380f294e414f22da84a342a0961a1a1e103fc02e050805e037816603081364e881fe0538009037c05e0379ee616f816600b9f3e7d6847e02980de7b980c27f78d1222486de7fb8d4aa0f40df0309fde00b9f3e3448142059889201780de077862a11c80fe06889327f98d165169f5a4cf9fee070ce5e046835103fc05e03781de18a847205980c27f7802e7cf8d12050889224681c21389f5a03f88b626c8efe4cf9fed070c05e03781de18a847205980c27f7802e7cf8d12224841e017816600b9fe6439a4e648a9f5a1708191037c05e00280de00280c2050805e04d814f1898021050c02e16c40df08e9f2100bc02e030805e03781420a18135037c05e17d840a00b8dde037859a44d91ee05982267d680a60fc80c27f780662258d2e18a847213d84ee7f99fca11d922a24c8d4633d89b2440910e444a686465906a4808db6129810aa128d9247f8c123ae8af1050c02e03781660309fde0509fe624c814e06840df01780c2059822609581c213d80de18a41c3030805e04d8282194828a08a81c10a2c0c2017800a03d80f205c81820a9a3aa81ea2b617385c61958dbe888910245c8542410867e1a0a0c60a2a3cd0a9c0c2017893281c85ce39886550a0c28218a84ee18a8472002818205c82a688fa03e891a23233d85ce171956e893a20688e91924688d4236fa4b6490854236487823cba2261a0a2510a9c62a11c800a05c80a60a9a07a8dea2b617385c68f28dbe8889102443917241a8542a12904219fa0c50a9c0a618a8472002818205c922a2759102443a0728dc917241aa2ae17385c6a12a3b28e5a0be36f867e15087828d44283077822a81ca07a1e5a03d095c16608980c201781e2002825604d823a0a0a0e2078844648d4283017800a030828204d41430178d2e13d814e05085e50a1c4f6008c816008428308e86e1095c05e13d862a) (ReplayFast.packedGroup 6 0x79d80aa03a8c46327807902ac05679a86ae198845200e80aa1d99da21719e6d05cde6a77c855a75f815a349800e05c8e0e7a089b2472a4ae684416b77c9e6a1569d7e01b8d260038cfa49c9df275f90f642091ca26c936a3989e81003c0563de803205a9e7a079859e34984767899df275f8e6201b9e8208a840635a9e0e0f6800e43985cea009da108addf279a9e5a1dc923e32542271a59e5a2df9dc1079de7e05a819339e9e79061cf52116416b00c805604593d673140570159e7a3a39e41001c0067894057790805639c9e8101ec97a79c400705e851a00180563eb9d7e155818608c815a0159e4279a85da01e9da205a9e726c8907692d85321d985d679b4187146800601585260bb80ad001de820019e760618e5a79f859e06441870019e767a08e7679040077a081e67909d7e3eb815a684912e4208186001807226c9e725d48e6a79e41e77a0822a768811a75f815e44b9082061800601b807226c9df279c859e5d49e7e3949e79064de6a77c855a1468fad05cde6a77c9e261568d5201581921c39e8605c9da21729e6e1d9a6e2449a47a212806e75f4193789805679a9e5a1dc803a172878905cc5ce015413b1dc9e59015de420158e8679f40570158172768405704e9e4275f81e61549e4279a9d7e15f8056079800641da4b641e919a441815604e8d163549e263eb975214e9e723238c9a01c88b60128472136a1ae783405704e8d520f88d16371887e26c936a05c9da27909d7e26c805641da4b63d59e6a789920e1dc9e5a3a9a44505ccd1604e8dc60f88d52289405779a857e6c8a4f679c80561be413b7908e9679d411b7689e2640d9e8101ec07a046413765f8a2901ecd3a0058096100807a04d80c613e85020a2895607383ca0f041371558d2e01e80c6100811a02587e225b82b219f868a0e3822604e411b01e819297385d2098811a04d81720efdb660ef419319f85d21e2853600e411b064811904ec0c611b85d29279c760684083020813a13c93d6129859117ac6d2076809a179c76602d45af185a3b639aa3bd166c5ce4f5857744e803e39993a114dc26205c81361d98762064a28d145e0660789fc1140c5622e5838d0a2c28a2e7838d139c0be01d445b388934d103da7615e43d31038039075c82607540b30948075026c0b2026430b8a987728d2419b066826504fc13e0c28261089c226068416b34b89e605a93690decb3e2d783790f1cd5201243c315880750efc76600e43a70ea85610e6e5fa01d434f1e280390bbc3ce01d42c330983ce116403b00e902600e80764f881164068126646403b04583d200e974240282ed00ec3c60ef82c20f483a60458076309803a158900a31f852e55e8c760bb83ce0f0834e28f82b614d8f5204785163f29bf900ecd8230983a640282ee5ca803a0478eb60f08e4a3908516139839a140456f0f3a5f9159cc3246a455f2678541116c56211644e733580190efc09e0ef902658242331398231154c51201d403714680350c5c3163f2811d014c0820448051153c58a28d445b0368c790b4c2d20148242116454b1589579150c58a28b452f15880be31d451f3d0851d077c1de321452307797ed10ec1de10e413b0778139063c1de06343e707783e5091c1de18a400b0918009146c61e00245132ab800913fcaa2002422b08a800908bc22e002423708d80090f3c3ce00244e718c8009044c11200244e318980090a9c2a600244d71b0826101acb7201a420300c8201133c5ae0e744c315ba7e90a6c4760a6428700c8285128c032191448b1c78489075e582075430f00c830d07ac4a207a425700c825512fc032366435300c835112dc0321a74467119923912cc03238744ab00c8889128c03212844a700c8db1126c032184412300c8121123c0323c1447b00c8cb511dc032370446700c8cdd111c03233a443b2468ac10f2c91a2eb43ab24688d90e3c91a239438b2468dad068c98e068437b25f81a10dbc8ce068432f25781a10c9c96206842ff23281a10bdc96606842db25381a10b5c94a068412b04a81a10aec8c6068429725681a109ecb9a068424324281a1089c90606841ff309807507dc0323aa41f300c82f5072c2b2234832e07241eb30f80323379a6290793321998e7d06cc90e81741473d7a4161a8412700c8a8d047c0320c39c29042d12691e8979036c1a22ac800902fcaa606840b302c9d8607a9da902cc1f207f9ee9026e0827fd81e27aa401b00c801901ec1f60908009019e4ea01d403306c80da019809a002807a0e28fae11a808600c80de01d8c7693a8ba22e981a2998a4ba24a84c20b5403300c807a3eb8d2e019808610e86ce3fe83e2026838a3e8869601d896e0d680be02c811e31c92960428dc60f2410b01e80660f88b16358a78500cc03201e8fae34b8066021843a13586ce3fe83e20e28bfe2988076983814231c80b24a58d6217a403301e8fae34b8066026838a00c810a2ff8f5a01d836a09a851a992410b00c807a3eb806602183e2)) (q (ReplayFast.packedGroup 6 0x3ff81b2392839d011c00a09180620d7842e10a869a008803a1e983ae30e805a0ff8032693836a15981f609b829e0a483fa059878699686ea12b80460f9843a07182d1011c00a02f87520118349059c38e139415f30e806200282460d1a7620da808e059842e19f829e159823a1e28786208838e05741670ff8d2e123867e227406316c80760458062059826a1d48a9202f85f600c800a00e81ce06b83ae40980d65c796660e499dd073d01a402863e0e1859615141af12b834a08483f9058cde606b415f02f83e5002c552002415b46b803904fc00e168407b0589181005c07a27e400b30e815e04f800a14684e21238d16012801504fc00a138851a30e81ce056835212f8dc634a813e07c415b30e800a14684e2076815a27d41db37e8575073c9fa37e85b1057c9fe056c2ee0d8413f0d8822e04f401701d83ce097400b0bb83e202b800a0059059022d296077406767496520879709009c0760228026094800e05680660e3415b007a4e9022c026003808a01997e1022c08a01d41372ca815e0569eed024e0420789f5d022c5620079905019cd2a16c402707393d6146801e022809200985be16e809a01d813601981cb12e803904dc0922a18a7a29982fe0db854e4dc820a5ea406700485e6076402701d806607393d60078026308838a04d4027019808a07393d6146801e003802607282fe2a194d5072c00e00781ce14693d60198026024997e0728a8629e82da0db937228a8209072cc26022801203d8135009c0920228026089826a309821604dc2f631d4067024808a00981ce4f5851a007800e04d997e01982fe1198a86004807609a82260724067007806602481ce4f5800e007851a04d808a0098076309822a7e783a631d422b309826a089821616a422712e826a973a20a0a042172a181ca0044137024808a15c8a8629e82fe0db9372082858a04d420b2a28a6629e85ee66b84ba1d4826a00e96f22969631079e4ea0f941cf00387ad05ec416910411360b831d03acfe610940db400901a5f5401f0368d2a027811201d80be31582d60a5800e30981ce1d4817a6f184420da84ba007802a00981162d487f20b98b663c2831603a9c4a1a9417b00381120c9807602f836e3098d2a3eb9b821598e0e0798bfe0d08cda050817a04541cf34a81cd07bc2a26f141e734a9369073cace2c483dd06ccbfa0cf84e9044c11201d401b0068e3e047411300380da34a89e60ea97e200a82ae0f38c26024836a2fe81ce14881b234a97e200a800e3eb85c604441b334a8c265f880920da8bfa0ea802a06c8a3a0068b5a2bf8115073c6de4da852206c8019072c0f24a295c63fb83d5044cc0604540db00385b101ec00e15e405f16b86163a48e768f240570ad8075005c112002400f01d826a015800e6008d3a02597e209e80161f8807a5d491a60aca8163b886821fa83a21a683fe036a67e973805e04591e605ecb523f385c616e9b45017c03a05ea4b20458f16479821a072805d05ed69204582e2045803a086817a6d18e3a072c30a39c8e628bf417b4798fcd036c3fe25b407b01e8d3a02587e200398025f8827a31d407b0039802015807a0ce856501ec00e60083e61b94057003980234e80965f88076036a4e9003c09634e80763078502003805601e400f01d8c1e003852d046c0ee18283860e4854502ac0ee182872636182166bc400f0e8838a34e809601d850230780aa34e80960e3811a3bb868201d809e003803a0e8818e2a180e605c817a03d819303c95c240295c505ec03a0ff80062649e667a59e52086885a2a4876218282de072820905ccd8a36097ce406845d039c18e26c85f6167941605a87520398d825ee95c21659681039c18e07b813a7a580028ad80e6130413b063813a03c95c61e883d504ec13a799416b36280f67999e9604ec77278e411b34e80960e38b0201d40ab1448c7501ec38e14b400f00380730fca61d015c68e1a29eb1003c00e2f4852e01d400f2ff8d3a02581ce0e3400705e80560039d7e1679e7e7898dba0019e8679a8f8a056837679c8d3a0258cfe01c8dee26c89c25f89e760cb819101cc05605e800e1679e7e7899d7e0568c4a492400f79a80067a19df2343817a0159e2675f806e49c90e692d800e768811a172a6e21d99e6d003c17a7899df20019e863439d7e01b9272439a4b6056817a01585ce14e8dbe7a04007789800616c800601c9e72190800d01cc0720019e7e79a9d7e34d8dba0258a067708b7e1a09e5901cc68226c800e79c80960019e7e79a9d7e34d8dba089400f0019e7e79a856a75f815a01ca48a41da4b61a0813a5644007015800605e859d001de2677c8d260039e6a1569d7e01b815a0019e5a1dc865e0939dc201e91ca26c8e0e2818db679c810a14f407b41e907691ea4b62e09271001c05679a9df21569d7e056816a79e817237d8dc63728dce7a0807a16e9e0e6848eca001407b79a83be79b40073a9815a79a855a0019a423529a12449912e44190824728a7a) (ReplayFast.packedGroup 6 0x31f83ce31d826a02e8086031855616c840a02a80ce4f584f2039804102ac07609a80ba18f80c6046900a02a82be0d240870218115031c0760ec82a63098c82031854902ec0761928076045813a98d8d72980804e172856217780c60f880b904ec02201d81165ca8eb6034974209a83ce29e813a266813e18e862217c862e0cd82be5f68a1e49f8e623ce413f049811504ec076045866e04940af008899a29e83362878b266f7407b0b38021010c022025807a0609d9500bc4fe0e6402301d8116010802e02b812600840bb0148149010c04202bd01a02e40530f382365fa835a02b83420cf805103fc0fe1a38fae16c80964f5412b0f3835903fc07609a831e1a481169738c9103ec60a03340e7025803205883ae0d283fa008820e03c82b612b405b30983ce04e404301d8116010902601640434098042049400b00281ed037c00a5f840c70028521020c00a02040c300283a902ec00a09240b30028581025c00a129407b00284b501cc00a6f1406f002a7fd018c00a4da405f0028a05016c00a6704043002944500bc00a16d40230028485005c0762a18a3e00b400b01d826a0088016010800a016800e04f80b22a1805e26480c207e816d017c0b2016802201b8009016c0223eb93d601d8c1e0318042002852e2a1818e00480f6033403f1738025008c05e002824601684f201093a20108022002805e091805a13c8016166855e018847a126848e169812a141803e399913a0d484b28628d2a064837a1158165018c00a017824602e805b0168022010801609882ba01885b20d4803e3999139016c042008801609882fe1a6805e01683fe0ae80763078562068824201c80fe27f40730ff895607d4023017807a360800a091807213c80222a1801601085861078d2e025838e039879e05e407b0028a86005804207040730028a86018c0424e8405f0028602005804215580de3eb846a12f8e6601e805d005c00a005819600580fa16c401730e806201c807614b838a142801503ec062010800e1a288a101cc48e01d8d1630e934e14b40071c680ee001406301d807230e852e010838a1438c762cd800a4e4826a17d814203e85c691280624f540fb0028a8603180421b4a38603c863d01ccc3a05080c6010800a01d852e09a939200580fa1e9879e05c839606b401701080163458c3a14b934e35480264f38071065c5b215584f6091414301080760508115018c75e018403b6db8039064c1d600e417b1d7828505cc75e12841671d78221057c48a00e41576d98039054cf6e00e414f2608039051dbae00e4143127803904ee76200e4113462803903ad22200e40e799f8039036db7200e40d30518039032c79a00e40bf0d18039021c82600e40474f583a21034043011807602f800a09a804206393d63eb804601d80be002826a010806f0e8818d010c0c601d826a2a480be28f800a010808601b80da06486de09a80d203240db1d486de067826a03d8d8a034830242591b24308b1a1f58af606e81ae3f98529034d82e044821a001406f0318086010807602f8046007800a26c838a03380f63629db2764806e78040cf033901a40997cd033c44a402845d032c0da03a844901bc15601b819641e907691ea4b625e9272323853a78c40c707a8075021c0463bc404b4f58fad010c0460e88046012a61e00e801e118859e34180761c483de010808607a8c720ff826a02f8c5630e800a0e2817210c81429b480c61a08ef604e8ea292c9691031e6d203180f20f595ba1838419031de527ad9ed67738ae61af404b01d80be02181ea0128046007859e1e180c60d583a2011826a02f800a19f879a0398039031c4f60e240734d38e22045404b15580860d5807607a826a2a480be3158c3a0118d06059868a19f804a0f180723ee80c63da8115031cc56002803a05e817205a8fc604e904101cc04634180be0f183fe09a801e0028ad62fb844e2e1807235a803a0ee817204e404b05982920118d0637d80c601286d604540c701d83fe09a875202f838a03182e61fc8115031cb5e033814d012c07631580860d5816619f80463418df631c83fe02f804a034815e03280c6053cc0a04540d30598046341868a01d808631c8c5602f804a19f89de0d583fe09a8a9230e801e00282aa05481b2108814e0ee821a03482e906ccd060ed8b863c388c1012e6fa012416701183a1057c07600280be011801e0578e8e39c9db67b481e2806415f002969201d80863158fba0118d0631c83fe2a480be30e801e05781660789e527879e3e3988772795803a374843d034ce8e0348e727b440d307e80d1059dd7620189327ea415f767a05a24ca061021c046007a80616783a202b4047011855630e8046002807602f8a923eb826a1d486020f8820212f83420d18062021a7860504063008803200e83ae1e9834a128859612b4047018835e00883fe002824617d8032057803a0eb87a610a80460ce834a13981662a4826a12b85960fe416700e87a600c8342095843a))))) (q (q (ReplayFast.packedGroup 6 0xe4874a1f0815a02d401b01d800e00180d60b0806a00280da0e48039001c02e01993d60048006033401301d826a0038029001c0760b0800603f802e00580ee004801e683806e029806a09a8c2600281be00982be03082f202a826e2de801a03a40c301d82c201a800a42e90c691a909a02285e20368031009c00e00940a71528075019cfae029802e0e88065029c07600b826a04181160ff84361fc406701d82c209a800e033800600a402f01d82c200b824600f809601080020129fd613b85b100bc096029401b00b8065001c00600640bf062801902ec02e09940b700b84cd02ad4fe006402321a8021029d916008409b4c78021024d376008408f2bb8021022da52006408322c802101fc176008407b266802101ccc12008406f1c6801901ac60e00640631e78019015c5fe006404f1f28019012c85e006404337a802100fc182008403b00b99dd00cc02e679402b00b9665009c02e5c7400b015800a01d802600a839a003932200c92da5ca959e9148ede38f84a900cc01a400972100ad39201d402701d939200b800a003971d002c00a0bb8399003d026006400b00680221838a7a002802a0b3800e0098022006800a00a8a7a0e680320b3800e0408f6200e80421f2867e0d3403b02383560ff85c60128bf600e80ca09685ca26b403b008808e0ff8a7a31685ca1538a3626b8b362d6828e096808a26481b61dc851500cc022006802a0028a7a00c803a003997e00f87ca01085c6012c5ca28c404300880428f64033006802229e860e8ce8dea00380270099fa500ac01a008800a29e860e3148096167800e8c29c6a8ca9fa689c889605d817e27189b60fd802a82c997e00f87ca0cd877e00c91fa137819e06990d2150911e22a82c609f403f072807500cc01a31483360df877e864402b002801a0088a7a025859e183a30a1a2885e8be400b0e6837200c85b200a800a079807100ac03216c8d2a65f803e28c854228b8dc601880de0308b36243802a132a49900fcfae00e803e00ccfae008804a29e803a00c85b24f5804e00480b601a85ca16e854e043809203d813501ac022006802e29e80120dc85ea02680be03681520d387da211811201b84ce5f584d61b28571013c0220068a7a0e6803a4f585b201385ca170806a1f281562fda5ce0748312020406b0088a7a820a1e68f6a256069807e1209ad28f8404f1538a32063831265f404b008801a29e803a00c85b28e9a1d281da2b201f81a601287ca8e685ba890973e12084728ed823e214404b0088a7a8aca3a600e810a9b8404730986f1010e3e62729ff500ec09601e4033006802229e85c6067860e31480321f283360dfa3da748a39a88390d227189b647e877e8b14033008801a29e85c600ea3a6874a39a1f480327a485be890847e0298bde0fb4033006802229e839a171837200ca38500ec02e008801a29e85c61ee917645ba47a92d803a25e884e8f6403b0088a7a7d2802229e817614ca18100ce7d20c681ca0f9402f4068019009c0226e3a339006c03a006814e045401b006802601d959e0454027008802600b8d8229a801a027803a00c8076045972a04a8eb601080461889b8203c8a1a13140470a69729010cc3e0f88e4a0474033006811611180765ca804200c803a4f58c3e0f8811e3b78a75010c01a00b809e00e838a01d81165ca86961a180420f3818e3eb829a05a8635010ce4a013402f0068c3e00e86f201d401b00e807630986f200b809e0068026402819a17e990a18f8076010812e0f340430088026006803a01d900a18f990a066a5fa4a784fe12588aa251402f00e927a045402700981be0c1927a00e402700e807630986f209a841200682fa0b281be0c1862e00b8e4a053811e5a390d2435a43244890c20c8826e0098eb62c08041009c02200e81be0c1814e01d8c2618b8e4a04784923d08c1637886f23e38f2605e84d20098b0500bc3ce00b404300e81be0c1849204a801a3928b8e20680a211786fe1aa804610b8096058815d006c0760458c2600e80422e5957a0e1863a402834a3d48122006404300e80421d48385010cc261bc900a010806a03c804a0e0864a125406b09a832a19283f9012c0223608a6a6c78a1a09b8eb604c972a0d240430a983ce13fa6020d2403b039802200e806a01d80ba03e80420458c2609a900a18f8c7e0af83ce01284962b28c1202a83320cd814502ac0222668a4a28791d2389a229012c0223098c7631f83ce083801e2c1403b0108076031811602e826a0e18492151841200e812a01282b2134403b008851e00e4043031807609a80422e5856201a838615184121348212012406b03180ba02a802201d80ba03e85622e5826a402863e12582be2888e5601a40fb40284ad039c0c602e838602ad00a0d24087008899a0af9bed012c02204a82c209b87fd010c08603180ba01d8c2609a863e31f83ce01080aa01280ce03e811a03b900a12b83920d2404b025804902ac09602e840a02a83a2033404301d8c26) (ReplayFast.packedGroup 4 0x49400701d8002001808a434a4322de972a3ad80722ba8082225801209c827656784761118f520cd804e01a80160248086038809a23f88fa297807e3d28f4e0fa8ca9007c006000807656784761118f5200282c20058046003801e0218a5e6e0946d007c00201d800e6e099cd002c00201d80062e381165ca959e1118186006804e007812a0f3856e09b805e0028d4e01286e1007c00607f800202290d643082be00382120c8a55202f826e1bf9ba6047974239298b1006c0da045401300180722bc4007081809e001800e568400701d800209a800e045959e4bd844611d830e2978e26001801200683ce04a856e4a7826e13f964e0239641006c0023898f5202b8e4a590401300080d204540070008116567826a00392f60c38e2611d84462978f520dc82c20118016590807a06aa65202ba7020f495f9000c01200680960108002018805601d80060128752009805a00f80a295e8021006c07609a8006006806a003801203c81161d480da009808a0e490d600e90c249e80ba028401b01d8c260f38366006851a02c8036255858e3eb401b0f3839a002c05208d83e1001c0a60098012002801a00181be00c4007004801a01d82c200180d601a801606f81aa)) (ReplayFast.packedGroup 1 0x81811601d8002001800e4c88125001c01a0458076000800a0b08046003801e001945e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  intro h16 h56 h64 h70 h78 h85 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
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
  have good : Claims4 f s31596 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,38] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u87 Z1603 87),(zp true [21,31,38] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2328 109),(R (zp false [20,23] [46] 0 1 (by decide)) u85 85),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z163,(zb 18 1 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z163⟩,⟨Z1031,(zp true [7,26,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(zp true [28,38,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z369,(zb 42 5 (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u85 85),Z369⟩,⟨(R u56 Z1217 56),(zp true [11,28,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1994 u70 70),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2778,(zp false [3,17,51] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R Z590 u16 16),(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z590 u16 16)⟩,⟨Z1418,(zp true [14,38,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2202,(zp false [6,23] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [6,18,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z957 u23 23),(zp true [35,61] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1625,(zp true [21,38,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2382,(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),Z2382,Z2382⟩⟩,⟨⟨Z190,(zb 23 2 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z190⟩,⟨(R Z1068 u23 23),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1862,(zp true [31,37,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z402 u70 70),(zb 51 4 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z402 u70 70)⟩,⟨Z1254,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1254,Z1254⟩,⟨Z2050,(zp false [3,27] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2831 87),(zp false [3,23,27] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [19,31] [16] 1 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1442 90),(zp true [19,21,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 4 (by decide)),(zp false [6,30,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z993,(zp true [47,62] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [26,28,61] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(zp false [23,57] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z263,(m.conC 5 (by decide)),(R (zp false [17,20,39] [] 0 0 (by decide)) u85 85),Z263⟩,⟨Z1110,(zp true [7,47,61] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1885,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1885,Z1885⟩,⟨(R u56 Z2645 56),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z483 u26 26),(zb 59 1 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2067,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),Z2067,Z2067⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [3,27,54] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R Z749 u16 16)⟩,⟨Z1477,(zp true [19,31,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3171 64),(R (R (zp false [5,20,51] [] 0 0 (by decide)) u70 70) u85 85),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 11 2 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1009,(zp true [7,14,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1768,(zp true [26,47,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.2,(zp false [27,33] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 37 1 (by decide)),(zp false [17,27,33] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R u87 Z1181 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1959,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z1959,Z1959⟩,⟨bk49.2.1.2.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,47] [16] 1 0 (by decide)),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u85 85) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1383,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨(R Z2100 u120 120),(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2958,(zp false [3,39,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z815 78),(zp true [28,31] [16] 1 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u78 Z815 78)⟩,⟨Z1572,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(zp false [18,23] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3248,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk1.1.1.2.1.2.2⟩,⟨(R Z904 u26 26),(zp true [31,47] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1607 87),(zp true [21,31,61] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [20,29] [40] 1 0 (by decide)) u85 85) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z173,(zb 18 5 (by decide)),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z173⟩,⟨Z1035,(zp true [7,28,31] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 47 0 (by decide)),(R (zp false [18,20,51] [] 0 0 (by decide)) u85 85),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2012,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z2012,Z2012⟩,⟨(R Z2782 u120 120),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z602,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z602⟩,⟨Z1422,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,27] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 5 (by decide)),(zp false [6,23,24] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z962 u23 23),(zp true [37,62] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1630,(zp true [21,41,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,27] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z194,(zb 24 3 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z194⟩,⟨Z1098,(zp true [7,35,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1869,(zp true [31,37,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 5 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨(R Z1275 u26 26),(zp true [11,41,61] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2054,(zp false [3,39] [40] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u56 Z2841 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.1⟩,⟨(R u90 Z1451 90),(zp true [19,26,38] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u85 85),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 1 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨Z997,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z997,Z997⟩,⟨Z1678,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1678,Z1678⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 33 0 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1114,(zp true [7,61,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1889,(zp true [35,37,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2652,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(m.conC 0 (by decide)),(R (zp false [20,24,53] [] 0 0 (by decide)) u85 85),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2077,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),Z2077,Z2077⟩,⟨(R u56 Z2859 56),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z758,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(zp false [27,39,51] [] 0 0 (by decide)),Z758⟩,⟨(R Z1515 u94 94),(zp true [19,31,61] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3189,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z139,(zb 14 1 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z139⟩,⟨Z1017,(zp true [7,19,35] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1774,(zp true [26,61,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.1,(zp false [27,51] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 38 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(zp true [11,21,41] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1966,(zp true [38,41,61] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [20,33,39] [] 0 0 (by decide)) u85 85),bk107.1.1.2.1.1⟩,⟨Z1390,(zp true [14,31,38] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2971 u26 26),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u78 Z819 78)⟩,⟨Z1578,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk109.2.1.1.1.1,(zp false [18,27] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3260 u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk65.1.1.1.2.1⟩,⟨(R Z908 u26 26),(zp true [31,61] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u87 Z1612 87),(zp true [21,35,61] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk109.2.2.1.1.2,(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨Z178,(zb 20 1 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z178⟩,⟨Z1039,(zp true [7,31,35] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1841,(zp true [28,61,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.1.2.2.1,(zp false [30,39] [40] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z386,(m.conC 10 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),Z386⟩,⟨(R u87 Z1232 87),(zp true [11,35,41] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2021,(zp false [3,18] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R (zp false [3,20,24] [] 0 0 (by decide)) u85 85),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z612,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),(zp false [23,30,51] [] 0 0 (by decide)),Z612⟩,⟨Z1432,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1432,Z1432⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 Z3057 64),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 1 (by decide)),(zp false [6,23,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u87 Z979 87),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1640 64),(zp true [21,47,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [23,33] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z218,(zb 27 0 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z218⟩,⟨Z1102,(zp true [7,37,61] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1876,(zp true [31,38,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 54 5 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u85 85),bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1281 90),(zp true [11,47,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2058,(zp false [3,51] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [3,24,39] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [19,62] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94)⟩,⟨Z1467,(zp true [19,26,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 0 (by decide)),(R (R (zp false [9,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1001,(zp true [7,11,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.2.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z302,(zb 33 4 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z302⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨bk109.1.1.2.2.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [3,6,27] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 6 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2084,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z2084,Z2084⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z776,(zp true [26,28] [16] 1 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z776⟩,⟨Z1523,(zp true [19,35,61] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z152,(zb 14 5 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z152⟩,⟨Z1022,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z1022,Z1022⟩,⟨Z1780,(zp true [28,31,41] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.1.1,(zp false [27,57] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z354,(zb 41 0 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z354⟩,⟨(R u87 (R Z1195 u85 85) 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 (R Z1195 u85 85) 87),(R u87 (R Z1195 u85 85) 87)⟩,⟨Z1975,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u85 85),bk107.1.1.1.2.2.2⟩,⟨Z1397,(zp true [14,31,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2174,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z2174,Z2174⟩,⟨(R u90 Z2982 90),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z823,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(zp false [30,39,51] [] 0 0 (by decide)),Z823⟩,⟨Z1585,(zp true [21,26,61] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 Z3265 64),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 0 0 (by decide)),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨(R u90 Z926 90),(zp true [35,38] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1616 87),(zp true [21,37,61] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [20,51] [46] 0 1 (by decide)) u85 85),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z186,(zb 20 5 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z186⟩,⟨(R Z1063 u23 23),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1853,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z397,(zb 48 4 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z397⟩,⟨Z1239,(zp true [11,37,38] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2046,(zp false [3,23] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R Z2813 u23 23),(R (zp false [3,20,33] [] 0 0 (by decide)) u85 85),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z618,(zp true [19,26] [16] 1 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z618⟩,⟨(R Z1437 u26 26),(zp true [19,21,35] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3069 64),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 4 1 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z989,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z989,Z989⟩,⟨Z1657,(zp true [26,28,31] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2479,(zp false [23,53] [40] 1 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z250,(zb 29 1 (by decide)),(R (zp false [17,20,24] [] 0 0 (by decide)) u85 85),Z250⟩,⟨Z1106,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z1881,(zp true [31,41,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [3,5,20] [] 0 0 (by decide)) u70 70) u85 85),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z463,(zb 57 3 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),Z463⟩,⟨(R u90 Z1335 90),(zp true [14,19,26] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u56 Z2063 56),(zp false [3,57] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [3,27,33] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z724,(zp true [21,31] [16] 0 0 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z724⟩,⟨Z1471,(zp true [19,28,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(R (R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u85 85) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 4 (by decide)),(zp false [9,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1005,(zp true [7,11,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1748,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1748,Z1748⟩,⟨bk113.1.1.1.2.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 35 2 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),(zp true [11,19,28] [] 0 0 (by decide)),(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨Z1943,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1943,Z1943⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [3,6,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,28] [32] 0 1 (by decide)),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u85 85) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1361,(zp true [14,26,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2093,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z2093,Z2093⟩,⟨Z2942,(zp false [3,33,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z807 78),(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u78 Z807 78)⟩,⟨(R Z1541 u26 26),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk45.1.2.2.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3211,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z159,(zb 17 3 (by decide)),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u85 85),Z159⟩,⟨Z1027,(zp true [7,21,35] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,31,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z360,(zb 41 5 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),Z360⟩,⟨(R u87 (R Z1200 u85 85) 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨Z1990,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨Z2768,(zp false [3,17,27] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R Z586 u16 16),(zp true [11,47] [32] 0 0 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z586 u16 16)⟩,⟨Z1410,(zp true [14,37,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2178,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R u90 Z2992 90),(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,35] [16] 1 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1599,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,38] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1604,(zp true [21,31,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [20,24] [40] 1 0 (by decide)) u85 85),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z164,(zb 18 2 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z1032,(zp true [7,26,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨bk107.1.1.2.2.1.2,(zp true [28,38,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z372,(zb 44 0 (by decide)),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z372⟩,⟨(R u56 Z1219 56),(zp true [11,28,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1995 u70 70),(zp true [47,61,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,(zp false [3,18,23] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R Z591 u16 16),(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z591 u16 16)⟩,⟨Z1419,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨Z2203,(zp false [6,23] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),(R (zp false [6,20,23] [] 0 0 (by decide)) u85 85),bk65.1.1.2.2.1.2⟩,⟨(R Z958 u23 23),(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1626,(zp true [21,38,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z191,(zb 24 0 (by decide)),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z191⟩,⟨Z1095,(zp true [7,35,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1863,(zp true [31,37,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z405 u70 70),(zb 51 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z405 u70 70)⟩,⟨Z1266,(zp true [11,38,61] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2051,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨(R u87 Z2832 87),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [19,35] [32] 0 1 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1444,(zp true [19,26,28] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 5 (by decide)),(zp false [6,33,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z994,(R (zp true [59,61] [16] 1 0 (by decide)) u124 124),Z994,Z994⟩,⟨(R (R Z1674 u94 94) u128 128),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),(zp false [23,57] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(zb 31 0 (by decide)),(R (zp false [17,20,51] [] 0 0 (by decide)) u85 85),(R Z268 u14 14)⟩,⟨Z1111,(zp true [7,47,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1886,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨(R u56 Z2646 56),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 59 2 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u85 85),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),(zp true [14,19,61] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2068 56),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [3,27,57] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z750,(zp true [21,47] [16] 1 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z750⟩,⟨Z1484,(zp true [19,31,41] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3173 64),(R (R (zp false [5,20,53] [] 0 0 (by decide)) u70 70) u85 85),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 3 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1012,(zp true [7,19,21] [] 0 0 (by decide)),Z1012,Z1012⟩,⟨Z1769,(zp true [26,47,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.2.1,(zp false [27,33] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 37 3 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R u87 Z1182 87),(zp true [11,19,61] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1961,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1961,Z1961⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(R (zp false [20,30,39] [] 0 0 (by decide)) u85 85),bk43.1.1.2.1.1⟩,⟨Z1385,(zp true [14,28,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2101 u120 120),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2963,(zp false [3,39,54] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z816 78),(zp true [28,31] [32] 0 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u78 Z816 78)⟩,⟨Z1573,(zp true [19,47,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3252,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk1.1.1.2.2.2.1⟩,⟨(R Z905 u26 26),(zp true [31,47] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1608,(zp true [21,31,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [20,29] [46] 0 1 (by decide)) u85 85) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z174,(zb 19 2 (by decide)),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z174⟩,⟨Z1036,(zp true [7,28,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1833,(zp true [28,47,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 47 1 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨(R u87 Z1228 87),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2017,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z605⟩,⟨Z1423,(zp true [14,47,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70) u85 85),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(m.conC 5 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u87 Z967 87),(zp true [38,41] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u64 Z1632 64),(zp true [21,41,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 24 4 (by decide)),(R (zp false [17,18,20] [] 0 0 (by decide)) u85 85),bk1.2.2.1.2.1.2⟩,⟨Z1099,(zp true [7,37,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1873,(zp true [31,38,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 54 1 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R Z1276 u26 26),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u56 Z2055 56),(zp false [3,39] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [3,23,54] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R u78 Z698 78)⟩,⟨(R u90 Z1453 90),(zp true [19,26,47] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u85 85),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 2 (by decide)),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z998,(R (zp true [59,62] [32] 0 0 (by decide)) u124 124),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,31,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 33 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z272 u14 14)⟩,⟨Z1115,(zp true [11,14,19] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1890,(zp true [35,38,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2664,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 1 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u85 85) u94 94),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),(zp true [14,21,61] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2079,(R (R (zp false [5,20] [40] 1 0 (by decide)) u70 70) u85 85),Z2079,Z2079⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z772,(R (zp true [21,59] [32] 0 0 (by decide)) u124 124),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z772⟩,⟨(R (R Z1516 u85 85) u94 94),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z1516 u85 85) u94 94),(R (R Z1516 u85 85) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [17,20] [40] 1 0 (by decide)) u85 85),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3201,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,(zb 14 2 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z141⟩,⟨Z1018,(zp true [7,19,37] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1775,(zp true [28,31,35] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z346 87),(zb 38 2 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),(zp true [11,21,47] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1967,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1967,Z1967⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,19] [16] 1 0 (by decide)),(R (zp false [20,33,51] [] 0 0 (by decide)) u85 85),bk107.1.1.2.1.2.1⟩,⟨Z1391,(zp true [14,31,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2972 u26 26),(zp false [3,51,57] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z820,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z820⟩,⟨Z1579,(zp true [19,61,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.1.2,(zp false [18,27] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3261 u128 128),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨(R u90 Z920 90),(zp true [31,62] [16] 1 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u87 Z1613 87),(zp true [21,35,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z179,(zb 20 2 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z179⟩,⟨Z1040,(zp true [7,31,37] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1847,(zp true [31,35,37] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z387,(zb 47 5 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z387⟩,⟨(R u87 Z1233 87),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2032,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),Z2032,Z2032⟩,⟨Z2787,(R (zp false [3,20,27] [] 0 0 (by decide)) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z615,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [23,30,53] [] 0 0 (by decide)),Z615⟩,⟨Z1433,(zp true [14,61,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3063 64),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 2 (by decide)),(zp false [6,24,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u87 Z980 87),(zp true [38,61] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1643 64),(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2435,(zp false [23,33] [46] 0 1 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 27 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1103,(zp true [7,37,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1877,(zp true [31,41,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 9 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2059 56),(zp false [3,53] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2846 56),(zp false [3,24,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [21,26] [16] 1 0 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1468,(zp true [19,28,31] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u107 Z2241 107),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u85 85),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 1 (by decide)),(R (zp false [9,20,30] [] 0 0 (by decide)) u85 85),bk1.2.1.2.1.1⟩,⟨Z1002,(zp true [7,11,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1731,(zp true [26,35,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z305,(zb 33 5 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z305⟩,⟨(R (R Z1143 u85 85) u94 94),(zp true [11,14,61] [] 0 0 (by decide)),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨bk109.1.1.2.1.2,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2677 u120 120),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),(zb 62 5 (by decide)),(R (zp false [20,27,54] [] 0 0 (by decide)) u85 85),(R u90 Z501 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,26,38] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z804 78),(zp true [26,28] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u78 Z804 78)⟩,⟨Z1528,(zp true [19,35,62] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z154,(zb 17 0 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u85 85),Z154⟩,⟨Z1024,(zp true [7,19,61] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1781,(zp true [28,31,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(zp false [27,57] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z356,(zb 41 1 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),Z356⟩,⟨(R u87 (R Z1196 u85 85) 87),(zp true [11,26,28] [] 0 0 (by decide)),(R u87 (R Z1196 u85 85) 87),(R u87 (R Z1196 u85 85) 87)⟩,⟨Z1981,(zp true [38,61,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2749 56),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z559,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z559⟩,⟨Z1407,(zp true [14,31,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2175,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),Z2175,Z2175⟩,⟨Z2989,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z828,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(zp false [30,39,53] [] 0 0 (by decide)),Z828⟩,⟨Z1588,(zp true [21,26,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.1.1.2,(zp false [18,33] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 0 (by decide)),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨(R u90 Z927 90),(zp true [35,41] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,(zp true [21,37,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk109.2.1.2.1.2,(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z187,(zb 21 4 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z187⟩,⟨(R Z1064 u23 23),(zp true [7,31,61] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1856,(zp true [31,35,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z398,(zb 48 5 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),Z398⟩,⟨Z1241,(zp true [11,37,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2047,(zp false [3,24] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2827,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),Z2827,Z2827⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,26] [32] 0 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R Z1439 u26 26),(zp true [19,21,47] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3070 64),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 5 0 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z990,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z990,Z990⟩,⟨Z1659,(zp true [26,28,37] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨(R Z2482 u128 128),(zp false [23,53] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z251,(zb 29 2 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u85 85),Z251⟩,⟨Z1107,(zp true [7,41,61] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1882,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2626,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z474,(zb 57 4 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u85 85),Z474⟩,⟨(R u90 Z1336 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2064,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Z2064,Z2064⟩,⟨(R u56 Z2850 56),(zp false [3,27,39] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [21,31] [32] 0 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z746 u16 16)⟩,⟨Z1473,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1473,Z1473⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3153,(R (R (zp false [5,20,30] [] 0 0 (by decide)) u70 70) u85 85),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 5 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1006,(zp true [7,14,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1754,(zp true [26,38,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z332 87),(zb 35 3 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1950,(zp true [37,41,61] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2681,(zp false [3,6,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,31] [16] 1 0 (by decide)),(R (R (zp false [20,29,51] [] 0 0 (by decide)) u85 85) u94 94),(R u90 Z505 90)⟩,⟨Z1362,(zp true [14,26,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2096 u120 120),(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,(zp false [3,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z810,(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z810⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [19,37,61] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3215 64),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨Z160,(zb 17 4 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u85 85),Z160⟩,⟨Z1028,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z363,(zb 42 0 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),Z363⟩,⟨Z1201,(zp true [11,26,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z1991 u70 70),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2769,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(zp false [23,27,33] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1411,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1411,Z1411⟩,⟨Z2179,(zp false [6,18] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨(R Z2993 u124 124),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1600 87),(zp true [21,28,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 64),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.2.1⟩,⟨Z883,(zp true [31,41] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1605,(zp true [21,31,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.2.2.1.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z165,(zb 18 3 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z165⟩,⟨Z1033,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1033,Z1033⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zb 44 1 (by decide)),(R (zp false [18,20,30] [] 0 0 (by decide)) u85 85),(R Z375 u16 16)⟩,⟨(R u56 Z1220 56),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1996,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z1996,Z1996⟩,⟨Z2780,(zp false [3,18,24] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z596,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z596⟩,⟨Z1420,(zp true [14,41,61] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2204,(zp false [6,24] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 0 4 (by decide)),(R (R (zp false [6,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R Z959 u23 23),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1627,(zp true [21,41,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,24] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z192,(zb 24 1 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z192⟩,⟨Z1096,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1864,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1864,Z1864⟩,⟨bk49.2.1.1.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z406,(zb 53 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z406⟩,⟨Z1267,(zp true [11,41,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u56 Z2052 56),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2833 87),(zp false [3,23,33] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [19,38] [32] 0 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1445,(zp true [19,26,31] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 4 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z995,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z995,Z995⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk49.1.1.1.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 31 4 (by decide)),(R (zp false [17,20,53] [] 0 0 (by decide)) u85 85),(R Z269 u14 14)⟩,⟨Z1112,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1887,(zp true [31,61,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2647 56),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 8 (by decide)),(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),(zp true [14,19,62] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u56 Z2069 56),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z752,(zp true [21,47] [32] 0 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),Z752⟩,⟨(R (R Z1513 u85 85) u94 94),(zp true [19,31,47] [] 0 0 (by decide)),(R (R Z1513 u85 85) u94 94),(R (R Z1513 u85 85) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3176,(R (R (zp false [5,20,54] [] 0 0 (by decide)) u70 70) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 5 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1015,(zp true [7,19,28] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨Z1770,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z1770,Z1770⟩,⟨bk113.1.1.2.1.2.1,(zp false [27,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zb 37 5 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1183 87),(zp true [11,19,62] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1962,(zp true [37,61,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,30,51] [] 0 0 (by decide)) u85 85),bk43.1.1.1.2.2.1⟩,⟨Z1388,(zp true [14,28,62] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2968 u26 26),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z817 78),(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u78 Z817 78)⟩,⟨Z1575,(zp true [19,47,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,24] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3255,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 64),(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),(R u1 Z18 1)⟩,⟨Z906,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z906,Z906⟩,⟨(R u87 Z1609 87),(zp true [21,35,37] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.2.1.1.1,(R (zp false [20,30] [40] 1 0 (by decide)) u85 85),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z176,(zb 19 3 (by decide)),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z176⟩,⟨Z1037,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z1837,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z384,(zb 47 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z384⟩,⟨(R u87 Z1229 87),(zp true [11,31,61] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,(zp false [3,17] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R Z2784 u120 120),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z608,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z608⟩,⟨Z1430,(zp true [14,47,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [6,23,33] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u87 Z968 87),(zp true [38,47] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1636,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1636,Z1636⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 1 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1100,(zp true [7,37,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1874,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1874,Z1874⟩,⟨bk113.2.1.2.1.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 2 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R Z1278 u26 26),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2056,(zp false [3,39] [46] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u56 Z2843 56),(zp false [3,24,27] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R Z1464 u124 124),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 7 3 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u85 85),(R Z87 u70 70)⟩,⟨Z999,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 33 2 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1121,(zp true [11,14,31] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨bk45.1.1.2.2.1,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2670,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z496 78),(zb 61 1 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u85 85),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,21,62] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2080,(R (R (zp false [5,20] [46] 0 1 (by decide)) u70 70) u85 85),Z2080,Z2080⟩,⟨Z2893,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z773,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z773⟩,⟨(R (R Z1517 u85 85) u94 94),(zp true [19,35,37] [] 0 0 (by decide)),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3205 u128 128),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z146,(zb 14 3 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z146⟩,⟨Z1019,(zp true [7,19,38] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1778,(zp true [28,31,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.1,(zp false [27,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z348,(zb 38 3 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z348⟩,⟨(R u87 Z1193 87),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,(zp true [38,47,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2731 u85 85),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u85 85),bk107.1.1.1.2.1.2⟩,⟨Z1392,(zp true [14,31,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2978,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z2978,Z2978⟩⟩,⟨⟨Z821,(zp true [28,41] [32] 0 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z821⟩,⟨Z1582,(zp true [21,26,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨(R u90 Z923 90),(zp true [31,62] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1614,(zp true [21,37,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk109.2.1.2.2.1,(R (zp false [20,39] [46] 0 1 (by decide)) u85 85),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z183,(zb 20 3 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z183⟩,⟨Z1041,(zp true [7,31,41] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1849,(zp true [31,35,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z389,(zb 48 1 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),Z389⟩,⟨(R u87 Z1235 87),(zp true [11,35,61] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2043,(R (zp false [3,20] [46] 0 1 (by decide)) u85 85),Z2043,Z2043⟩,⟨(R u56 Z2793 56),(R (R (zp false [3,20,29] [] 0 0 (by decide)) u85 85) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z616,(zp true [14,61] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z616⟩,⟨(R Z1434 u26 26),(zp true [19,21,28] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2225 43),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3065 64),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 4 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨(R u87 Z981 87),(zp true [38,62] [32] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1646 u16 16),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2457 u16 16),(zp false [23,39] [40] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 27 3 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1104,(zp true [7,38,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1879,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z455,(zb 57 0 (by decide)),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u85 85) u94 94),Z455⟩,⟨(R u90 Z1284 90),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u56 Z2061 56),(zp false [3,53] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2847 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [21,28] [16] 1 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1469,(zp true [19,28,38] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨Z2242,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2242,Z2242⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [5,20,24] [] 0 0 (by decide)) u70 70) u85 85),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1003,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1003,Z1003⟩,⟨Z1742,(zp true [26,37,61] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(zp false [24,54] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,(zb 35 0 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z309⟩,⟨(R (R Z1144 u70 70) u85 85),(zp true [11,19,21] [] 0 0 (by decide)),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨bk109.1.1.2.2.2.2,(zp true [35,61,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2678 u124 124),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [59] [16,32] 0 1 (by decide)) u124 124),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u85 85) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,26,47] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2088,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),Z2088,Z2088⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z805 78),(zp true [26,31] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u78 Z805 78)⟩,⟨Z1534,(zp true [19,37,38] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3209 u94 94),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z156,(zb 17 1 (by decide)),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u85 85) u94 94),Z156⟩,⟨Z1025,(zp true [7,19,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1782,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨Z2522,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z357,(zb 41 3 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z357⟩,⟨(R u87 (R Z1197 u85 85) 87),(zp true [11,26,31] [] 0 0 (by decide)),(R u87 (R Z1197 u85 85) 87),(R u87 (R Z1197 u85 85) 87)⟩,⟨Z1983,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1983,Z1983⟩,⟨(R u56 Z2750 56),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,(zp true [11,31] [32] 0 1 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z565⟩,⟨Z1408,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨Z2176,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨(R u90 Z2990 90),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z830,(zp true [28,61] [32] 0 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z830⟩,⟨Z1591,(zp true [21,28,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,33] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3267 64),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 1 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z932,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),Z932,Z932⟩,⟨(R u87 Z1618 87),(zp true [21,38,47] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z188,(zb 23 0 (by decide)),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z188⟩,⟨(R Z1065 u23 23),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1858,(zp true [31,35,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.1.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z399,(zb 51 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z399⟩,⟨Z1244,(zp true [11,37,61] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2048,(zp false [3,24] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R (zp false [3,20,51] [] 0 0 (by decide)) u85 85),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,28] [16] 1 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1440 90),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.1.1,(zp false [9,27] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3076,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 2 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z991,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z991,Z991⟩,⟨Z1668,(zp true [26,28,47] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2483,(zp false [23,54] [40] 1 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z259,(zb 29 3 (by decide)),(R (R (zp false [17,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z259⟩,⟨Z1108,(zp true [7,41,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1883,(zp true [31,47,61] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2628,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 2 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(zp true [14,19,31] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u56 Z2065 56),(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [3,27,51] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [21,35] [16] 1 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z747 u16 16)⟩,⟨Z1474,(zp true [19,28,61] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3158,(R (R (zp false [5,20,33] [] 0 0 (by decide)) u70 70) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 0 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1007,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨Z1755,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z334 87),(zb 35 5 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1179 87),(zp true [11,19,41] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1955,(zp true [37,41,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,9,20] [] 0 0 (by decide)) u85 85),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z512,(zp true [7,31] [32] 0 1 (by decide)),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u85 85) u94 94),Z512⟩,⟨Z1365,(zp true [14,28,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2098 u120 120),(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2949,(zp false [3,33,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z813,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z813⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [18,20] [40] 1 0 (by decide)) u85 85),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3220 64),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z161,(zb 17 5 (by decide)),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z1029,(zp true [7,21,61] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨bk43.1.1.2.2.2.2,(zp true [28,35,61] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z365,(zb 42 2 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z365⟩,⟨Z1213,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1213,Z1213⟩,⟨(R Z1992 u70 70),(zp true [41,61,62] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,(zp false [3,17,33] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [23,27,39] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨Z1412,(zp true [14,37,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2196,(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),Z2196,Z2196⟩,⟨Z2999,(R (R (zp false [5,9,20] [] 0 0 (by decide)) u70 70) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,37] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1601,(zp true [21,31,35] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.1.2.1.1.2,(zp false [18,57] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3271 64),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk1.1.1.2.1.2.1⟩,⟨Z899,(zp true [31,41] [32] 0 1 (by decide)),Z899,Z899⟩,⟨(R u87 Z1606 87),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u85 85),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z172,(zb 18 4 (by decide)),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z172⟩,⟨Z1034,(zp true [7,26,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(m.conC 4 (by decide)),(R (zp false [18,20,33] [] 0 0 (by decide)) u85 85),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(zp true [11,31,35] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,(R (zp false [20] [40,46] 0 1 (by decide)) u85 85),Z2006,Z2006⟩,⟨(R Z2781 u120 120),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z599,(zp true [14,31] [16] 1 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z599⟩,⟨Z1421,(zp true [14,41,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2206,(zp false [6,27] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 4 (by decide)),(R (zp false [6,20,39] [] 0 0 (by decide)) u85 85),bk65.1.2.1.1.1⟩,⟨Z960,(zp true [37,61] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u64 Z1629 64),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,27] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z193,(zb 24 2 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z193⟩,⟨Z1097,(zp true [7,35,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1866,(zp true [31,37,61] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.1.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 4 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1273,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1273,Z1273⟩,⟨Z2053,(zp false [3,30] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R Z2834 u120 120),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [19,47] [16] 1 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.2⟩,⟨(R u90 Z1450 90),(zp true [19,26,37] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 7 0 (by decide)),(zp false [6,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z996,(R (zp true [59,62] [16] 0 0 (by decide)) u124 124),Z996,Z996⟩,⟨(R (R Z1677 u94 94) u128 128),(zp true [26,31,47] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk49.1.1.1.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z270,(m.conC 11 (by decide)),(R (zp false [17,20,54] [] 0 0 (by decide)) u85 85),Z270⟩,⟨Z1113,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1888,(zp true [35,37,38] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2648,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),(zb 59 5 (by decide)),(R (zp false [20,24,51] [] 0 0 (by decide)) u85 85),(R u78 Z486 78)⟩,⟨(R u90 Z1348 90),(zp true [14,21,31] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2076,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z756,(R (zp true [21,59] [16] 0 0 (by decide)) u124 124),(zp false [27,33,51] [] 0 0 (by decide)),Z756⟩,⟨(R (R Z1514 u85 85) u94 94),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1514 u85 85) u94 94),(R (R Z1514 u85 85) u94 94)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3183,(R (R (zp false [5,20,57] [] 0 0 (by decide)) u70 70) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 0 (by decide)),(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u85 85),bk65.2.1.1.1.2.1⟩,⟨Z1016,(zp true [7,19,31] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1772,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨bk113.1.1.2.1.1,(zp false [27,51] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 38 0 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1184 87),(zp true [11,21,31] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1964,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,61] [32] 0 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u85 85),bk107.1.1.1.1.1⟩,⟨Z1389,(zp true [14,31,35] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2970 u26 26),(zp false [3,51,53] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z818 78),(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u78 Z818 78)⟩,⟨Z1576,(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨bk109.1.2.2.2.1,(zp false [18,24] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1611,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1611,Z1611⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [20,30] [46] 0 1 (by decide)) u85 85),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z177,(zb 20 0 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z177⟩,⟨Z1038,(zp true [7,28,62] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1840,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨bk113.1.2.1.2.2.2,(zp false [30,33] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z385,(zb 47 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z385⟩,⟨(R u87 Z1230 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,(zp false [3,18] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2785,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),Z2785,Z2785⟩⟩,⟨⟨Z611,(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),Z611⟩,⟨Z1431,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3047 u124 124),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 0 (by decide)),(zp false [6,23,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u87 Z969 87),(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1638 64),(zp true [21,47,61] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [23,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 2 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1101,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨Z1875,(zp true [31,38,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(m.conC 3 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.2.2.1.2.2⟩,⟨(R Z1279 u26 26),(zp true [11,47,61] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u56 Z2057 56),(zp false [3,39] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [19,61] [32] 0 1 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1466,(zp true [19,26,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zb 7 5 (by decide)),(R (zp false [9,20,24] [] 0 0 (by decide)) u85 85),Z88⟩,⟨Z1000,(zp true [61,62] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z300,(zb 33 3 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z300⟩,⟨Z1134,(zp true [11,14,35] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk109.1.1.2.1.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [3,6,23] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(m.conC 7 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u85 85),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,26,28] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2082,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z774,(zp true [21,61] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z774⟩,⟨Z1521,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1521,Z1521⟩,⟨bk107.2.1.2.1.1,(zp false [17,27] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z147,(zb 14 4 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z147⟩,⟨Z1020,(zp true [7,19,47] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1779,(zp true [28,31,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.2,(zp false [27,54] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z353,(zb 38 5 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z353⟩,⟨(R u87 Z1194 87),(zp true [11,21,61] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1972,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z1972,Z1972⟩,⟨Z2734,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u85 85),bk107.1.1.1.2.2.1⟩,⟨Z1393,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1393,Z1393⟩,⟨Z2155,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨(R u90 Z2979 90),(R (R (zp false [5,6,20] [] 0 0 (by decide)) u70 70) u85 85),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z822,(zp true [28,47] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z822⟩,⟨Z1584,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨bk109.2.1.1.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3263,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R u90 Z924 90),(zp true [35,37] [16] 1 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1615 87),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 20 4 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z184⟩,⟨Z1051,(zp true [7,31,47] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1850,(zp true [31,35,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z396,(zb 48 2 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),Z396⟩,⟨Z1238,(zp true [11,35,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2044,(zp false [3,23] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2795 56),(R (zp false [3,20,30] [] 0 0 (by decide)) u85 85),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z617,(zp true [14,62] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z617⟩,⟨(R Z1435 u26 26),(zp true [19,21,31] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3067,(R (R (zp false [5,17,20] [] 0 0 (by decide)) u70 70) u85 85),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 5 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z986,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z986,Z986⟩,⟨Z1656,(zp true [21,61,62] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2476,(zp false [23,51] [46] 0 1 (by decide)),Z2476,Z2476⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(zb 29 0 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1105,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z1880,(zp true [31,41,61] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z459,(zb 57 2 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),Z459⟩,⟨Z1306,(zp true [11,61,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2062,(zp false [3,54] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [3,27,30] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(zp true [21,28] [32] 0 1 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1470,(zp true [19,28,41] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u85 85),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 9 3 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1004,(zp true [7,11,61] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1746,(zp true [26,38,47] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 35 1 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),(zp true [11,19,26] [] 0 0 (by decide)),(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨bk109.1.1.2.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [20,29,33] [] 0 0 (by decide)) u85 85) u94 94),(R u78 Z503 78)⟩,⟨Z1360,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2090,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z806 78),(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u78 Z806 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [19,37,47] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R Z2294 u124 124),(zp false [17,51] [46] 0 1 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z158,(zb 17 2 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u85 85),Z158⟩,⟨Z1026,(zp true [7,21,31] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1784,(zp true [28,31,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z359,(zb 41 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z359⟩,⟨(R u87 (R Z1198 u85 85) 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 (R Z1198 u85 85) 87),(R u87 (R Z1198 u85 85) 87)⟩,⟨Z1986,(zp true [41,47,61] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2759,(zp false [3,17,18] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z579,(zp true [11,38] [32] 0 1 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),Z579⟩,⟨Z1409,(zp true [14,35,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2177,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u90 Z2991 90),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,62] [32] 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1594 u23 23),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.1.2.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3268 64),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 1 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z936,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z936,Z936⟩,⟨Z1621,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [20,54] [46] 0 1 (by decide)) u85 85),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z189,(zb 23 1 (by decide)),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z189⟩,⟨Z1067,(zp true [7,35,37] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1859,(zp true [31,37,38] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2575,(zp false [33,57] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z400 u70 70),(zb 51 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z400 u70 70)⟩,⟨(R Z1253 u120 120),(zp true [11,37,62] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2049,(zp false [3,27] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2830,(zp false [3,23,24] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [19,28] [32] 0 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1441 90),(zp true [19,21,61] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,30] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3105,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 3 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z992,(zp true [47,61] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R Z1672 u94 94),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2484 u128 128),(zp false [23,54] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z260,(zb 30 0 (by decide)),(R (zp false [17,20,30] [] 0 0 (by decide)) u85 85),Z260⟩,⟨Z1109,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1884,(zp true [31,47,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2640 56),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z481 u14 14),(zb 59 0 (by decide)),(R (zp false [20,23,54] [] 0 0 (by decide)) u85 85),(R Z481 u14 14)⟩,⟨(R u90 Z1341 90),(zp true [14,19,35] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2066 56),(R (R (zp false [5,15] [40] 1 0 (by decide)) u16 16) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2853 56),(zp false [3,27,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [21,37] [16] 1 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z748 u16 16)⟩,⟨Z1475,(zp true [19,28,62] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3169 64),(R (R (zp false [5,20,39] [] 0 0 (by decide)) u70 70) u85 85),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 1 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1008,(zp true [7,14,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1756,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 37 0 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z335⟩,⟨(R u87 Z1180 87),(zp true [11,19,47] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1956,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [20,29,54] [] 0 0 (by decide)) u85 85) u94 94),bk43.1.1.1.1.1⟩,⟨Z1371,(zp true [14,28,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2099 u120 120),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2952,(zp false [3,39,51] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u78 Z814 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [19,38,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk45.1.2.1.2.1,(R (zp false [18,20] [46] 0 1 (by decide)) u85 85),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3237,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z162,(zb 18 0 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z162⟩,⟨Z1030,(zp true [7,21,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨bk43.1.1.2.2.2.1,(zp true [28,37,61] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z366,(zb 42 3 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),Z366⟩,⟨(R u56 Z1216 56),(zp true [11,26,61] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1993 u70 70),(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2777,(zp false [3,17,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z589,(zp true [11,61] [32] 0 1 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z589⟩,⟨Z1413,(zp true [14,38,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2201,(R (zp false [6,20] [46] 0 1 (by decide)) u85 85),Z2201,Z2201⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1602,(zp true [21,31,37] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.2.1.2.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
