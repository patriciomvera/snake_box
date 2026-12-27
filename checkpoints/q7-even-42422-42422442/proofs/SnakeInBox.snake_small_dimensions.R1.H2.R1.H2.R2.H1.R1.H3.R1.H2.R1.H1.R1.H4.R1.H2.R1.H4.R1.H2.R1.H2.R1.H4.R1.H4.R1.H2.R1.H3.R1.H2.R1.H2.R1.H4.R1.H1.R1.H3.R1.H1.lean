import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s39312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 6936741458422261956616) (lf 57349)) (node (lf 10551960982613777399830) (lf 1116999921649516590) (lf 936838887815643172) (lf 10551960982613777399830)) (node (lf 140200551768223) (lf 9371873814539030609944) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925351) (lf 1117005965339246636) (lf 1925351) (lf 1925351))) (node (node (lf 40134926082057) (lf 3490133) (lf 6936723446222775697420) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 1117009266760155220) (lf 8707709972986590625834) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 954863182198259740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 136347495530548) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365063) (lf 878285499884830736) (lf 8781451897892126474254) (lf 87420906365063)) (node (lf 34637904994319) (lf 7379481334988652527632) (lf 34637904994319) (lf 34637904994319)) (node (lf 696403) (lf 1144001175226843166) (lf 696403) (lf 696403)) (node (lf 64328208916533) (lf 9372062998708729348180) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46732801155093) (lf 123158389325852) (lf 1062939682751217700) (lf 46732801155093)) (node (lf 34638307680295) (lf 7822131139562495524888) (lf 34638307680295) (lf 34638307680295)) (node (lf 778333) (lf 1008898681950650408) (lf 778333) (lf 778333)) (node (lf 1148555359906676926) (lf 116009617195046) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1204363) (lf 3277107) (lf 9002857859474782650376) (lf 1204363)) (node (lf 123705863954585) (lf 116561319460916) (lf 8707718976887310499876) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1008893184392282140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1144009971319865390) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 1044912086343614476) (lf 7379454317793297612932)) (node (lf 15637749927) (lf 9371630615761105649680) (lf 882808885621522480) (lf 15637749927)) (node (lf 44535388872717) (lf 116553870311452) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1144014369366425654) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574514024582) (lf 1116999919636250640) (lf 855771900063236116) (lf 7600842271574514024582)) (node (lf 131403384971407) (lf 819734300911386640) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117540287063797563540) (lf 1116979577060163614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 1004392886252634124) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 1144021518340046878) (lf 1062942981286101034) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 83566776385560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9371954888128416448552) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 116011227922480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3195197) (lf 666609713886167052) (lf 9463472261)) (node (lf 1351717) (lf 1008913531129298998) (lf 7010564480006927826982) (lf 1351717)) (node (lf 13893181639) (lf 100059182366748) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 7822347324439237607470) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3309933) (lf 7674728317161321299980) (lf 11476885643)) (node (lf 128654538793122) (lf 711647908914774032) (lf 7010609522600271380530) (lf 128654538793122)) (node (lf 100948774286038799349235726) (lf 756691602306826270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 116553870311482) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605734408) (lf 819744752580083736) (lf 765693303735009300) (lf 10035389090457605734408)) (node (lf 1369121227842879504) (lf 9371846788543219826704) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2023641) (lf 927833887449907240) (lf 2023641) (lf 2023641)) (node (lf 16712016089) (lf 950352989795991572) (lf 16712016089) (lf 16712016089))) (node (node (lf 10330573011789929414664) (lf 107214597963820) (lf 936852087324147772) (lf 10330573011789929414664)) (node (lf 67624059232307) (lf 819738698689445912) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241755165) (lf 116553870114860) (lf 6241755165) (lf 6241755165)) (node (lf 3358995) (lf 720654014831771656) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 1044923083876270092) (lf 4764852231)) (node (lf 30239724216359) (lf 927851487487967304) (lf 855777391849898026) (lf 30239724216359)) (node (lf 57729796874249) (lf 1008901980485435420) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1144014369366392884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9664831626) (lf 3449251) (lf 1062937482520002574) (lf 9664831626)) (node (lf 59926672416805) (lf 9150341744470226436112) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 954849988058644510) (lf 53331750412305) (lf 53331750412305)) (node (lf 130857723298000) (lf 9150539933640156676168) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422724115) (lf 10939105308) (lf 7010609506107596963860) (lf 3422724115)) (node (lf 1089971177395601554) (lf 83565836730392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 92362869473320) (lf 6510288969) (lf 6510288969)) (node (lf 137455329968348) (lf 130856850292846) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3959660571) (lf 136347495456812) (lf 7674593222366639472676) (lf 3959660571)) (node (lf 34638576082975) (lf 83567984459800) (lf 34638576082975) (lf 34638576082975)) (node (lf 1013431976714764496) (lf 123151745237036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 882793497022201864) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 846751500763267080) (lf 155655)) (node (lf 88521357615247) (lf 107214597963828) (lf 1098968476816900132) (lf 88521357615247)) (node (lf 1564833) (lf 9150593950447406153752) (lf 1564833) (lf 1564833)) (node (lf 1990891) (lf 1144030862041055276) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3424599) (lf 6567806579146423091212) (lf 110511187370119)) (node (lf 57727112241189) (lf 1144050657881211000) (lf 8707718980185845383210) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 5100748828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 1117005965339246644) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 89619861700624) (lf 8560136005003482988558) (lf 113810124972175)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 8264961087021922041886) (lf 1728707) (lf 1728707)) (node (lf 13724904574675183108148) (lf 1004392885984198664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840616371454885892) (lf 107212987269150) (lf 801732003874881574) (lf 83418980840616371454885892)) (node (lf 11437512780695877238806) (lf 756688303235072024) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778267) (lf 7600959370658021179432) (lf 778267) (lf 778267)) (node (lf 25770836088) (lf 122606955397162) (lf 25770836088) (lf 25770836088)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8560226073697495678984) (lf 1597587)) (node (lf 10805780625) (lf 123158389325876) (lf 765703199339659302) (lf 10805780625)) (node (lf 117111478853765) (lf 783718697226534940) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 9150404811357684154414) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3162467) (lf 6936777489418304241676) (lf 1006739467)) (node (lf 128104447385737) (lf 783705503086903312) (lf 1071960072789655600) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 954876376337989660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194860933164) (lf 1116992771199696950) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44531361898509) (lf 83567380234264) (lf 1071944682177413140) (lf 44531361898509)) (node (lf 131404458745999) (lf 7822239221555506102288) (lf 131404458745999) (lf 131404458745999)) (node (lf 778329) (lf 8265096195010743402526) (lf 778329) (lf 778329)) (node (lf 17114783987) (lf 950362884863918092) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671562903) (lf 107213658423336) (lf 103364830920752) (lf 10671562903)) (node (lf 12282306713) (lf 954846689523761176) (lf 12282306713) (lf 12282306713)) (node (lf 2056403) (lf 900815587817930796) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 1044951124644003900) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 7674512144379207122956) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 1144021519950659638) (lf 9002812839971183280166) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 113254932512796) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 9150539919346505515054) (lf 7449927751) (lf 7449927751))) (node (node (lf 42332338626571) (lf 3260783) (lf 9003074034455920082956) (lf 42332338626571)) (node (lf 26941055131685) (lf 7822131135164449013776) (lf 8707718984583891894322) (lf 26941055131685)) (node (lf 131405532717199) (lf 7600815249972386922526) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 954876376337989690) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417992841) (lf 900827138058944536) (lf 7674611227969055965204) (lf 88520417992841)) (node (lf 32439284441139) (lf 1143993478645645328) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728663) (lf 1144006672784916520) (lf 1728663) (lf 1728663)) (node (lf 2089211) (lf 116009886548010) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 5100634147) (lf 1044939577892864062) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 927825091356950552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 100059450884140) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 720657313366704136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 6125057699778824273932) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 1144024269602144328) (lf 1062942977795948586) (lf 88858040197222780681601030)) (node (lf 99135754527527676485861384) (lf 3892740124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757368004648) (lf 116553870164020) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43431850270731) (lf 3219847) (lf 6936714440123032567822) (lf 43431850270731)) (node (lf 33538124849165) (lf 819734300642869264) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750363153) (lf 783713200071098398) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 1117005965339246668) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 4496719900) (lf 7674701299961603538964) (lf 12013723795)) (node (lf 29140480991253) (lf 83566776254488) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 954855485616848936) (lf 5973286937) (lf 5973286937)) (node (lf 1126034063100707004) (lf 116009482977316) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10671579283) (lf 95668450787374) (lf 6936741473815424745508) (lf 10671579283)) (node (lf 69823216672815) (lf 1116976278525132824) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 927851479636181036) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 738665108900970504) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 6936777487219280986120) (lf 1138821)) (node (lf 105014031999119) (lf 109964249595956) (lf 8707664933691781955620) (lf 105014031999119)) (node (lf 581699) (lf 86864371630108) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 819750793317351470) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3359067) (lf 8560054939110678544396) (lf 110510650499205)) (node (lf 26940786647049) (lf 684626311150501904) (lf 8707908131370195288106) (lf 26940786647049)) (node (lf 5167996939) (lf 139646432919580) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 1144030862041055284) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911367) (lf 107212047810576) (lf 8781505941087655018510) (lf 96217938911367)) (node (lf 61026049777679) (lf 79168729939984) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 954849988058759198) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 950373879711924232) (lf 16712114389) (lf 16712114389))) (node (node (lf 954846693886673028) (lf 878301993499017246) (lf 1071947981517602854) (lf 954846693886673028)) (node (lf 12282388631) (lf 756688305382555672) (lf 12282388631) (lf 12282388631)) (node (lf 614427) (lf 954855485617045544) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 950367284923760682) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 720654015100207116) (lf 1409359877)) (node (lf 303139) (lf 139651063988276) (lf 801731996492890150) (lf 303139)) (node (lf 1026930679425286276) (lf 92364077334556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 954858784151781422) (lf 15638241477) (lf 15638241477))) (node (node (lf 80396297311661228071944203) (lf 3178857) (lf 7231970430594467725324) (lf 80396297311661228071944203)) (node (lf 32438747504683) (lf 900799095143366672) (lf 1062953972912341040) (lf 32438747504683)) (node (lf 1695823) (lf 1008922871206674460) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 9150539923744552026166) (lf 1941733) (lf 1941733))) (node (node (lf 26939175837705) (lf 89620398571544) (lf 6567779561946705330196) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 79169937948688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 680007) (lf 9371954882630858309662) (lf 680007) (lf 680007)) (node (lf 16577781943) (lf 1071972719187050508) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546503) (lf 927848736896958504) (lf 127554087092272) (lf 10671546503)) (node (lf 2039961) (lf 783709901536215064) (lf 2039961) (lf 2039961)) (node (lf 2056347) (lf 1008901980485435436) (lf 2056347) (lf 2056347)) (node (lf 3178765) (lf 720652915320127496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 747685508469276684) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 116561319460922) (lf 8560136018197622521894) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 139646432804892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 9372062977818008420398) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3178869) (lf 747685508603494414) (lf 42334217707533)) (node (lf 33538124898341) (lf 6420223621556246741008) (lf 8560172059089269456956) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 9371702681051725103134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 1117015860944044090) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 1008913529116033048) (lf 846758097833033748) (lf 114908697043081)) (node (lf 92484965266054652776169490) (lf 8265096187314162008080) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1630359) (lf 7379481348182792060968) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 10738196528) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268876937) (lf 113260637044780) (lf 1062963872007028816) (lf 10268876937)) (node (lf 33539064504349) (lf 1143997876691959832) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 954863182198259756) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 7010429355525432049672) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 6936714439023520940044) (lf 13356032135)) (node (lf 100617059377319) (lf 123158389325900) (lf 7010564482205951082538) (lf 100617059377319)) (node (lf 119311039013061) (lf 116553870114844) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757233557544) (lf 109956263641140) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 43433863553039) (lf 3408255) (lf 6567806580245934718990) (lf 43433863553039)) (node (lf 1433647) (lf 927820693310373904) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 819741997224329246) (lf 15101206735) (lf 15101206735)) (node (lf 16846348531) (lf 1117015860944044108) (lf 16846348531) (lf 16846348531))) (node (node (lf 15944596496403) (lf 10939219996) (lf 747687708834709540) (lf 15944596496403)) (node (lf 64325524299813) (lf 954846689523630104) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885013) (lf 819747495050919976) (lf 16711885013) (lf 16711885013)) (node (lf 8523800687) (lf 950362886474530852) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478020865789331144716) (lf 95668450836526) (lf 8560054952304818077732) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 9150485864056349065240) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 1144024264971190316) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 9002749773083725561864) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 7674692286165279014920) (lf 1138823)) (node (lf 8191210140627843072142) (lf 113262784528436) (lf 7674692301558441803812) (lf 8191210140627843072142)) (node (lf 1613893) (lf 86865311154204) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 927837185984856110) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3539291) (lf 846753699786522636) (lf 110512261177481)) (node (lf 11342766245) (lf 684626312090026000) (lf 1062947375842476080) (lf 11342766245)) (node (lf 1053955576127045770) (lf 1008916274136809500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 900819985864540214) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 765699907515662356) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 954842291477315600) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 7822320294045380313118) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 87970326142988) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558434312324) (lf 927848736225869854) (lf 855777398426681386) (lf 116558434312324)) (node (lf 16577388711) (lf 9371702677753190219800) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 9371873823335123632168) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 103359663538224) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 7674485122781442850828) (lf 4630618117)) (node (lf 1351843) (lf 107214598144054) (lf 1044926379994775590) (lf 1351843)) (node (lf 5302198343) (lf 1116985074618007580) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 7822320302841473335342) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3342697) (lf 8781496932788888633356) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 1008885487810871312) (lf 1062957271447273520) (lf 90068884532267570048622626)) (node (lf 61028331806735) (lf 1144037459110920220) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538450182190) (lf 9372062982216054931510) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10035389073414974177288) (lf 83566373658648) (lf 9002749779680795328532) (lf 10035389073414974177288)) (node (lf 26941189333009) (lf 1143993478645497872) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038938879508502) (lf 819747494782402600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131113) (lf 87970863013908) (lf 8121131113) (lf 8121131113))) (node (node (lf 1253401) (lf 107214061027372) (lf 846774597218435122) (lf 1253401)) (node (lf 34638710399019) (lf 7822203197156533583896) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 3892740140) (lf 6510321741) (lf 6510321741)) (node (lf 3375377) (lf 6936606350433440595976) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 846764700271607820) (lf 1006706695)) (node (lf 1026913085091496068) (lf 136352529055802) (lf 9002866883166711824422) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 900815587817930780) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 927841584031383604) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 855771899660582926) (lf 81000834017453136196747268)) (node (lf 59927477723179) (lf 7379454313390888255504) (lf 9003074060844199149628) (lf 59927477723179)) (node (lf 53331750412365) (lf 86865311268894) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960209) (lf 1117002666804346952) (lf 16040960209) (lf 16040960209))) (node (node (lf 936828446616682632) (lf 1116999920173121560) (lf 1062930883168043028) (lf 936828446616682632)) (node (lf 100067571941522) (lf 9371954874934276915216) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288981) (lf 8264925063722461151272) (lf 6510288981) (lf 6510288981)) (node (lf 16443613405) (lf 122608298491966) (lf 16443613405) (lf 16443613405))) (node (node (lf 14563877001) (lf 123156241842220) (lf 747687701318516772) (lf 14563877001)) (node (lf 1564735) (lf 8264961083723387158552) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 109955995090988) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 765699906710355976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3375445) (lf 8781388846397831544844) (lf 13745036271621)) (node (lf 6715398561535624495238) (lf 1008919579315667022) (lf 7010609518202224869418) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 100059450884124) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1117002666804314164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 846754799298150414) (lf 81605370723237347941498886)) (node (lf 61026184060971) (lf 1143993478645383184) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085524113) (lf 927828389891833886) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 9371900865823608832078) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 113254932439068) (lf 846766900637040676) (lf 15944596496389)) (node (lf 11363716799950764785700) (lf 711652306961285144) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272217) (lf 9371765736944066543656) (lf 15101272217) (lf 15101272217)) (node (lf 140204578824383) (lf 1062972118612672548) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663780156267462668) (lf 954870335063883822) (lf 801730896981262372) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 1143997876692156440) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 136347495530540) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7010510420318724866056) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 7010528434717234380808) (lf 90117)) (node (lf 10551960982613777399822) (lf 1144009973803499566) (lf 1044925280483147812) (lf 10551960982613777399822)) (node (lf 1144019320927797406) (lf 8265096191712208519192) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990887) (lf 1144027563506122796) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 7010510422517748121612) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 1117009268907638868) (lf 8781496949281563050026) (lf 1384489)) (node (lf 7969930299079227113608) (lf 1008906378532012060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016073) (lf 139646433067060) (lf 16712016073) (lf 16712016073))) (node (node (lf 96216999387271) (lf 107212047613968) (lf 7010609502809062080526) (lf 96216999387271)) (node (lf 61027123601455) (lf 783705505100316688) (lf 61027123601455) (lf 61027123601455)) (node (lf 942163) (lf 819741997492781086) (lf 942163) (lf 942163)) (node (lf 13724918087124272316500) (lf 9372063005305799114848) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46732801187861) (lf 136352529055772) (lf 1098968479770247204) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 8264852997332330070040) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 1116985074618155048) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 122606686961702) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335435) (lf 3326259) (lf 7674701293364533772296) (lf 1335435)) (node (lf 10805829777) (lf 123151745187875) (lf 8560226089090658467876) (lf 10805829777)) (node (lf 97926681115941660810297348) (lf 1116979577059786780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 819750793585803310) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 1062926485121531916) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 711647907975233552) (lf 936852081955274800) (lf 128104447402121)) (node (lf 59928820162573) (lf 123151745384476) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 9150485880549023481910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 882793497827508244) (lf 1187857)) (node (lf 105015105872015) (lf 7379517363785671557136) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 1144001175227039774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114800375) (lf 950352989259120652) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691241495) (lf 92369915838504) (lf 1071950180540858410) (lf 3691241495)) (node (lf 1499305) (lf 900803493190008856) (lf 1499305) (lf 1499305)) (node (lf 2056415) (lf 95661001654316) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 104459980488752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3244349) (lf 6936642381429482881036) (lf 10000343173)) (node (lf 29140078370853) (lf 1116992774085738550) (lf 8560090982201348735014) (lf 29140078370853)) (node (lf 15503794375) (lf 3892674588) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 8265069182209072152622) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3342701) (lf 8707745985290935238668) (lf 13624500363)) (node (lf 1053937981793255562) (lf 711647909451644944) (lf 8560136024794692288562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 6715371534432717832222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 123151745384506) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 6567806583544469602324) (lf 79724190736521)) (node (lf 1369121227842846736) (lf 954842291477512208) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777815) (lf 954855485616783400) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 855765299436699668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1261056275853262856) (lf 10939220012) (lf 1062952876890751036) (lf 1261056275853262856)) (node (lf 34638576115755) (lf 83566776451096) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 123151745187884) (lf 15101305045) (lf 15101305045)) (node (lf 3391763) (lf 639585917098639368) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 1062937482385784844) (lf 4765048839)) (node (lf 56628540153895) (lf 954873085252239432) (lf 882798990016774186) (lf 56628540153895)) (node (lf 99135754527527676485877828) (lf 1116988373152940060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 109955995090996) (lf 1908841) (lf 1908841))) (node (node (lf 9463480452) (lf 3506553) (lf 1071944681774759950) (lf 9463480452)) (node (lf 33538393350157) (lf 9371702673355143708688) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 1008893184392396830) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843152) (lf 9371900862525073948744) (lf 15973843152) (lf 15973843152))) (node (node (lf 82814444134824463330082835) (lf 13086588956) (lf 8560136008302017871892) (lf 82814444134824463330082835)) (node (lf 33538661834789) (lf 783709901133414424) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967257) (lf 900812289283096616) (lf 8120967257) (lf 8120967257)) (node (lf 137455329968316) (lf 1004393987374891044) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 2080595987) (lf 136352529055788) (lf 8560036937906308562980) (lf 2080595987)) (node (lf 69823216705583) (lf 927825091356999704) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764448) (lf 136347495383084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 936836692550746120) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 855758700152225800) (lf 155659)) (node (lf 88521357582479) (lf 10939220020) (lf 6936777502612443775012) (lf 88521357582479)) (node (lf 1548449) (lf 9371954879332323426328) (lf 1548449) (lf 1548449)) (node (lf 1925315) (lf 1117015860944044076) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 3473751) (lf 6936741460621285212172) (lf 110512261111943)) (node (lf 26940786663433) (lf 684626310076760080) (lf 8781505956480817807402) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 116553870163996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1144027563506122804) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198713999) (lf 107212047745040) (lf 8707709957593427836942) (lf 113811198713999)) (node (lf 61026049810471) (lf 9150368766067990708240) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 9150404802561591132190) (lf 1990867) (lf 1990867)) (node (lf 16712114419) (lf 950352988990685192) (lf 16712114419) (lf 16712114419))) (node (node (lf 117108257235091) (lf 89620801290270) (lf 846768000148668454) (lf 117108257235091)) (node (lf 11437512784544503480342) (lf 6420223625954293252120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 7822320299542938452008) (lf 680011) (lf 680011)) (node (lf 25770836064) (lf 950357389318963242) (lf 25770836064) (lf 25770836064)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 8707800026287440527368) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 136350381572148) (lf 6567806593440074252326) (lf 15100813465)) (node (lf 125908377182341) (lf 92362466721820) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 9371765740242601426990) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3195235) (lf 7010564465713276665868) (lf 2885787659)) (node (lf 15637749897) (lf 79168327090192) (lf 1098981670956531760) (lf 15637749897)) (node (lf 100344237589254090412032012) (lf 1008919572671741980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1144014369366573110) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854089) (lf 107212584484888) (lf 1098966279941685268) (lf 26939175854089)) (node (lf 855780147877691534) (lf 9150404794865009737744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 729159) (lf 9150539910550412492830) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 1004406080392364044) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 92369915953192) (lf 104464342564912) (lf 10268893319)) (node (lf 16711606441) (lf 1008889885857513496) (lf 16711606441) (lf 16711606441)) (node (lf 1728667) (lf 95662612267052) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 1062972120223285308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 8707529812508821061644) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 109964249595962) (lf 7010609516003201613862) (lf 88255274414894044227608610)) (node (lf 8486430125394151096454) (lf 116553870049308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9371900848231422787630) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3285391) (lf 6567707501054132387854) (lf 42333143932939)) (node (lf 33538393350187) (lf 9150296708473952649232) (lf 7674701321951836094524) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 7822176178857304195102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 1008922871206674490) (lf 17114718415) (lf 17114718415))) (node (node (lf 114908697059465) (lf 107212584878104) (lf 8560054943508725055508) (lf 114908697059465)) (node (lf 63225878454323) (lf 7822347307946563190800) (lf 63225878454323) (lf 63225878454323)) (node (lf 1827015) (lf 783718697629237288) (lf 1827015) (lf 1827015)) (node (lf 2056435) (lf 122606956314666) (lf 2056435) (lf 2056435))) (node (node (lf 10268893321) (lf 10939367468) (lf 1062953976402378814) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 954846689523826712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 900819985864507436) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 6051198663690790535176) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 6272631652368769122316) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 113262784528460) (lf 1071950177184907306) (lf 88859811120685952419553314)) (node (lf 128106595147973) (lf 109955995041820) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 123151745237044) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43431850270727) (lf 3416479) (lf 6936723447322287325198) (lf 43431850270727)) (node (lf 59927477723173) (lf 79168729874448) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573321) (lf 6715398556030482104350) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 1008922871206674508) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 13086654492) (lf 8560145015501272629268) (lf 12013756563)) (node (lf 64324987412517) (lf 900803493189877784) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 1008898681950601256) (lf 8120901657) (lf 8120901657)) (node (lf 134156258083004) (lf 122606552743972) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10671579275) (lf 107214061076526) (lf 7010528450110397169700) (lf 10671579275)) (node (lf 69823216672799) (lf 1143997876692008984) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 954873077803057196) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 6936714436824497684488) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7674647250169005228040) (lf 1204357)) (node (lf 8191075032088930599054) (lf 10939367476) (lf 9002812838871671652388) (lf 8191075032088930599054)) (node (lf 1614019) (lf 783713199668314140) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 95661404356654) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370117) (lf 3391835) (lf 8707628891700623392780) (lf 110511187370117)) (node (lf 57727649128485) (lf 6420151563962208682000) (lf 9003074050948594499626) (lf 57727649128485)) (node (lf 5302214667) (lf 109956263641116) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 1117015860944044084) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 878301992559493136) (lf 7674728318260832927758) (lf 113810124955783)) (node (lf 61027123585039) (lf 900799095143563280) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762974726248130400632900) (lf 1008893184392511518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1004417075240370184) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558434312338) (lf 107212987383838) (lf 93469226172458) (lf 116558434312338)) (node (lf 16577388723) (lf 7822176175558769311768) (lf 16577388723) (lf 16577388723)) (node (lf 1007643) (lf 1008898681950797864) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 1044951123436044330) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 639588116121894924) (lf 2483101701)) (node (lf 319523) (lf 100066497347638) (lf 846767993437683750) (lf 319523)) (node (lf 8412670170696942895236) (lf 927833887449874460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1008901980485533742) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3211625) (lf 7674692288364302270476) (lf 9597722763)) (node (lf 25841543503883) (lf 79169937702928) (lf 1071961172301299760) (lf 25841543503883)) (node (lf 44535523139655) (lf 1117009263874179100) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 9371900852629469298742) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 107212584615960) (lf 6936714443421567451156) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 927820693310488592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 679959) (lf 9372062969021915398174) (lf 679959) (lf 679959)) (node (lf 9372063017957968363702) (lf 122606285078542) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282224791) (lf 954870334661230632) (lf 129753110380592) (lf 12282224791)) (node (lf 16711491737) (lf 6715398552731947221016) (lf 16711491737) (lf 16711491737)) (node (lf 9224371956932425629850) (lf 1116988373152940076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 6124949611188743929864) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 765699906978791436) (lf 13221798021)) (node (lf 125905424130181) (lf 123156241842234) (lf 8707709970787567370278) (lf 125905424130181)) (node (lf 40136939708425) (lf 95661001654300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 100059450884148) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 3277173) (lf 765699907113009166) (lf 42334217674757)) (node (lf 24741897609229) (lf 756683905725431824) (lf 8707746011679214305340) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 783713199668428830) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773255855) (lf 1144037459110920250) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114909770817677) (lf 1116976278524944408) (lf 855765297221992468) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 9150539902853831098384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023575) (lf 783718699239850024) (lf 2023575) (lf 2023575)) (node (lf 16846332141) (lf 14966587440) (lf 16846332141) (lf 16846332141))) (node (node (lf 14563877013) (lf 113262784528428) (lf 1098992669026058320) (lf 14563877013)) (node (lf 33539064438813) (lf 819738698957897752) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 1008906378532012076) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 7674512142180183867400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7010501415318493364236) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 136352529055820) (lf 8560090984400371990570) (lf 127005338443943)) (node (lf 128107132035269) (lf 123151745187868) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 927851479636181044) (lf 16712016103) (lf 16712016103))) (node (node (lf 25840603750411) (lf 3441023) (lf 6936741461720796839950) (lf 25840603750411)) (node (lf 26941189349415) (lf 954842291477250064) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 86865311334430) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 1144050653250650188) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 13086703644) (lf 765702107344224292) (lf 46730922074131)) (node (lf 64325524299797) (lf 1008889885857382424) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368537) (lf 7379517376979811090472) (lf 14564368537) (lf 14564368537)) (node (lf 8523735103) (lf 1004406082002976804) (lf 8523735103) (lf 8523735103))) (node (node (lf 10478164980977407000588) (lf 107214061125678) (lf 8707628904894762926116) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 954846689524023320) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 113254932774956) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 6272640657369000624136) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 8560136001704948105224) (lf 1204359)) (node (lf 8191210140077751713934) (lf 116553870114851) (lf 8560136017098110894116) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 900806791724777500) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 954858784151732270) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 855760899175481356) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 7600743184681767469072) (lf 1071954575231434800) (lf 92919941079177)) (node (lf 59928551710789) (lf 1117002666804314140) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 954863182198292534) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842263877932630150) (lf 107212048007184) (lf 87970862727188) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 1008885487811067920) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 9150485867354883948574) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 116009215295500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 954870333990141982) (lf 882798996190953514) (lf 1237015)) (node (lf 105015642841255) (lf 783709901133545496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 8265096200508301541416) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 116011093688368) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 720657313635139596) (lf 2483200005)) (node (lf 1368227) (lf 927848737836482614) (lf 1062940778772693030) (lf 1368227)) (node (lf 6912860231) (lf 1144006672784883740) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 954858784151928878) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 3178861) (lf 9002857861673805905932) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 1116971880478375952) (lf 1044949469739221040) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 1144050653250650140) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503516619794991923246) (lf 954873077803057210) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 82209907429028706310520840) (lf 89620398637080) (lf 6567788569145960087572) (lf 82209907429028706310520840)) (node (lf 26941055115281) (lf 900799095412162576) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777875) (lf 92362869407784) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 87970863112212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261021641035644936) (lf 10939170860) (lf 855781796473192498) (lf 1261021641035644936)) (node (lf 67624193466427) (lf 8264925054926368129048) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510321693) (lf 109955995041836) (lf 6510321693) (lf 6510321693)) (node (lf 3440913) (lf 7010393326728413020168) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 855771899526365196) (lf 2617319431)) (node (lf 1026913085091496068) (lf 139648916504634) (lf 8560226090190170095654) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 95662612267036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 954863182198259764) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174300680324) (lf 3375481) (lf 882793497424855054) (lf 79174300680324)) (node (lf 59926403964941) (lf 756683907336044560) (lf 9003056047545201262654) (lf 59926403964941)) (node (lf 44535523155985) (lf 900806791724892190) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040927441) (lf 7822347338732888768584) (lf 16040927441) (lf 16040927441))) (node (node (lf 936836693155233932) (lf 1144021517937393688) (lf 6936777493816350752788) (lf 936836693155233932)) (node (lf 133053122240674) (lf 9372062961325334003728) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385289) (lf 9150368779262130241576) (lf 5973385289) (lf 5973385289)) (node (lf 16443613373) (lf 107762877620292) (lf 16443613373) (lf 16443613373))) (node (node (lf 7969714099905612644488) (lf 123158389325868) (lf 6567788577942053109796) (lf 7969714099905612644488)) (node (lf 34638576148527) (lf 9150404799263056248856) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517712) (lf 5100748844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 87970057420808) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 9002749775282748817420) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 1117005970372755534) (lf 7231970447087142141994) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 900819985864507420) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016101) (lf 1144024264971190324) (lf 16712016101) (lf 16712016101))) (node (node (lf 87420906365067) (lf 3178881) (lf 855761998687109134) (lf 87420906365067)) (node (lf 34637904994343) (lf 783705503489703952) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027399313) (lf 954849988058710046) (lf 14027399313) (lf 14027399313)) (node (lf 64329148440629) (lf 9372062995410194464846) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004497941) (lf 113262784528412) (lf 855774099891798052) (lf 29139004497941)) (node (lf 11363716799950764785684) (lf 711652307498156056) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711885001) (lf 900812289283145768) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 1098994318561935396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020038557708) (lf 1008901984982138926) (lf 846766893926055972) (lf 10478164998020038557708)) (node (lf 105015642808479) (lf 7822347312344609701912) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925349) (lf 139646433067052) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7674593206973476683784) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 7674611221371986198536) (lf 155653)) (node (lf 10551960982613777367054) (lf 1144021519413788718) (lf 1062939679261065252) (lf 10551960982613777367054)) (node (lf 1564861) (lf 9150539907251877609496) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 1008922871206674476) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 8560036924712169029644) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 1117015865977405536) (lf 9002857878166480322602) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 1116992771199516700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016041) (lf 954876376337989684) (lf 16712016041) (lf 16712016041))) (node (node (lf 113809185431687) (lf 878288798419763216) (lf 7231970431693979353102) (lf 113809185431687)) (node (lf 61026184060943) (lf 7600842263873569800208) (lf 61026184060943) (lf 61026184060943)) (node (lf 679955) (lf 7379517371482252951582) (lf 679955) (lf 679955)) (node (lf 13724918087124272316468) (lf 87970057707528) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 46732801122309) (lf 139651063988252) (lf 765703206855852070) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 9150296712871999160344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 1144006672785031208) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 1044957720237375526) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8781505937789120135176) (lf 1597579)) (node (lf 123705863954577) (lf 123156241842228) (lf 9002947946860493013028) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 1144001175226662940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 7822239238048180518958) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 1071933684510490636) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 756683904920027152) (lf 1044938474622779440) (lf 11342749833)) (node (lf 51132458639373) (lf 136347495530524) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 9371846809433940754486) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 83565232750616) (lf 1044923084413141012) (lf 9346855575561)) (node (lf 131404458746023) (lf 819734302119346192) (lf 131404458746023) (lf 131404458746023)) (node (lf 9002984002601856041108) (lf 7822347315643144585246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 122604942131212) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175943) (lf 107213658357800) (lf 1098971778305130538) (lf 3691175943)) (node (lf 1499289) (lf 83567984345112) (lf 1499289) (lf 1499289)) (node (lf 1826971) (lf 819750793317302316) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 127558314950704) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7010429357724455305228) (lf 11074084997)) (node (lf 29139809902597) (lf 1116999922186387510) (lf 8707664934791293583398) (lf 29139809902597)) (node (lf 13490512007) (lf 109955994976284) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 9150512897748741242926) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3162479) (lf 8781587004781436207116) (lf 1155085)) (node (lf 128654337392778) (lf 6715326490739862650896) (lf 9002857882564526833714) (lf 128654337392778)) (node (lf 100949364644900102929432590) (lf 756691602709479454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 136347495530554) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417992845) (lf 89620398686232) (lf 6936741465019331723284) (lf 88520417992845)) (node (lf 1369121227708629008) (lf 1008885487811264528) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728711) (lf 1008898681950535720) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 116009483894820) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853246472) (lf 13086703660) (lf 1098981673909780540) (lf 1261056275853246472)) (node (lf 67623924949035) (lf 900803493190074392) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843421) (lf 136347495333932) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 6936615357632695353352) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 1071944681640542220) (lf 9597689991)) (node (lf 30239724199943) (lf 1008916280780783688) (lf 936842186350526506) (lf 30239724199943)) (node (lf 99135164195684672269221896) (lf 1144009971319816220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 5100748852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9664831620) (lf 3539321) (lf 6272631653468280750094) (lf 9664831620)) (node (lf 59927477755949) (lf 783705503087034384) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388905489) (lf 1116979577059901470) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973810384) (lf 9372062992111659581512) (lf 15973810384) (lf 15973810384))) (node (node (lf 10403094675) (lf 107214061027356) (lf 8707709960891962720276) (lf 10403094675)) (node (lf 33538661834773) (lf 83566373601304) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288921) (lf 92364077432872) (lf 6510288921) (lf 6510288921)) (node (lf 137455329837244) (lf 950352990869733412) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 2080595979) (lf 139648916504620) (lf 765702099828031524) (lf 2080595979)) (node (lf 69823216705567) (lf 954846689523875864) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714698912) (lf 139646432919596) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 6125057697579801018376) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 936823494652854280) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 13086703668) (lf 7010564478907416199204) (lf 105014166282383)) (node (lf 12752224416) (lf 9372062965723380514840) (lf 12752224416) (lf 12752224416)) (node (lf 1925283) (lf 1144037459110920236) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3490135) (lf 7010528436916257636364) (lf 84122371432581)) (node (lf 57727649128487) (lf 5829855753602429288464) (lf 9002866885365735079978) (lf 57727649128487)) (node (lf 1663051) (lf 123151745237020) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1008922871206674484) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 878297594512916496) (lf 8781496933888400261134) (lf 96217938911371)) (node (lf 61026049810447) (lf 9371729694952907980816) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 9371765731446508404766) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 122604673695752) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 107212987334686) (lf 855775199403425830) (lf 117108257235077)) (node (lf 12819292339) (lf 756688303771942936) (lf 12819292339) (lf 12819292339)) (node (lf 1007699) (lf 8265042157312772997160) (lf 1007699) (lf 1007699)) (node (lf 25770786912) (lf 950362886877184042) (lf 25770786912) (lf 25770786912)))) (node (node (node (lf 1089541) (lf 3408183) (lf 8781587002582412951560) (lf 1089541)) (node (lf 15100813457) (lf 136352529055796) (lf 6936741474914936373286) (lf 15100813457)) (node (lf 1026937276696404162) (lf 92362869375004) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 900815587818029102) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 3309923) (lf 8707664920497642422284) (lf 5033271307)) (node (lf 1044928033423917192) (lf 819734300642738192) (lf 882809985133166640) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1117005965339246620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 7822347328837284118582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 878288798956634136) (lf 6272631656766815633428) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 9371765723749927010320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 974937) (lf 9371900839435329765406) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 855760900584882188) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282175639) (lf 107213658472488) (lf 107762877497392) (lf 12282175639)) (node (lf 1384601) (lf 1116976278525018136) (lf 1384601) (lf 1384601)) (node (lf 2056395) (lf 927837185984806956) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 5239505895649074839560) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 9002677717688710758412) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 13086851130) (lf 7231970444888118886438) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 123151745122332) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9150593962542034059310) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3342703) (lf 7010429358823966933006) (lf 24740957921293)) (node (lf 26941055131661) (lf 9371657637358869921808) (lf 8707718990081450033212) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 8264898036627138740254) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718383) (lf 1117009263874179130) (lf 17114718383) (lf 17114718383))) (node (node (lf 114909770817679) (lf 927848735823216664) (lf 8707628896098669903892) (lf 114909770817679)) (node (lf 32439284424723) (lf 9150512881256066826256) (lf 32439284424723) (lf 32439284424723)) (node (lf 1826967) (lf 6715398561528040243240) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 10738098224) (lf 2056427) (lf 2056427))) (node (node (lf 88520954912905) (lf 5100822572) (lf 1071961175657136190) (lf 88520954912905)) (node (lf 1548349) (lf 1008889885857579032) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 100060658843692) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 666607514862911496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 738667307924226060) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 116559171977292) (lf 1098971775351783466) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 5100699676) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 136347495383092) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603766799) (lf 3359103) (lf 8781397854696597929998) (lf 25840603766799)) (node (lf 59926403915789) (lf 900799095143497744) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 783713200473751582) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 1117009263874179148) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 100066497314844) (lf 8707718968091217477652) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 83567984214040) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272277) (lf 1116985074618105896) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 950357388916310052) (lf 2089087) (lf 2089087))) (node (node (lf 86871821664394) (lf 819750800632234030) (lf 7231889378995314442276) (lf 86871821664394)) (node (lf 69823216607263) (lf 7822320290746845429784) (lf 69823216607263) (lf 69823216607263)) (node (lf 942181) (lf 1008916274136809516) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 7674584199774221926408) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 7010609499510527197192) (lf 1335429)) (node (lf 8191210140627843104918) (lf 13086851124) (lf 7010609514903689986084) (lf 8191210140627843104918)) (node (lf 1630403) (lf 86864908501020) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 900815587817979950) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3440987) (lf 9002776796880513089548) (lf 110512261111941)) (node (lf 57727112224777) (lf 684626311687372816) (lf 846774590507466800) (lf 57727112224777)) (node (lf 15772278987) (lf 927851479636181020) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 1144037459110920244) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198828687) (lf 89619861815312) (lf 738678309751390228) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 79169937899536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762089264516544363790356) (lf 1116979577060016158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 1044957718224109576) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954846693886673028) (lf 900827138461597726) (lf 801734202898137130) (lf 954846693886673028)) (node (lf 12819292327) (lf 8264898033328603856920) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608356753915930) (lf 1144006672785178664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 1062965521945559082) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 6936615359831718608908) (lf 4630585349)) (node (lf 352291) (lf 107214597996598) (lf 855775192826642470) (lf 352291)) (node (lf 1026937276495052932) (lf 954855485616750620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1116988373153038382) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3228009) (lf 8560136003903971360780) (lf 10403029131)) (node (lf 32438747488267) (lf 927820693310242832) (lf 1098982770468175920) (lf 32438747488267)) (node (lf 44535523139599) (lf 1144030862041055260) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438324303) (lf 9150593966940080570422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44533509398541) (lf 783715955561054232) (lf 7010501419716539875348) (lf 44533509398541)) (node (lf 26941189365801) (lf 954842291477364752) (lf 26941189365801) (lf 26941189365801)) (node (lf 581655) (lf 783718697226567720) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 846754800841752590) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1144021519011135528) (lf 130852622024752) (lf 12282159239)) (node (lf 136351657033880) (lf 783709901938868248) (lf 136351657033880) (lf 136351657033880)) (node (lf 1810525) (lf 1144009971319816236) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 6272523563778688778248) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 87970325856268) (lf 7231862348606289805445)) (node (lf 92370051022980) (lf 123158389325882) (lf 8781496947082539794470) (lf 92370051022980)) (node (lf 57729796874311) (lf 819750793317302300) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 900819985864507444) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3309941) (lf 87970460073998) (lf 42334217805837)) (node (lf 59926403964965) (lf 6715371526736136437776) (lf 9002947960054632546364) (lf 59926403964965)) (node (lf 1712209) (lf 86864908615710) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 1144050653250650170) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114909770817673) (lf 1116982327987077144) (lf 936830091722620948) (lf 114909770817673)) (node (lf 92487031319405306755432466) (lf 9371900831738748370960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002143725928598) (lf 7600842277067709333544) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332093) (lf 104464342736958) (lf 16846332093) (lf 16846332093))) (node (node (lf 10805780617) (lf 116559171977260) (lf 1071984265401319528) (lf 10805780617)) (node (lf 33538661785629) (lf 819738700165857304) (lf 33538661785629) (lf 33538661785629)) (node (lf 2089183) (lf 1116992771199516716) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 9002677715489687502856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3490127) (lf 8560027917512914272268) (lf 1122313)) (node (lf 127005875364007) (lf 139651063988300) (lf 8707664936990316838954) (lf 127005875364007)) (node (lf 114912455598217) (lf 136347495333916) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 954873077803057204) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750407) (lf 3473791) (lf 7010528438015769264142) (lf 25840603750407)) (node (lf 34637904994347) (lf 1008885487811002384) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027448465) (lf 900806791724957726) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 8265096221399022469198) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 109964249595932) (lf 90170691289124) (lf 46731190509587)) (node (lf 64324987297813) (lf 1116976278524887064) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 7600878305864728363048) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 950363985986175012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038606868) (lf 900827139535339566) (lf 8781415881189735350308) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 1008889885857775640) (lf 12819226783) (lf 12819226783)) (node (lf 942115) (lf 116553870311468) (lf 942115) (lf 942115)) (node (lf 3260709) (lf 747672308155727880) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 8707709954294892953608) (lf 1335431)) (node (lf 88521357598865) (lf 116559171977268) (lf 8707709969688055742500) (lf 88521357598865)) (node (lf 55530505183301) (lf 86866519113756) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 1008901980485484590) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 882782497342357516) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 7822104113566684741648) (lf 1098976173398310960) (lf 128104447402149)) (node (lf 42336231399437) (lf 1144024264971190300) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1008906378532044854) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581174410) (lf 1008895936393117712) (lf 801728704534691860) (lf 7600842271574581174410)) (node (lf 105015105904783) (lf 1116971880478572560) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704470204565) (lf 954849988058906654) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 122606285062156) (lf 7986896951) (lf 7986896951))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 936842191719497770) (lf 2080579607)) (node (lf 105015642841239) (lf 83566373732376) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056413) (lf 9150539916047970631720) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 122608163455024) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 6051198665889813790732) (lf 4630683653)) (node (lf 1400995) (lf 954870335600754742) (lf 1071947978161651750) (lf 1400995)) (node (lf 5302181895) (lf 95660598984732) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 1008901980485681198) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3195245) (lf 7231979437793722482700) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 1143993478645252112) (lf 1098992666072973360) (lf 90068884532267569981440010)) (node (lf 61028197523471) (lf 756691601769955358) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 1117002666804314170) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10035389090457605750796) (lf 83567380430872) (lf 6936723450620822208532) (lf 10035389090457605750796)) (node (lf 1369121227842879528) (lf 7822320286348798918672) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1827033) (lf 900812289283031080) (lf 1827033) (lf 1827033)) (node (lf 16712130793) (lf 950349691261059092) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330573011789929414664) (lf 13086654508) (lf 1062947379332612146) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 9150368770466037219352) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 5100699692) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 7674476113383164837896) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3408201) (lf 882793497290637324) (lf 4764803079)) (node (lf 125355399856260) (lf 139651063988282) (lf 801734195516145706) (lf 125355399856260)) (node (lf 44535120437257) (lf 927837185984806940) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1008906378532012084) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 3408249) (lf 936836692953399310) (lf 79174300680324)) (node (lf 33538393350181) (lf 7822176171160722800656) (lf 8560226106682844512324) (lf 33538393350181)) (node (lf 53331750412361) (lf 86866519228446) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709713) (lf 9150512912042392404040) (lf 15906709713) (lf 15906709713))) (node (node (lf 936836693155233928) (lf 107212987154460) (lf 7010564470111323176980) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 711652306021744664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 9371729708147047514152) (lf 8120901717) (lf 8120901717)) (node (lf 16443482301) (lf 107762877718596) (lf 16443482301) (lf 16443482301))) (node (node (lf 1269787) (lf 136347495268387) (lf 6936723459416915230756) (lf 1269787)) (node (lf 34638576148511) (lf 9371765728147973521432) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890896033) (lf 113254932627500) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 846764700003172360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 6272640659568023879692) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 1144027568137027662) (lf 7674692304856976687146) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 100060658843676) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 116553870311476) (lf 15638241481) (lf 15638241481))) (node (node (lf 96216999387275) (lf 3244417) (lf 936826793187737614) (lf 96216999387275)) (node (lf 26941189316623) (lf 6715398548333900709904) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 1008893184392462366) (lf 15101206673) (lf 15101206673)) (node (lf 66528306045013) (lf 9150593983432754987092) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190542357) (lf 116559171977244) (lf 882795697656070180) (lf 46731190542357)) (node (lf 11363716799950764670996) (lf 6715326495137909162008) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564270233) (lf 92364077482024) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443678942) (lf 1099000915631702052) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 1008913530592428078) (lf 855774093315014692) (lf 1302559)) (node (lf 140200551833775) (lf 8265069170114444247064) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990885) (lf 954876376337989676) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 8560036922513145774088) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 8707628889501600137224) (lf 90119)) (node (lf 86441664369572064459407374) (lf 100066497314868) (lf 1071946878650023972) (lf 86441664369572064459407374)) (node (lf 12819341473) (lf 9371900836136794882072) (lf 12819341473) (lf 12819341473)) (node (lf 1892515) (lf 1117009263874179116) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3408215) (lf 765688905688498188) (lf 84122371432583)) (node (lf 22542605918217) (lf 1144037463741677664) (lf 7674701312056231444522) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 1144014369366392860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 1008919572671742004) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938927759) (lf 878294295977984016) (lf 7674692289463813898254) (lf 96217938927759)) (node (lf 34637770743847) (lf 7822203192758487072784) (lf 34637770743847) (lf 34637770743847)) (node (lf 1745107) (lf 7822239229252087496734) (lf 1745107) (lf 1745107)) (node (lf 112434528969722038816768052) (lf 87970057805832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840614172431630340) (lf 89620801224734) (lf 91270202916902) (lf 83418980840614172431630340)) (node (lf 11437512784544503578646) (lf 9371657641756916432920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 900812289551695912) (lf 761883) (lf 761883)) (node (lf 8523817057) (lf 116009885630506) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1335443) (lf 3506485) (lf 7674728314962298044424) (lf 1335443)) (node (lf 15100813471) (lf 123151745310772) (lf 9003074047650059616292) (lf 15100813471)) (node (lf 125908377215173) (lf 92361929850908) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 8264961095818015064110) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3514795) (lf 1098955282677366796) (lf 1138699)) (node (lf 15637749925) (lf 79167790219280) (lf 1062952873400696880) (lf 15637749925)) (node (lf 59928551661581) (lf 139646433067036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 954863182198439990) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 26939175854093) (lf 89620398440472) (lf 1062937482922655764) (lf 26939175854093)) (node (lf 131403384938639) (lf 7600878292670588829712) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 9150512888952648220702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 846753701330124812) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 783718705078321192) (lf 97867272699952) (lf 10268893331)) (node (lf 2039991) (lf 927825091356885016) (lf 2039991) (lf 2039991)) (node (lf 1728715) (lf 95661404307500) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 855787288863948860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 7231790286609372577804) (lf 13221568645)) (node (lf 55528894308389) (lf 1144014371850010678) (lf 8781451911086266007590) (lf 55528894308389)) (node (lf 15503843527) (lf 5100634140) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 8265096203806836424750) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3211631) (lf 9002947933666353479692) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 711647909854298128) (lf 8560145031993947045938) (lf 1053937981793255562)) (node (lf 131405666967695) (lf 7379454321087469649950) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 139646433067066) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 107212584730648) (lf 7010528441314304147476) (lf 114908697059469)) (node (lf 1466419) (lf 1116971880478769168) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 1116985074618040360) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 122606553661476) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 109964249595948) (lf 936853186835775550) (lf 10268893333)) (node (lf 94902964506261946789871642) (lf 83567984410648) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810645) (lf 139646432870444) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 7674485120582419595272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 1098966279404814348) (lf 10134560903)) (node (lf 56628540203047) (lf 1117002671837872200) (lf 1044928579018031146) (lf 56628540203047)) (node (lf 99135754527527676485877768) (lf 100059182432284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757368004680) (lf 113254932627508) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3187075) (lf 738668407435853838) (lf 1171471)) (node (lf 59926672416781) (lf 79168327221264) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 1144001175226777630) (lf 53331750395921) (lf 53331750395921)) (node (lf 15839592656) (lf 954876376337989708) (lf 15839592656) (lf 15839592656))) (node (node (lf 12013707411) (lf 10939170844) (lf 9002857866071852417044) (lf 12013707411)) (node (lf 64325524299827) (lf 819738698689249304) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901705) (lf 927833887449972776) (lf 8120901705) (lf 8120901705)) (node (lf 137454792966332) (lf 1004396186398179364) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 3959676955) (lf 139651063988268) (lf 6567806592340562624548) (lf 3959676955)) (node (lf 34638307647519) (lf 1008889885857628184) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976446263456) (lf 109956263641132) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440927) (lf 6272631650169745866760) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1044909887320358920) (lf 1106053)) (node (lf 105014032031887) (lf 109962102112308) (lf 7231925407792333471780) (lf 105014032031887)) (node (lf 565315) (lf 756691601501437980) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1144050653250650156) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3539287) (lf 7231889365801174908940) (lf 92918464454789)) (node (lf 57727112241161) (lf 6198790635077291409424) (lf 8707746001783609655338) (lf 57727112241161)) (node (lf 5302231115) (lf 136347495383068) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 1117009263874179124) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955787) (lf 89619861766160) (lf 7674701296663068655630) (lf 113810124955787)) (node (lf 61027123585063) (lf 819734300642934800) (lf 61027123585063) (lf 61027123585063)) (node (lf 1744981) (lf 86866519343134) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 855758701561626632) (lf 16712114405) (lf 16712114405))) (node (node (lf 83572884127876) (lf 819744752982736926) (lf 1044926383753330726) (lf 83572884127876)) (node (lf 12282388647) (lf 7379454317788934766616) (lf 12282388647) (lf 12282388647)) (node (lf 679963) (lf 9371846801737359360040) (lf 679963) (lf 679963)) (node (lf 3162371) (lf 1004406082405629994) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3424567) (lf 9002947931467330224136) (lf 872488965)) (node (lf 1008894837821472912) (lf 139648916504628) (lf 8707628905994274553894) (lf 1008894837821472912)) (node (lf 954873085387358340) (lf 900812289282998300) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 95662612365358) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3342691) (lf 7010609501709550452748) (lf 2885804043)) (node (lf 1400875) (lf 79168729743376) (lf 936853181466918960) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1144027563506122780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 8265096208204882935862) (lf 1941739) (lf 1941739))) (node (node (lf 44533509398543) (lf 878294296514854936) (lf 738671705970737172) (lf 44533509398543)) (node (lf 1071952929991475342) (lf 900799095143612432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 729111) (lf 9150593953745941037086) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 1062972117002059788) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 114359947362352) (lf 10671546515)) (node (lf 2039977) (lf 1143997876691894296) (lf 2039977) (lf 2039977)) (node (lf 1663131) (lf 954858784151683116) (lf 1663131) (lf 1663131)) (node (lf 3457291) (lf 5460866824533992112136) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 738678309214519308) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 113262784528442) (lf 7674692302657953431590) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 136347495268380) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 9371954891426951331886) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3482023) (lf 738678309348737038) (lf 42333143965709)) (node (lf 59926672416811) (lf 756683905188560912) (lf 7674728343549600366652) (lf 59926672416811)) (node (lf 8781650092566125297806) (lf 9150341752166807830558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 1144030862041055290) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 954870333587488792) (lf 801722100888240148) (lf 88520417976457)) (node (lf 63225610002451) (lf 9371873810140984098832) (lf 63225610002451) (lf 63225610002451)) (node (lf 2023623) (lf 783718698031890472) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 14161281072) (lf 17114816755) (lf 17114816755))) (node (node (lf 10805780629) (lf 13086851116) (lf 936856485370658884) (lf 10805780629)) (node (lf 33539064504365) (lf 1116976278525083672) (lf 33539064504365) (lf 33539064504365)) (node (lf 778271) (lf 927841584031383596) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 6936642379230459625480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 6567779557548658819084) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 116561319460940) (lf 6936777505910978658346) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 113254932578332) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 139646432919604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 43432789811215) (lf 3383707) (lf 765690005200125966) (lf 43432789811215)) (node (lf 59927477723149) (lf 79169937834000) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858284177) (lf 9371729702649489375262) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 1144030862041055308) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 107214597963804) (lf 8781505944386189901844) (lf 1220629)) (node (lf 33538661720085) (lf 927825091356753944) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368585) (lf 1144006672784982056) (lf 14564368585) (lf 14564368585)) (node (lf 8523833455) (lf 1004400584444756004) (lf 8523833455) (lf 8523833455))) (node (node (lf 33537050976269) (lf 878301994572759086) (lf 7674611236765148987428) (lf 33537050976269)) (node (lf 12819292335) (lf 8265042148516679974936) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1117002666804314156) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 8560027915313891016712) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 7231970428395444469768) (lf 1597573)) (node (lf 8191210140627843104910) (lf 113260637044788) (lf 7231970443788607258660) (lf 8191210140627843104910)) (node (lf 1663171) (lf 819741997224149020) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 95662612316206) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3490139) (lf 801717702841729036) (lf 110511187435657)) (node (lf 57727649128457) (lf 6715299469142098378768) (lf 855781789896425520) (lf 57727649128457)) (node (lf 13893197963) (lf 954873077803057180) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1144050653250650164) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 107212047859728) (lf 747685509006147604) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 927820693310439440) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974726248130400632852) (lf 1144001175226892318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 666609716234977292) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 107212987531294) (lf 846770199171924010) (lf 116558232961156)) (node (lf 12282290327) (lf 9150341748868272947224) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 9150512894450206359592) (lf 1827037) (lf 1827037)) (node (lf 3252619) (lf 1098994318964588586) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 7010402336126691033100) (lf 2483134469)) (node (lf 417827) (lf 900827140072210486) (lf 936839987327270950) (lf 417827)) (node (lf 1630279) (lf 1008898681950502940) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1144009971319914542) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3309929) (lf 8707709956493916209164) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 954842291477118992) (lf 936856480001851440) (lf 90067113590792198824411146)) (node (lf 44535523106831) (lf 1117015860944044060) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 9371954895824997842998) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 878297595049787416) (lf 8707601874500905631764) (lf 44533509398537)) (node (lf 26941189365777) (lf 1116971880478621712) (lf 26941189365777) (lf 26941189365777)) (node (lf 974871) (lf 92362466754600) (lf 974871) (lf 974871)) (node (lf 8121147497) (lf 855762000096509966) (lf 8121147497) (lf 8121147497))) (node (node (lf 6715326495144419672198) (lf 95668450738220) (lf 134151156957232) (lf 6715326495144419672198)) (node (lf 34638710399027) (lf 7379481339386699038744) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 100059182432300) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 630578717843881992) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3293511) (lf 801728703997820940) (lf 1105927)) (node (lf 125355601207458) (lf 136350381572154) (lf 8781505954281794551846) (lf 125355601207458)) (node (lf 44535120453641) (lf 95661404307484) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 100060658843700) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3342709) (lf 846764700405825550) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 756683906128085008) (lf 8707908141265799938108) (lf 33538124898317)) (node (lf 44535523156041) (lf 819741997224263710) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960233) (lf 954873077803089992) (lf 16040960233) (lf 16040960233))) (node (node (lf 720655664502898824) (lf 1116976278525206552) (lf 1044916484390125588) (lf 720655664502898824)) (node (lf 133602945163411) (lf 9150593946049359642640) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 7822203205952626606120) (lf 1777753) (lf 1777753)) (node (lf 16846266557) (lf 104464342835262) (lf 16846266557) (lf 16846266557))) (node (node (lf 14563942553) (lf 116561319460908) (lf 6272640672762163413028) (lf 14563942553)) (node (lf 1423171021246464044) (lf 7822239225953552613400) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826975) (lf 1144014369366392876) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 738678308946083848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 8707601870102859120652) (lf 13745036271623)) (node (lf 127005338427527) (lf 954876383787122766) (lf 9002812842170206535722) (lf 127005338427527)) (node (lf 128107668906181) (lf 139646432870428) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 1008916274136809524) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 3506559) (lf 8781415869095107444750) (lf 43433863667727)) (node (lf 26941189349391) (lf 1116971880478507024) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206729) (lf 86866519293982) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 9150539936938691559502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801122323) (lf 13086851100) (lf 801730904363253796) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 1143997876691763224) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711950553) (lf 7822239234749645635624) (lf 16711950553) (lf 16711950553)) (node (lf 140204578889919) (lf 1044957720103157796) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020038606860) (lf 107214061273134) (lf 9002776810074652622884) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 1116976278525280280) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 123151745384492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 6936723444023752441864) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 8781496930589865377800) (lf 1597575)) (node (lf 10805829785) (lf 116553870237748) (lf 9002857874867945439268) (lf 10805829785)) (node (lf 46734143692805) (lf 954849988058529820) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 1116988373152989230) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 936825693676109836) (lf 7379454313395251101828)) (node (lf 11342766217) (lf 9150269686876188377104) (lf 855787287454646320) (lf 11342766217)) (node (lf 59928820162629) (lf 113254932774940) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1116992771199549494) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574581174406) (lf 1008913528579162128) (lf 846764700808478740) (lf 7600842271574581174406)) (node (lf 131404458746027) (lf 1143993478645448720) (lf 131404458746027) (lf 131404458746027)) (node (lf 9003002018649834406084) (lf 1008893184392658974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 950349690724188172) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 1116999920575774750) (lf 1044928582776586282) (lf 3691192343)) (node (lf 135802505322675) (lf 819738698689380376) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810587) (lf 9150593959243499175976) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 104459175182384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 6272559594774731063308) (lf 4630814725)) (node (lf 1466531) (lf 1008906383028650038) (lf 6936777503711955402790) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 3490021404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1116988373153185838) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3244397) (lf 7674701295563557027852) (lf 13624270987)) (node (lf 95668988559498) (lf 6198817656675055681552) (lf 1099008059235991600) (lf 95668988559498)) (node (lf 100949364644900102929465414) (lf 6420223629252828135454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538181550126) (lf 1144024264971190330) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10035389090457605750792) (lf 107212584681496) (lf 7674593213570546450452) (lf 10035389090457605750792)) (node (lf 11215841098488869093392) (lf 9150485859658302554128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777863) (lf 92364077367336) (lf 1777863) (lf 1777863)) (node (lf 16712114409) (lf 1004392886789505044) (lf 16712114409) (lf 16712114409))) (node (node (lf 1261056275853262868) (lf 100066497314860) (lf 1098976176351641650) (lf 1261056275853262868)) (node (lf 33539064487963) (lf 9371729699350954491928) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820701) (lf 113254932578348) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 8559919828922833928200) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 936836692819181580) (lf 2617368583)) (node (lf 1368103) (lf 109964249628744) (lf 846770192460939306) (lf 1368103)) (node (lf 57729259970569) (lf 954858784151683100) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1116992771199516724) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174300680324) (lf 3424633) (lf 1044923084010487822) (lf 79174300680324)) (node (lf 26941055082509) (lf 8264898028930557345808) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523123217) (lf 927828389891768350) (lf 44535523123217) (lf 44535523123217)) (node (lf 15973843176) (lf 8265096218100487585864) (lf 15973843176) (lf 15973843176))) (node (node (lf 936836693155217544) (lf 107213658325020) (lf 9002812830075578630164) (lf 936836693155217544)) (node (lf 133052920774802) (lf 756688302966538264) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 819747494782468136) (lf 5973385241) (lf 5973385241)) (node (lf 15906611389) (lf 129757338665068) (lf 15906611389) (lf 15906611389))) (node (node (lf 2080612379) (lf 136350381572140) (lf 7010510435711887654948) (lf 2080612379)) (node (lf 69823216705591) (lf 900803493190123544) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 116553870164012) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 855771899257929736) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 747674507178983436) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 1008922877850550356) (lf 8560136020396645777450) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 927841584031383580) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 123151745384500) (lf 15638241449) (lf 15638241449))) (node (node (lf 113809185431691) (lf 3277185) (lf 1071934784022118414) (lf 113809185431691)) (node (lf 61026184060967) (lf 783705503892357136) (lf 61026184060967) (lf 61026184060967)) (node (lf 1008921229322158224) (lf 1116979577059967006) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528305913909) (lf 9371954912317672259668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46730922074117) (lf 116561319460892) (lf 936838893184614436) (lf 46730922074117)) (node (lf 1499191) (lf 711652307900809240) (lf 1499191) (lf 1499191)) (node (lf 9150593986187708924056) (lf 954855485616898088) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1148555360443547838) (lf 950352991003951142) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960965571011592206) (lf 1116988376039227438) (lf 882795691481890852) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 9150512885654113337368) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 1008919572671741996) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 765686706665242632) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p39312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dae11982f104d609b41c0805f20460c747e3534fa01a08e49a785fb0c7240ac17382cf1f7a4d6c80248d190361e444688708a69f403411c934f20560b9c9b548bf91b222fa9a7c239269e4dae7de804b04b94da60259367847209729b2c75f0eae4b9a9b1d35906854d7628785112686409a9a8c40b1fc54b8e11c92e2a69f4034166900504721a5c12e900d059a401411c88d580220b123d8c23904ae1ec4806863920560b9c12a8fbc8fab239c40d47a38f461f523cdc79b11a9096e11c863904b51dae19290228ec71d8c2ce876aa687104c21a533780e21552972c40f084a1c2442788af9196234a455c6a9067a0d2c45e47b181b24cfc81382530c7240ac12a8fbd094e36f212ac23900960952381c06b04f90d2e474881284a708e412b40d981b2403411c825704aa18e4025902b266e1c0a06cc2830f62403411c8299054e3fec814864704a618f412e8013005a012c029804f26863ef48138fd32026103c30e836520320d2c8029317059a03621a5c2390c7a097400993432026013c7e9804b1f7a014c008900d058a1a5c81582e7115d094e8178253269e404a129c2a72052186c14c8ffb0c8e0a0c3d8825304720d2c1a4836d1fa6013c12e86390c7e40ac813840f25ca401498b868d04d617dc3fd88e911554b96972804f04720b1405b935d13914d3e1d1933184724cc2997c8e70ff11ec61198ffb053208e43d8932f0e051ec611a900504724d4412a4253a01a08e412987b104ae095431c804b20564cde1738fbc8f63094c11c87b1265f18e412b47b184a61c0a356c4a70d591c0e1d4902f2056403411c933f04ae095481385f90c66003c025804f20523ef47e984a7265e0db43d886e120260e3c97943a9847218f412b4253a69e0ea480987030096014c129804f1fa60d941b69019266e40ba06cc0d9094e4d863ad902aa66f1d6c457d0271f7a40ac25393368e074d3c153902905323fec32387030752404c11c825d0bf6185c31c863f0c7a40ac813902f081e1bac457900513924d6e05b82c48f2f1e5c3fe49c98472097431f90270c7240ac8068fbd094e272499748afa6b61a3440685f70f3e22ba9a7d00d04724d849a79004a6c308e49ae936104ba17ec16253618752404c806804b009e3ef47e982e705c60db4815901926bf1d6c817535da01a08e400880b704ba3ef431c82e720551c0e3818299262d4cce98990268e070bc4806823905324ccc7fd43a984721c0c7e9804f04ba17f4970816707514d6e34682b8a6b31fe4473881087530ea40c747038e06401411c93590bf617f41af802105894d6611c825d0022004c1af93578c120b129a8c04b1f7a0044806823905ce1f248154703a01a08e4381934f859a0b3c7de902b009622ee31c825c8e074d441bf82a720520abc14c93170506403411c87030bfa18e431f825311760d74815902700421a3425382b91f7a200c06f87910246204419f4703a6aa40bc30d900d04720974009804b00a60d747de90270dd24d3c28888030f22234439c8702a6ab08e431e86ef04ba004c1ae535390061e44408833ca6a30abc141900d04720a641538ffb262e40a4323826b0ff61e54402934f1f7a012c12e863920561a3416782b8a69f02ac16682b6a69b23a4402534b801e004413e860105851c1e383881b11ce23429a4c41300a618fc21847c98d2e0b123cdc79b0f914d1e4738802903b1fec474881ca68b006416153438dde0d7a9a0c23904a94cfe11c80530c7e096299ec0bd057d4cee46c87f2a673189401d8250a66f36f44e583691fda097412b900d054e0a643d89028939b1a8406182c4939302f433189cb04ba17ec31c82c306421b823d8d3371ff6198c1468dbd0c8e0bc44e489cb139a004c016804b00a6013c7de932f204e3f4c30e80d9200a0c8437240d9815603643c887f9100609ac15b837f06920d6480940d98f62212406c818308494cde7fd89cb1b564cd698b933385fa0bfc7e3902d017a4c0245dc6170c7240ac34682b90d56200c47388baa6630d641ad80130bfa0972997cfbd1f8e05640938aeea65b08d402f830904d94cae3dc932991de1f8a993c6370ec1047e10285390fce2384444411d823a006408f53259fda40641b78fd2a0072c745e7807d1cf13fe602d864704d93fce7fc8ff31ffe0bec8014ff9a64a3fe417a8ff4a64b0c1c179900aa647030c2d953218d8e185298fc0bd263b1a5c163531b8cb61a4c36a45df8ba2177c3be85ad09954c664678860a62f3fec80682f320093fbe14682851fdd3fc62e885770bc53f5698b8fd506d23fc298bc36d06d63f2a23bc5d3260511ae23b846b0aa91bc62aa85b30de218543a88732a62b4bd410d848b83d600aa242c48b0a7e1212989c4130a3a18ec21a53118d361a642d9530f913e19c6475887a8cdf19c42f4866ea61b16fc28a81f3261721f4984c8e10fb54c1e2dd81f30bb64c163ec88eb113d21d624784aa8eef17542aa87770b651e863d08874a607110426853018d3a0b1a97fc1c325fb1f8c47787caa5f71fac45388f6a5f307841e883c8a5ef030416252f5835e07a410d52f3864e0a02978c349070d4bbe0cf8181038116065168a2b0c2914a628085290b02145a976c21503d2063a975c1a304014ba62dc84e709554b9e05a80b90b654b9630685fb25c7013c12e52e182ce0d7296fc2310499) (ReplayFast.packedGroup 6 0x404c0058fed06c6091a1a5d00d05e20d02125c00104950ade318846b0d11092e811807120260edc123d3512031001e11e935a8003002c7f68001200a1e5400340018002002c7f68317201a0a147fd40078002002c7f68231000e2364403900d050a3fec19283231175001e003881f0fe600040058fed046240341428ffb064a0c8c8168fc7100a203442288c30d5201c4809800b1fda08c47888f13048e40bc1b586eb04a2001401d803706aa3f4c7de83bd0fea4062123c00b1fda08c421a8251080a1b82003c81f000201c4809800b1fda08c42f68247000e3f4c0b08355077a101480c400780163fb4314902f0c561e44813400180e2404c0058fed046200047fd8317064a0c8c8069005205a3f1c1648805100e23643f9824a80030bc4038901300163fb4118834b200a147481586250d1a0b543b5836906d63f4c81782b70692000446c88070576000c003824d072609a2000c2310fe61ff4126800104d10ade0058fed05aa189411882b711ce1fbc126802d007e4cca28ec8b50a3a406245ac34b200a01c4809800b1fda0d8c168876a8a3b01c4809800b1fda235c28e876b869640140058fed04921dac3f78fc711ce0ca445a902c91af0d2c802800b1fda1e56164900c8a3b0dac9af434b80e2404c0058fed047a0c7c806902d0c964dac3fc88e70fde0d2c16f82e10a3a3ef21a5c0712026002c7f6824b846209241b58363205e40643ad902b0c4a093401f87948493002c7f682310492092c016803f007618a48138fd3262640ba072c34b0fe10386070801101c9235632d869d268a0a0245ac691116922ee8168fc7100b1a4418680af05751dae02f83090462201413685e90be2092c3b588ba900b08c43fc87fb11ce23a43f78805049617ac45d45df8a7e15042ef48d38e921d9245dc0af06120aea45ac30b0c9622ea428c5c30a451fd6024936501c51f2697380e28ed74d1c3f746e9847e1bbc1ae451b913621421c9d32f0fdd0e463b986b884d7194430a4169881e14442114071a01a002c7f68169050a3fec141838f047e0a4c814865504fe01bc038801b1e223c4c1ae85fd0de615543a083b50afa1a220b4d00d02d20e3c135823f00163fb41188391200a0b241ad83590dde059c8178fd300760dd446b439182d20e441c7823f26ae0d6a1c8c38f047e00841ac42c780163fb416e8231057622d434883b90ed640b2135c23f05e209ac00c80210502180c1b0426b85e208fc1358281003601ac1b08fc70c120bdc1c8426b85e2180432d82c7205a0be48024169a01a08fc7fd816905e24cd20b4d00d047e002c7f682311e223c4c13588e70fde05a480c86e907260934016803f007600dc8138fd31f7a104c0b3818f032e074c0e3851b0f9217f437a86f325ce1554015844508611f260b387b1847e0d7a1c9c00b1fda18a41c9902e8dd308fc0058fed05be0b241708fbd200a14768158433816e1f221c9c00b1fda18949b0416980163fb411883cd05ba1ba4817816920561894125824d264a00b401f81670f62409a0b4c23f0dde05a40058fed04623c447898635086a092412693250c56187c970902720520e4c20980510a3a11ac21944358c6a002c7f6802d007e00ec8138fd30826147421a46e9846218a41b8824a84d73fec806826b0dd11aa6815902d0d161aa2135c7f900163fb4118837f04d609a42f4864b0002017c8168fc70fea235412647f5847e002c7f682df05923ef480280b706420afa374c23f0dd20d6215bc8030ff20ae415b85f1000e09b2374c23f0026059c7e9835b0bfa1ba4377902f00163fb401d823106ea18a412787f51196234c9ae870891af092446ac7f111d2204c19e48438fe6236442183d6916b08c416482b687230b1c802426b80163fb4118837f071e3fec142826a82d30e440b4835c903b15bc2aa47b18a3a065a3cac795204d1e7e038827e8f2b002c7f6836906d63f4c817879180a24c4a370c23b00163fb480c932506c60dc4809902f071e1bbc970400b8f620a64005425d8f3e235a06cc81500af236445a400b81b2002c9a787b1054e40a41d783a31b8a4d5439c902e80173fec3d882a72052191c3709317200a08d41419013001620143ca87fb04d64cb41c08fc72046015c348902d0652235202bd0130dc24c5c9a780d91b463fec3d882830dc2401411a9317054e40a4323800b100a1e543fd826b0702408c9968fc704da015c46388030f22204412e934f201a0ca4816833f0d76048c2588fe30231002e7fd87b1054e40a432386e1262e40149a7828301b2002c1de83c320321014811400b846a0ae415b85f3000e002c136881d06a922ee11a87f9100609b400382ba8f6723a43d9425d91762724809802100221b8498b8ffb200a08d43d8828304720a9c814825d0c8e17f4135837f06b922ee05380110dc24c5c8028235269e08e445d49c9814e00443709317200a08d49a78239139222ee3fd8795100a0aec34688bb20552726053936f13921b8498b8ffb200a08d49a787b105064034135932d07023f1c8118329205a1a449a982baa6e323bc46d536f9ff61ec432382a720512726370931711a91e3e3c7800c91ab4d3c06c8da286070c0c19e46e18dc21a743d882a720524d3c11c82c5002202dc4e447938f260032370c7b1054e08e437086390d2e235412e4fe3841a3f8a9b6c1ef187d)) (q (ReplayFast.packedGroup 6 0x7846a285d108d6351c16385570ada34dc6a189a3830616fc37f843486c3309c69d8d3707a210341b089a307de0e5469a91a923160bcc17e9197267a435a9aec5bf02fa35260ce85ea9a8b35246a2535b8e5e206a69cc5d11a714d5e263811c8ffb167c2cb87fca6ab174497053538ce223729a8c08d010e00aa6a4c36108d6351c3c38d49269f17543a4872f07e61dfa9a2c38726730f2499ac82d266723ac41b53258a02106c2894d418082037a415c8ef105534e62bc85e2910b4dc44154873887220be47788850a71207e394872d0c291f8e2e884f70aea17823cfc8f50da7233c43943619a72309c1b086d30a7a15042ab87e3159e207c65e85cf03be068c3cf8d450aea15e469e8b8900fa4c940e1481f88d6351c1138d450f0e207c6a447e38446350465e46d3905e32f46a08acf0f3e35141158b8908d6351c2b5879f1a8a17440d181df0b9e17142f093331a921d2446481bf0f9623bc3f192eb03fe0f641f380ef0da61e02999c46b1a8e15ac0d185cf07d64bac3f184f711de34f43e5884180fa070a3cfc1df0b9e11ac6a385630b761e1c6a487490baa1e7c2ed889d11de1f8c97583d907ce21043c04d41845a08a46a28b891192208469d48c982f634da417c46b1a8e175c1118227159e35142e485630b761e1c6a4874907f21e0435986cd0d9634d46a084e101e2176c44e88ef10da232426143619a720d844178cbca64b1f2c47787e325d60f7469d532382fa06fa98bc5d1058d20be613846b1a8e068c0ef85cf1a760f7497587e711c220bc69b93138e364bc21b0cc2708d6351c69c8361262635142bc856d1712350c0cf85bf02fa17ac37f8d36a627150c2a0846b1a8e1e1c7e98d48a5c313f42f24361a5c235241fc8d3b0bae34e44d187490efe1e042a987290d9a085469a81e907b60d848dd83491a6d4b862eb92e1058e3512970c46b0f0e351a960c34925f140be27a84d0a05b19ec7e38614a05701f40de50058836473a7e3c6af0e9a1d8212bc63304ad13a62b084e90bb5148e2e3852290a3141c42847ed908e1fb2789c5b10ec911ae2358c26934b1f9c1c387eb91c220ba3ecc1bf0f2b228432fc8e10f9d11ae1d38d391a6e1fac6a487951346197c6a285d108d6089c2e2840b081232f43b283eb0e9634ec1ad834907a24b0232fc3b117123c4c1d38d39033e1fac6a485cd0f2a268c4d285bb0aca06fc3e687cf11d623843ec88a1049a197c3b186af0d6234fc7e390050e8640a639290278e421852811c5390f9623bc442501386ce23bc4158386a01b1b2c2654fd38baa0fe410a85b10efd20860cf83dd0ea11fae69d83a71a7234dc1d88b890e46309c7898fd3104232f42e783dd0572206c2c287ea900b17240f385db113a23bc0ce83e11009401627186831a79201e40387e28ea315942e481e7116a08023a7c7510e9e18527fdc405223d3fb6024818f0042038a7f1c50b0e9e1bda7e9cd3b07a234da7e3c5570aee15ec6a28d3d0b92138c2ed4f13876234dc0bd8b889e230c3495449c982121332476c5070a45235e283851e914b229c45248c9891e34fa0b3c16706b1230e0fa88bb86961f3215cc1df033a0ae410048b5a5fa06fa052c5d508021b343c140a38146003c052487d8e9221762e2876490871b5c3b148418d9a34d2406c7230baa1c2c387874910191b4e69a86d31a8110d628084348fd7079c2e783d907e634e497583490fd64be4453883a907f1c8c40dc5d5103520ce39188218baa207e1fc881b8e921dfa406c77d10131b043628614900f23bc44e48058fc60802401c5d707e21ff60d982148f2b309c3ca83b1171234ec0f086f90e22350c69b85010306157c28b83d107ad1e562df87948ff307ac07d82128bd7157c28085ea8feb211c41947f391de23b23f8c6830dcd1fbe09281f28f3f139c69f47958e22350a3c8c5d108d51dae1a4837a8dd3033c03e8fb088d311a4370c87b0d5323ac42e465f879a07d40f08d3a8cbb238443e45ed91d623c22f5c517037e17a643d88eb0f99147643d88eb0fc911ae2bb82c6886b145c1ebc87d11c21f6c0fa43918e161c3c30a435f914e1faa1aad30503e90d2e47587d8858f17142f142b983ea09463f188ef0fad09362b285da849707ac10a4249807e0932123c65f0cba15520b5c72f0efd01c637486ef0052185201bc23b0cbe1e7a004c6090c1a05ac1af4005847a4bdc99182c2800340340058fed00020b8481582c9200a08f416f84331f79000e02480e28003091c806800b1fda0004814829304921fc4474881305e20cf2000c247086a4d4480c824b00e2404c0058fed00023f4c001800507ae20fc47388030571001611885eb0be60012001d00d0696091c21a9351203200247fd812305e2002c7f682311042232c40482b90bd609440168003006e0b1c7de826920090ae612380091ff60d2c091824b201a0bc40058fed04620ae480283191f8e049c7de804904d1000612384350496000481182f100e2404c0058fed046200ec0b0933904a240ac2f485eb0bda0d5441088cb11921b5c1c8902c886b091c9a890190496210a1a8c8a70fa509a605b80da801340340058fed050a01c4809800120460e0412582f1046209243f788e70ff2206c134800906a10016128800506a90d2e125824726a240641a5881311d221041eb43938bd217ac35c424780e2) (q (ReplayFast.packedGroup 6 0x123c25f53158b764f9a986c05108614c1e20d92f38a2a220c3d18cbca5df067c65e52ed8b7e4f9c45092e58cbe32f2817c6b3205b1a9436f500d91ce1b927fcc0830f261e9a7f7c68311ff110424048ef8086011c29048eb8ce640b2474c5cb27bd239e349932091c315ec9d944358b7e10d215cc5cf0571237e31392e491b3175c98a48d58a024c32467c5c9260d23362eb92ec91971c7c9af48058aca2012038c23f00e123162af92ee917b13b480648b98ba640ba274c5c909d109263158248915b08f446a48a985163fba453c28f1ff1226e11e934a8407173c101484784764bca1a9c23706a509b6119826c857708d415d42bd846a0af2210c40f0841108e2078422884b103c21245198a021462260c5cb0981145e28085168a27140428942078b9e081a0ffc5cf03fd08162e782048eeb17343ba44c58b96131225fc5cb097d130e2e584c2849f08c4127483d908e20f2414c8471051222e453888a90ab229c42a47bf914e1efa3efc8a70fbd1ea646c87a88f2723a43c9484b91d2212a3e3c8e90f8d226647488bc8163233c0584869919e21a23dec8cf0f79215e47088569113238446f482591c22092443c8eb110d1e76475879c90cb23ac432484591de22220b1c8ef02c520d647788348f5f21143d74897908a233244ac8451171214e42288528f83226c3e047b791361eda3d5c89b0f55224e46588fe8bef239c2fb443f91ce10fa3c7c8e70f1d224647388c48bef22a42fb488f915a17da2cac8990b29223644a85949117225c2ca488991221652443c8930b2914e6445853890b3223c29c4857911214e242ac88d0a711f0e4438538887f215421f47c190ae10fa3d7c859087d058e3e081628f3b1f0c0b140b18f5e02c2006c79d001909be119826ea7d3068c100c5cf04014f9e2b285db8b92176a9f2c0210f61147e2e3851ea60713b498153e38e92350a125c5d704954d56116935482cf08fc0b3470384761c0a98fc23d263d4c0611e9300885b104c21646f78a161bda97bc23d25ed05b6286816c84b308e412c427f847609fa140c23b05010afe11e82be8bcb17442f245e38ba2178a2f0c5d10bc109f611d827c84f708ec13d4279847609e2293c5070a4d148628385208a4b141c2924499882e1262217c413085d10c62098430899b174c26645e78ba2179a225c41508950b0611e82c0858b08f416242c3847a0b0a267c5d3099d132e2e984ca89a3174c26844d38ba6134a3c2c5d50f091df62ea877c8f0317543c0435d847e0d721acc23f06b10d6e11f835a8433175c10c42138bae084a10ac5d70429085e2eb82168eff17543bf47838baa1e0a7f1c7291fc510ce11e8432939b08f44e652f58bae4bd20d3c1a703b5086e2eb821aa7c316dc2f553df83fe164426053dd891e12a29edc01b03294f660cf824d8aca17240e1879504991d460ce8750a7af15ec9eac6830e854f4e0aa80a28a3f141c389851ea7a31c4c3868808a79f06049c953cd8d5e207a9e5c6510d114f262e984410aa94f1e7dc9081051e42d29e2d3330fc91fe62eb87f8917f11bc2aa484d833e17aa355c6ab117e2132430c861119e1f440dd487b90f623ac3e681ba8d5310e443a84650d5221929e1c6e108c54f0643d853711d61f340e05353a6a61cea9dfc0fb020200aa9dec8c303754eee2e7819d0401095e11c8256a773197c0e153b78e9a1d2c30a485f91c2217a9dac79503754ece34184fb0dce1b9435886af0d924ec630a83910e421d0a9d3c6b1274d4ebe1428376a75b138c6fd47e1908e1f823e9c8a70fa606ea9d5c3cd0ec908962e28224a753020457653a78d5e18529d2c3491b854c0e3679302a74717143f153a189ae37da200c7490802350a41bcd3702f61f6c32f81ba8bdb17b441b539f8e8e0f7c96052e1819e417a112c5d1044a4b824e4c5d7088213bc4e4539d8cc61cea0b5c5d707fe05aa981c5d7022a4c0a28ac5010a294e6e06781f6a733033c24784aca72f06749cac17b0b7e4e4e37f85eaa72316fc0be85eaa71f1a4c40f538d90be23843dd538b879a07d2233c43908cd4e2643687b89a6b170469a538782de148e2b88522a70b18e43b153838b8237da21ac18308694e064eb89d510194dfe0c181f4a6fb0db41b381f4a6f71f9c9bcc7eb07151e66006889b0f314dde0ce81bea6eb01ec0e152eb8b9e0fac97553738b9e0f9c975500d888240329b8c57d012e057c0ae80b301c60134024848326df15440ed536b81c2033c82a4881914e22029b0c6ff19a921b6477886ca63b01ec03f8ba2838b08f498e41bb838a14bc0dd535f87d2309a6a1c5d51a85148e2838522a67b13842dd85c9091e4c243dc87bd11de233c43688a3098214ac2ed53238a0215740c186ff0b7e145a984c0cf09b604f292cc6650ace01fc21c84df08cd477e2d98fc709311c9639286730e85351e920925906d6477a6a2c5550e861a0c225451f884e147a6a1c6cd0f0134fe0ee81f48a471c442914d3d8d3a1a5c3714d3ba01648d414391fc997b157c9914c2784c20e2a5c4c4ed08ed203e467880e959f05f40fa48c98db21d9a235c8bb037d0b1e6a282c7184e089c65e81df04562e240ce846b1a8e15ac1168acf0b8a1f8c4648d3d00fa34fc3e7c1bd0b82033c3e7930903e534de0f083d102f607d269ac0cf03e50d863868614858f0d841e68c271a76) (ReplayFast.packedGroup 6 0x238466d54f5a5ca1f9a485c0eb294253d4485934f1c1e53ec1118af9287305f41d182c71b8e01eca1c54fb9c1a339c0ce94fa921705f42df890b1ba6382c0cf89cf8bd61bfc6e1490ba9fe2426111817d0b7e10242058909121614d40cf8dd70e9210043c08da50d661b2c6e68dcf09ce03c4a5f94650989242e0be85bf197a17ac32f86f911421d8c2ed84e7139d242620584091212242ca518af90bd6206c37c9501a79a1d8aa7fc22f0246528ca7d54fd894237e2a7dc17d0b7e10242058cbd0bd61f3432f86f9069619c445087630a2a176c4e784a103e6077c6738987131253e24e7cdfb1396273ca7cd3cd103553d6a7c83a729e953e6a598e0ca9eb03aca5094f4a9ef52cc67354f582fa16fc204883f1bae067c65e87cd0cbe0d2c33888a11bf614542ed84e709422be40f9822303be339aa79c57b0d061202a0bc22719c2377ca1592fd28b137be1d38bac8fdf157c0be85c50b7e0674a7983a71bc6505ca278def29ea1f9a3ccc19d03be157c0be85bf0f32145c43c888326521f843f781fea9eb197c81554f3874e2bdaa78c8450fad4ffe37c93fea82b156ca0a48d3833a077c0be85bf25de17ac3e587cd0df24ca41a5945903ea37941e688d2a75705f42df94e915f217ac3e687490df20d2c9d5541783be15d42f08df909d6033ca0b8e00a9df080428e8516a9db08b457b94b315f153ae05e802aa9d34bbc57454e78c5a1d8aa5dc11509a5529634e831b058503aea52822d044e2a9c6088b61189606742af93a3188a01f40758c4f297631049a78c510e32310c2af8501033a173c3a3944f03ce0f943f287e706be215c47b843708721dd462486b309e2132c24688870b7a311aa5dd3a3188a01f4a5d54e589e21b3c37240eba74631142e2942109aa13c46238c49083603bc21c80eaa9c7510426254e189e2132aa6fc59b0bc1529662694a5269e3144a6f8787189d537e1d394a5989a312c5b094a11882067ca6f8c4f29c252946088c430f0e31443a483f908021e0461e86cb07b6312427094bf113a20ac9898c3ea9c331045b08c4b189a310c4108181187d537e62094b318a2537ca52819f187e311c0c084e7037e1e54a5f54df8e3e067c2e485b70a02310c0f383dd28b21f9c994835f0fda227447b94bf09aa1d1c42b85950eea10dc259848d0d66132c62454dba9b62ebaa6ec6870dcd536e3c38baca9b31e1c70354d7a97e139ca6acdfb0f0e37e2a69cdb30f0e36d2a68c0b70585533e627878718a153361a481bf070e532e41587caa993135437354c7882e16caa62c9d91019530e228873aa98322540064de98d9637a2a5fc5b70bb552f636584caa97750ac3e5932928b2310aa5cc5b728da5162967c41b259d52de1f380ed040952d61f08202a967102441f4681833a06040df85eb0f96161c99492ea8cf319e43408614a9631ebc00654af8c6a1c52a56c7871b8d52ae31a86930c29223e447851b0841515e0779457098552a60778138a94f03bc0ff544f83ce513aa52caa704463042a51c19f033a2ba41118cd6a94352845d485651c0952862af85591755527e03d93d890a7214c3fb549d91da235c3b0818d2909526e38d873aa933077c975549783be0802a4ac44b0aa9505e0779416a92703bca1454138a26504c25754918b7a21d4a098512a91f2114431548d8fae4ca4436945da8ba07faa45c68709ee1222a44c7f900560404a43c0e302ad437607790dca90b1ac421854838882132aa40c1df03e951fe365877ca79b1ac49e6547d891e2112a3dc5410aa6076aa3cc04d085d51de0778202a8eb10e49905473843651c608681110055211e0358846a8df04240ae46b58d6e1ad44554d3f879a34faa36c8070bb551ae3a487230ef9430620d80cf218151a631f9342a8cf139c2ed54658da6228aa30d4610a2d518e28a94618ce2517e44f85daa8bb14d4260545b89b24c82a2cc3dd03ce4fa2a2bc59103fd51562e2833ca8a70d2c0f9545180fa06eaa1ec0cf28790ffe1ff821488d3106c2de84690a291f663ec85daa89f0f949dd544d809a10c2a25c19d01de06f4a24c65f11d1511e05980de9033154c10a47998bd2145a19ec5750bc503ae232885f11d103a609c814101d603a4078833d0f3220623eec4ad10d21f72a19d4331979511604e801b031d510e3bf877d07b21acc10284c328831b4c3f4543f830217aa9d5d3ab03e950f62e0834b10ca07cc2c884aaa877012406d543990f64c8aa1bc0950852120aa1ac021031d50ce3d188f88dc31b8428948e98fce21c44745431903e1df2a17d31109921262a16c725276e1d92a15c19f038550a621c84c0a84f011c217542581321a1c0af815d090a0134a11c0b301c550862bb85e0a83f14fc2f0541d833a077c0ff541b8eae16caa0cd32903fd505e0f9825103fd1e7e3cf84bea82b106c28a84a9282721a443f541184be0ab2a07c0e709854f0e2de841b27861452a06c56d262d502e450865f0aca06faa04c4530a29501e31d8430a80b17142f254038aee179aa00c59109814cee3708464a5bf4cec96f53ff8d4a1d8a9fec3c110894fee3a48780a60f17040be9306a7f31e6444753f78e5e1dfa9fac5750bc14fce3188430a7e31a1c24245e98bd206f29f7c5c30ada17829f6c78f0f894fae34e82c4a7bf014c31f9366a7671b2c9afc7490ef94d2e9e8877ca643)))) (q (q (ReplayFast.packedGroup 6 0x3ad228cc51927270f7c1f58d1497bb2f749c9878707be0fac689539397ba545ca8d85b727263404a5c8b86a7270f740d18beb1cde1bfc9f04bddaa0a3acc5ee8d0d1cc23adc2db819d272554ce1ee8d00aa2f545c7695505aa0a530aa98ce330f0e38daa95d52b2a6654c492f82e9210d54ce16482df05ba422aa98c2d105a64262a95d52b23f641b416b91e4aa5754ac83582e323d154be16482e105ba4a02a96c2d105aa4a9aa95c2cd059641c2a94c2c905be4252a93d2ab214e0b5c93653db801e4f6aa92c04f19db18f49b34ceb99da33ac1f683e31a0533ae67583e51c4533b6a9183df07d633b2a91c3e707b60fa468b552187ba46eaa8fc011004206523a8ce9f1d72342c1f287509a9316dc6a4551d9796396c67d88211cd1546e7598ecf1a5a208460355199d5e1bfc72e551787ba34c2a82c3e52a09540e2b19502aa2b3b2ca89c7871d9d5446280845310f2220c338882f0f4623740e084590e754f869f08ed2aa1f2e1c3c38b82aa1b2f9c3c38beaaa172f64a84c78717b9541668487871a19530e74e87871d4123960ce88b5277514a6085815c8a333c0ca828ed488a71404294851908a607043e587a3105e2394a61445388a6117c41788db0e75512e03e944aaa0f068c0cf8b84aa0b34cc4108c0caa0715742b58c0288f716f428b446d88f611b42aa46518ca619442aa54ff8b6e145a3b5c3cf0ed52fbe2ac855f0ab62fbaa7ecc050aca3bf2a73c63d0e2950e643284ac8ea33a7c685875117b5505e31794e6a37f46fca0b836728714c6e98d86e4a9ef18e49b354f58b7a2132a21c19f27c147162eb85d5080546fe8e29443237d53b674883eb1cb5536620d85149bdf03bc6f754d780220b0aa5cc6ff1099528e0ce8d0aa8870d8c8c1543986e245daa0bd4172371507e27885e4a82f0dac8bc53b59102209a9d5c3df26254e764188351037d4d860cf934d86920f7c38f90c7a73e4cd41c35027a69a204a6fecbcf25de397a6f7d0311f8204c486a48e1888213b424441998ac6233a075c0eb03322ea4470822d044e2bcc67081df033a17149d18deb0ad201f46f78dd1269e38246e0817b037a1f2c99493bb03fe0fb407380ef1b5e37f427886cf283e13426f7c22d15e64e8c6f5807d0ad2505a470cba9294238144708ce11bde088c5798dd1033e16ec6e087ef0cbe22842ed84e71be923867028ba911c237446f7d34f1c120e9ca6c48e19b8205ec4108dde8fdf05ec0df419981d616fc0cc822d044e1fbc5488b7903be23845d78def173e0e9c5d68b9d03064c8c44187e103e6033c5d24defa7462e8c2ad85c50b9e14040d194990e3e1f943f3867110ae10e45d384f128422eb49918b9c91c3089c5bc934f29662e7c5d688e10dfe2e72470c71b0aba068c2e7850111c21f943f386711112215c2898437083237bc5d1857509ee4e742404def88362e92470d4591741234e1a581f68fdf0664113822d01d616fc0be855f2746234c1d387ef19ca2b0466d807d26c221ec28b47ef874e05f42df819d11c21fbc2f586ff1b722bbe0ce94f5289d23869a78af92872383a469d3a30abe089c4698aef033a32f43e59329289e52646e448d3a74617142af8227045a23844698aef99ae336c0cf930719b9234e0be85bf03be06749d587990df22bbc37f88d31b6d2bbe6ea8e0f1bc61d241ee8765079a0ae2470c5c5044e1cd42bb94f729da1e6437c87250812102c41f87630eca27944f386b1276d0666075819929422eac4708b9f269e2ebc3c38dee91c316fc4708baf15de0f345d08b9d03c24e7c0c181f51fdf1f7c41d4aef91c22ebc57786f91fde52645bc822315222e742df81830a2e19c444f85db09ce2e927f7c6f90b7e1f94338851703062e72577c8e1175e16fc3b186a50d621abc5d28aef113a227c994834b10ca52645bc82231522038427380cf095e12b420d8591091e2e8c0f98ba70a2213b48634aef926624c42ed878709c62eb45d18aed8af6273e9eb8725204d2386498893329662eb43a48ba511c24f344e786cb174e13645ce94bf261e4c8a4e7c78107f22de43718ba109aa52e2485c807297d23863a4881b0efa0fe41fb86cb16f22e6c5d381a309b2123c07b944283335284075890b11c206641d38e0b02fa273c1118af507460b1c03d81bb0f9a19c49918dc2939f06641d38e0b19c606740be85bf139d0666a508aec83270664009819295db2bb411183a70eda05f41d182c7294601ec9da94d695db2bb40ce83a71fdd2bb61d38aed04462bba576c3a715d93fbe3c38ce495db05f42df8cbd0f0e1f3432f8ce5069619c445081df0a2a176ca7e81f291c323846e9819f197a370c3e58835273e3782470c8e115da088c7f754fb89ce033c46754a38f0e2bda7f7caef033e1e1c6ea4aef8eda32f43c3865f15ee2284a6b4aed91c208bc09194a3197a1e1c3e58dd519ca4ca4a4c48e182fa16fc1d782c711c2088c576819f294601ec0dd865f1142176c2738dcc95db05f42df8cbd0f9a197c33888a10a2a176c20c84d515da13a427084e71bce37cc2bd8fee95db16fc65e865f1142176c3e5882b15d22bbc465930709b22b94576930315e123861d782c702fa16fc280822f0246528c65e87cb0f9a197c1a58671114214542ed88e119ae37340ef84a103e5238641593290b9a1c7ca4c88cb105e261c4c48cd3089e) (q (ReplayFast.packedGroup 6 0x404c3e5441f89e61e344ab85bf197a1f341a58d371d3e107c76a49579d623c046958ecd07d606924a9c3d501d523162df85ea8f1b067ca5144f3980a2f6c5c28a9f0b7e077c60694990fca0d2c0f980cf17ed114e40d87490e5207063b294af0ecd03a60748cb303022dd2074c17b03063012056c3a3075a0ebc07480ad08a632cc63a8c850a02157c0cf81c10df2171498b85e5067a15046478c9b1d0a0d2465d85cd0e3e0f7c1c3883106a22154462843900fa32b42798aba838307044648aba8383067c6598c750302157c3c68c9b00fa07043e6867108f632923c6ccb318ea0604a1e445387460eb41d780e9015a114c3c688c928aa157c0be85bf0a2e220c3d1884d1d46514459548c989fa50123c6c3a3075a0ebca9b80e9015a1e343dd8b528f1b3a3c0bd85d90506171419e8ee100fa55347e4829f054a445c88a86470c3e1e34334805711f9114e1d183ad075e54dc07480ad08a63ac4747817b1dda2324a7a8b52919350140bd84f309f23bdc77085cb087215a44648f011e7634ac0ef88b51e720f6438b881a91933bdc2e5871f1e711c06083821688a70e8c1d683af2a6e03a4056817d0b7e1be42e29317067a15042a18e8508a63ae47518e9f1cbe07841e893bd110201f41f183e5165638a47e98d0a88a71be42e2833d0abe067c2298e79260e3a02229c5c5262e1504742854302fa114c76a83d106921c04440cffb22411c0676a83d907ba34cc10a81e92a81114e98b85430b8a0cf40be85bf083e1c041ec83df042a3af40ee85b108a61d943ed938a8e03067c19e855f034a3af49838ec488a71c7c2e6819f0abe140432f865d10ae502446241a58e3e069220fc71f033e4e4c0d08d15034b0d2486341a182fa157c0ef88b4815b30145ba8bcf17b62fa41a483d103c2060c2df850112a6255c22986f90df61c042e29317067a15042ab8bf11d0a30342e6871f273e1d1c1ef883d107220ec44588f911061fac3ef87750a2a0e141c381f90c961a3c20f81a1034a02b49fc445397d20d241e881830b7e0dec41388810a2e155c98b40e9875a0e8c074845327ba23242e281830b7e157437f932311061f844148be303c20f440fc837b06924d545ea80cf152d2f8e2f284d5067a2f7c9aa941f17c22a645f1841b019e5242464cbe517ae171498b85e50a825564603874910361df420288c8aab307842e68747273e20e441d87eb283e4eac5f98bfb0a6652e62e094b8aaaf0d241ee93392a694f7622980e9075a0e8c5b88b670aba1bfc38d945516d62db42de841b0a2621e443f867110561fcc43488dd0e76198c9ee8b68aaab2dbcaa9c5c5283d55462a19316a7bb2db438d953516ba3cec5bb83df0e8e1dd435985c50dca1b7ca0f84d50d4a4f745b74e858e923a12aa7c4050ec9552e0cf819d182d50f619e85b50bd540be38d8719190d3f4e1fa810704313cee59185e30a82150c7e94e9986920f441bd4b238b3e16741fc8819169d114e07483a308a63cec99188830f464bbc5914b4f87f21dfa593c5cd0b962d3a591d32311061f843d1887f10d24c6443c886d0ad616fca2a85c50bca4d54a0f84d51d322c8c5928b27083610e42478463095212fc331902e9d3316fc0bd81bb1a6e01f474c4f3b81d2114c0bd953707463cec75385c526aa53d45944f3b8e3603a4229817b28aa15aca9b85c50bca4d54a0f84d52a963cec5a585cb08723ce299ad335273d3ce60cf817b0fde3ce48114f3b833e1c6c2b5954500fa3cec79c87cb0f9a55344178451087250f4773554b82f62cf476b94f5819e552a229c3a308a632042e29455192e32842b585e50bc64d54a0f84d50a862adc654807d0872123ca7a84c110e2197ca1554f581ce03c40778c5f183e4cee1fa821888a7515407483a30dfe06042298c7b29ea324a229c0e903021bfc2b583a30b8a17949aa941f09aa4cecaa7807d03821f34338847b08a61c6c63e554f8ad62ab455a871b0b96544299dc535033e31f4556841b08f601f499d40e9875a0e8c07485010aba5154aa78c6d18ce2d94635841b0e36067c2e2945518d617949aa941f09aa2aac637807d0b9610e4417885b08c9553e0749537074616fcaa7817d223617149aa9551224a04c4aa5c0e1207544962ae81bb1f921f3415586712a964492aa8d45526aa2c4c2ae850126aa554458a887929b15546a2a9355283e2c3c5898b170e36067c439c5cb10e5553e07483ad0b8a51545e28bc7083616fc2ae85e526aa507c26a8a951792033c21c886790ea5244433885f0e72118aaa6d12505563f22aa5c7390a2d4d4e2ae93530a2d03a60748e68aa93077c9dd554787a63702742c765080a206a3ddc5c526a903a61d68bcb18e2551c3ed87bb10ce03a4a2a8e7481d3078450f8a1b0506501426a84f109fa3a1458c8e7d091e01f406785c1095607dc0f9803d07a605c40745547875a2f2c1d18e5b0cbe1714aa355458ad65512aa3c56b26aa0cf458c8e752a8b01f4a155543822a085aaa0c359223954d60d19534aa7f0d7c418553d81ee538aa9dccff179e541c80192ff28b1538ea718206a82716f420d9412aa73447c1b19114aa6f0eb40c9553587ba4c4a45ac1a3116a4fa2a25c4392895546e9da837aaa2f0c8415f55059d960d2475754b9891e222a9f0c3db056249c25eec68709f612123a8c5430bc514665ee85190ea2) (ReplayFast.packedGroup 6 0x2fa41ac85530692206c8ae83df18193a661d683af015a302460280e917ee341454f822308192fd60cd934c96fb0eb41d7953707462f6c0568c09180a03a45be8a9f17ea2fdc682c5590b7e139c06785db119e227c2c888650ce212b49ff851697eb0f34205888122362eb45f483df066e30345bfd3e317792df607d8107177a2eb45f482bf05620f6c8a3441f875a02b4a8183a3083e2df45bf83f917ea34a46888d0717fb067c2354bf58b7e4c8c44187a30fc234dc9778d0296ff0e8c1d680ad083e2df420484052a0654dc5bf8bf51d5e2ff47654bf582f6447c1e8951296ff4c8c44187a325de3aca5becb7d12af255c37f93230306542c441950d10523a625bec3f917022df45bf89418dfe4c8c0c183d10692546a20fc3ad015a54dc1d1841f079a102c5fa86ff0b7e4c8c0c1888310521f841bd837d1a0a4e4c40d93dd03c20d240fc894112862e7c16f82ed279a45629eec55316fe2e844a38945042a4f340ee81f905be0bb48ac53939a0a107c1e683a3075a54dc056840b17ea1bfc0c19323110620a41bd950b06925432682c41f07460eb4a9b80ad08162fd499188830f464bbc68252df8cd6020c892c7ab116d341620f83cd07460eb4a9b80ad08162fd40c186ff2646220c414837d0ce2227c3f087a30b7e540c68294bf224a446c0fd84d500ea04dc16f80c502be53a2682cd371d3918961a2862525be20525facbf51a0a255ca81951517fb067c235934d1dfd11ae0bd85bb08d52fd61e6950310361d242a987290f020d6c5fa8bd717022ea45f2824b069210045f28bb926024f825fac17b17ea541488e4bf582f61d243c0881b0e5a154c890911b223a3ce45fa8d0716523a6c1258fd307864c0488c4bf5a2420d241c08d11222e08649f1806b050111ae2358d368fb3139c3ec441f87460eb4a9b80ad083e2fd45fe840ca18f02dc6a05013891e130a79cc5bb1e7206ec09b81310bb64c140fd4f398b761f3432f834b114207ec09a931497fb03ac1ea8bfd02f6454480982231e71404e0bd83d52a0634a468385bb033e06fc68e87cd01aa0d2c0fd4f3982f603ac1ea822f1e722d4419b84011c8d3ce679c80e1168603548214f398b7603340fd87db0696197c44f8f3903752ff607583d51702088c54e80cd27c62ee4070833721312fd65fa93230ce2227c44187a3030616fc37f841f075a02b4a819537075e0e8c97781bb118a01d429b93530cc62ff279cc13726292ff6206845310361d2479c85410a9e1ca43c087590e2a1b2c373863b09aa121c2ed84ff044634225fad3230ce2227c43c886d030616fc37f841f075a02b4a819537075e1034229881b0e92167c2a987170f024d4c35986cb0cc63ce43ac86e709aa176c5c18bf517fa086c247940e9e73254c8b3441f87460eb4056841f1a0a542c759d32311061f842df8d37298534167578c0b8f0e3aca20fc3ad015a1034a81841f02f6067c3f787cd0cbe0d2c33888a12646302c6968eff04464c545aa84e71ddd302e3c38d2904462d4477585c1019e254c0fd441f883e255e6018787180d107ea8193230ce2227ca878223083e302c55094bf09ce2fe220fd32310f220d43c3939f17cd02b6a9b83af075a0e8c056840b0812089c116841f12ae3ce48098eb91a0a431c5c08b87264621e441a939f16fd431e2b5819f0fde1f2c3e6882b0ce24c8c69693ab1a2134165be8d07158a05ec99188830f4606ec9d1807d1a09404e75c81df083e404c863856b033a05ec0df87cb0f9a4ca433893231d66513c74d50c797ae157437f89530869404e20f901303be08b486383eb29321f943389323153a2fcc07080eb019e0f5485750c7980e2a842df93230306220c3f081f3019e2fe2809c1a303be08b42b587ef02f622d43e683eb069619c49918b5501d60f5406681f09e73255c1d183ad075e54dc056840b0812107c1138f3920262d7460f954b0dfe06042f585bd1839404e8098c8116ce1bfc0c0954b0bd616f463e50139f9a431c8098b68a18f1bfc64550138ad6068c80981810d0217ac2de8ca6a027322c7e6d5352a7e51624abc3a3075a0ebca9b80ad0816102420f822d044e255c6338b65182a2aac2b593a318d601f4a1587cb265237f6a2c8c6892af0e8c1d683af2a6e02b42058409083e08b4113895717962f045bd8a950a02157438d8dfd03463f347fdd45917853f362e787e70fd2215c3de84371f9a2f240778439178a15d4a458bc700ea033c26d81389f9b13c436584cb0b5a1e026fec1a303be173c38d85bf0aba14045e883eb29321f943f387ed10ae23e421b8bc30e8e1dd444386b3091a12eca708bc892af0e8c1d683af2a6e02b42058409083e08b41138be312ae396c67d8b191bfa1f9c32f9545274639d279cc0ad08120ebc2058eb98b8a114a6fed4591cd12f8e0cf819d19e1255e0be85bf0a020e8c1d683af2a6e02b42058409083e15ac11381bf0bd61f2c3e686f926520d2c338851512ae1714229876519e634043a281e10b9a21140f9849d19ed255e1d183ad075e54dc056840b0812107c11681df03fe07cc4ab8b0f293217142298b1e92af04940938fcd0e720aac8ab441f845a089c20f8bcf1d1e31d46fe8cff163a16fc0be87cd03be0d2c0f980cf1d01107e116822701d21714229841f196632145ba8cbb1846552c2af871f07d606fc340916109e7))) (q (ReplayFast.packedGroup 6 0x107c6fe87e70cbe215c0d281c3054a4d9c22b8053090a31aa20fccf709b233e20d2c19f0cbe1fac0e1838b00ea50420bbc0e902fa00141d18c6681d316dc2b280050746145c3c38671113e03a420485eb297e14dc0cf84d526a639845048a070cc61dac40d40e9800a54dc1d783a30aca16dc28b8671113e35243c3944318ce33c4730931507f2206c591912b09aa1ca4229875b0e2a18bc3734005883e03a444086ff0b6e00140c0884d01d2107c44080050dfe06042db85eb01d2107c1d181a5075a02b4a8188811252001437f81810b6e145c338889f0f0e14dc9a9866312da25bc643881b0ed61354a5f4005800a24a420f80e9034a0eb41d18b6916ce1e1c1a48b770e92206c3c087290d820d6c9f182c101d64f845b140059252107c44085b7075a02b407495030b9206941d18b691256249c5b383490f0e2ddc9f185d50e92206c0bb8b630f02151c39493cd16460f6c360835b25922d840029297059e49c2494c881075a02b40749503083e0694a9b83a3125216dca8185c916fe2e141fb8176970b54243c3950f1f9a2faa5bfc3f916fb1e1c5bb4929881210141ec85b70dfe06042f5911f033e06745be83f91a060f3c66b49258c121c520c2c09917b905de37f850116d22d74492892916ce2d8ca9a84f303461c6c4168831105603d407b80f30ce2215446d85170a26526c0c2817708a21914a584b7d8f0e321c37f85b70302145c43c882b033e1e1c9898c90910303a420f81a5074622046408c8b1f9a307c1fc895292af255ca9c836906ca45e24abd11d23720dbc8bb488181d2107c0d2888112a71e1c65a4881834a0e8c1d683af015a107c0748c8116e2067c4be897f2a061d2440d87810e524f8c4048c8b06b6317c33f834907b61dac98991bb09aa20c420588a508a616d42ed40e9834a0ebc0748cb287934f141e440e9883e06941d783ad01d222020d7c1e9035e0852440c3af075a2dd41d18c85033e16dc2ac81bf0f9a197c4a9867111422aec28a85db194a106426a841b1102326a4a9cca50fb316dc2ac87d8918b0d2468a441f834a02b41d7841f196d147627d815e8a330d6c37a86ef0ec913ce1ee81a32a6a079c418835f040d107e0d280ad075a2dcc0d280ad2a6e0ebc1d683a3083e32c40c0950309e614640df87cb1056320c65c93ab191914660cf8c8289e71bfc0c084f307b20fe46848d13033e4e7498944f38302206c6418c8d0e52067c1a4835b0bd644742da840b08a5107e05681a50746320c7e68c8c834b02b41d683a3034a107c279851903463f345f393951d9514665ec8eaf2a3206740bd88c489e70eb4056841f2a0606940ef83a309e614645eb86ff086a0f445e94519883e13cc0d281df075a068c7e6851907b208043f2867126462f9228cc3ad083e13cc05683a312ae069420f8fcd09e6077c1d693e317ca2ed4991851d26e513ce0d285bb075a02b420f950303be07f40ce817b08d606fc3e587cd26520d2c338820103ea4c8c1ea84f326e60f6405683af075a0e8c28c93e31c611dae9e686e689e706940ce83ad015a107ca81817b037e1f3433893230746374220fc1a503be0ebc1d683a301d2107c2dd84f317b63ac40ce8565037e1f3432f834b0ce222840f98515262a128475444f3875a0ebc0d281fd2a0e107c2dd80e903be13cc3b58565116a06fc1ec87cd081a0d2c9c5476b875a0ebc0d2841f01d2077c602876b12a62fda3b5c3af075a51645f444f3875a0ebc0d281fd2a0e107c2dd80e903be10242798c050ab21dac6068bf712a64dcc5bf49538ab216ec3f29329069619c444e882783e6145425085da8ed7077c38f83eb29321f943f3834b0ce21fac28b937d070d13ce0d281fd075a0ebca83841f0b7603a40ef8565037e1f341a5895303e9107e1d683af034a02b41d18eb518123bf40d083d907d60f9c78193e31c9906960569537075e0eb41d1841f01d22df427983cd081610145c28d2f1d6a3bf42df855f1c163b441a4876b0df2209c1bb8e99034a0f7c7814e9990361d2459187810aa61ca43b08693042a0d6c97b914f0592450a413c1e1104e1f7c0fc80d51de11dae28b93b50ed52e16279840508162df41d683af083e03a4a9b83a30aca0f3488d8f39170a2cac5fe8b36970b2e140cd819f0f1a3f4c1258dd51d3e38a415f82b122312e1688d85650b7611ac0df8d151bc61f3432f834b114207ec98a80c5059a0b9c26a815b2232449c083931e89e72df41d683af083e03a405683a309e634bc695878d0b76159465e87cd0cbe19c44508515262a106426a8d21260e341468d8acb110302649f844f396fa0eb41d7841f01d202b4a9b8881033e13cc1118b850b7615943f787cd0cbe0d2c33888a1262a3a648a881fb1e722d4c28a84a1168d3a661d6895309e52e160cf8efd16ae16fc65e87cd06963bc406781fb07aa382a279c3a3075e54dc056841f075a03a45be84f3081922061d183af2a6e02b420f83ad01d22df42798eb51d6210341118b2b1a0a3aa2279c3d908120fe40d28e9f07a222020d2c19f034a3c047818ed50abe11aa0d2c19f0e3e069476688c5197a13cc4404b7d875a0ebc20f80e92a6e0e8c5ed8b8516fa0f6420283f507f22ef46068be90e3e4e7c3a383d1069220e499991510fd623c41c282ff0ee92df65be92f5075e0eb41d18bdb01d254dc74c840b0432) (q (ReplayFast.packedGroup 6 0x17042a187d904260f641fc8e6b03ba3a541e9884c9437150c2cf896980920134290479f8d6e10e4247879f0ee924f64948939891e39fa494c4d5098210e427d8e76904f06bc4134927a76e1d9a484c749279a4d2a433c15d05561b92426c7470b9a1adc247877511e24ccc44383cb1e6a0bdc7cc4827a77e122a3eccdc31cfe00442a1856f1fa6086473b8e6b057e3874084814707b60ac474384d7250d1dae2e38520891706bc10c82170362122a2f5c1af1fa6041c0d8821702ae07ac047802a887b0f6c735410381fa040c015443b809653da200c3af080239e42718e8088030ebc343817f1d121364740417f89da05d636586e4815b093c33588950fed01761d6800500ba2d941d78bcf07462f0438d80ad179a2f2ca8182830bd62a540bf864d0b6e24fc49d893d12721d241fc8b4f08021e0439493cd17621acc365880902ee2f2430b86f909c203c4a5f889d113e228443686711112130c26285130a2e1cec2498439087610f401e8175298219aa0bfc3ad000a02b402e8bcd0bd62f2c1d78bcf2a060e8c5e08b7b02fe2f0a2f5c3ad000a01742f58bc28c9b1e1c5e845eb875a001402e8b65015a0ebc5e7950307462f045e58bcd0bd62dec1118bc70c9a1dac4138bc508361f6427186fd011e2f2421784f525ba1b9c39c86a528251f663ec86fd179213d4a37482789f650923ecc4d509b205740848bc88ed70eb406a8b9c8dfb106c21c85b710cd19361d6800500ba0ebc5e780ad179a2f2c1d18bc12a0617ac5bd8bc70cc619fc3438bc5085a138c20d864d09ea2f2421c846310be249a326c223239d17ae3c3945917a24ca444e94bf178e12de26a84d909c62f245e286cb03431a1c372417f952a5164994889d297e139c5e3405d800a02b402e8c7307460014056805d1cba067c74681a119fa50cc0bf41a187460014056805d1cba3a340d083dd1cd505fe056800500ba3a340be85bf074639740cf83af1d261c6c28083ad2a0654dc0bf864d096e100474a85cd105e1bf458d92ef0bd61f3437c834b10ca19c428a876b1cee4c0c74387b50ec60f342058e7f03f6129c89347b58d4a39fc26d93988ed702b4002805d1d1a0e8c72e819f075a0ebc7499503260e39fa37ec43707ea061411181071cee085c21c85af1d0e1b3c269464d8f9632f225bc0ad00ba001470e8e8d02fa0e8c72e819f075e3a4c38d9537105612dc74a83e9071619342048e6b0e8e1dd417f911a8c9b454c17982fd05fe451c866916f017a4c0225bc0ad000a0174746817d074639740cf83af1d261c6c1d6950314522894a9b82830eda1d241fc8b4f0f0239ac39493cd07b620240bb8f430716185c33f86f904ce1e2c8b5951111fa015c335417f9d1a05f42df819f08324bca074c17d2241017600283af0746017472f8e8f033e31d474085650b6e05f465e87cd0ce2145420c93070fb239e40c28b1c80bb001402e8c7100ba00140bf8cfb01d21be41d18e5b033e1c6c2b285bb1cd20f74a2c87e72652222432f889d0e76070c2ed866300ea135423081a51cea18f4242805326cd05fe07483a3000a017472d871b143a28842b28c710f0e3a44200874907f22d3c7348e1b0f021ca41ed88090cfe18f43b581a509aa228498a40e9800a01740748a1d14421e1c3268e9081d30e8c002805d1cb6067c38d8a1f143615941d6828319f631c42dd81df1cd2547473e83dd28b2551c0bc81710fca1f9c994834b0cbe1fac44e939b03ee070c1c585db0196016c2718ff880bb00141d180e90df20174633817f096e33c45038a090c9b1d245a793cd02ef1d240bb8762896f05f42db856503be4ddc3e6865f069619c445081f30a2a52fc2508e5682ff1e1c730405d800a03a40cf871b0dfa14042b285c90506209c25b896918d231b41ee882128b205fc3f393290cbe1fac42b889d03860e2ca5f845700ba193426c84e7087e1e9404144b7833e1c6c2db85010aca17240be92ef03be06843e587cd0cbe0f9c994882f069619c445081ff03e61454a5f84b700c202a401c8129089e128407c842110961ed2413c909109a00142db8565182a05f497787cd0cbe33cc67b834b0ce222840f08826921300143c3819f0e3616dc28085650b9231dc0be92ef0f961f3432f882f0ce2228428a94bf0832113c73d8185163e1f64741484daa6e03a437c87870e721c6c2db8565075e0e8c3a483f9169e1e042a9884d02fa4bbc3e6834b1102102c22987630b3e086c49493e30dae4c7c8ab914b05962422494c6d722c522063a48b4f0aa60fe459182151a7e114a426c749169e0fe4002896712d622049e6892902ef1d842058b2281d303a40be8177109a001461f8c6912d6259c3c3888118ee4f8c3a4881b0f02314c39493cd0d820ac440482c1251a4984944863d16ff0b848f549298aca00143a4881b0f02259c4b58729279a1b2c63688090ec631bca0b863d09b20694493c8a1297d22060028c770e921e043668c5307b631a2426c0e902fa21343c3800518ed2136204840507b205dc0cf871b01d205f42db85010aca172400283f907ee2134331873b11b623744719329105e19c44528dfd0a2652fc227868719e9213638d8565110252fc26a884c910322749948dfd1829213628085650dce1b9435886af0d960b0442691c1297e46748d7889d05964ca466a94591b7121360cf85650b92) (ReplayFast.packedGroup 6 0x408a08fcc73163602cc08f80cf1cfd047e84d8113866e370a087cb1b01e231cc5e6819f1452289497a90fb2206063c86681ef206e043c10d81b1005602dc87a82f905e610f41c587f510ed043e0f580dc820b2c6c5148a25020a043c74380f10782443a087d2f5021e086c46c85af08921332087c5510362133424b802a820b2c6c1788bcd1cba067c749871b0ad628a4512820b0412093c0878113020a00ac08f816d02de06fc3e5882b0716068473b809d00fa402c17f9024823f39740cf8e930e360d1c1c3883106a2047a127cc7316363a1c12780210166063c1e092cb22d207bc85f424f9d0e31cc58d811b003601940c7824f07824b2c0f780dd217d10f649c84c28783136c73f424fa2d2454c09b8fd0820b1acc2eb8e5d0e3615ac5148a250a0e043c08984c90056041447985c70b661d143a487751d29047e72e819f0ad6141c0df954502de39dc0b6856f27921bcc1ad4105833e197c3f581bf070e05bc1a3816c82030e8c21e8e5c81eb0e8c72e8a29144a047c08080f507ce33f4111882681eb040407a811f075a2f341d18e5d033e0ebc749871b0ad6289c5148a250506041441391ab1eaa3d5c67e83c107164634418829905420a7c1af885522f647247ef820500c200cc30f824f0c8a116407b87af0fed0f0617f82fd239a436410284c70fd23a1c369893c820b067c205822302a605346398cfd03be22d49f481790fce1fac1c582fd143904061d1805d080a04040828e950b8e0f021e2d1a905e60f2a1e0ca29144a09963a482118ece24243b241759cd60bc43a283c1078a46a48cb85c70ece0bf498f90d6820b0bc43b6840282030f6407a84d5074639741d78e930e360fe474a8e6b0e8e39fc27d84f51cee1e7c74340fb84be1acc17f892881eb047c1d68bcd074639740cf83af1d261c6c2b5805d04ca03d41ec810519fa0fe474a8e6b0e8e05d40848e870d6e1dd4479865f037e05bc080820f042203ec2028a29144a00ac2e3851902d905d674a871b0ad6057415282ab034a23cc3ba86b310cd041607a83d904ca0ebc74983a31cba1c6c1d68bcd0ad60174082815d054a0aac0d287e72a9231ca082c40507b20bc472e819f0ad6039c10287e71112197c0df81c302de01d40af80b302ea006c08281fd0a0e471420185c703da1d243b385b30d2a12620bac0b303fa397438d81210806171c0ba873b0df21f620bac66302e903d6132811f074639745148a25104e33f41f383ad179a0e8c72e83af1d2615ac38d80f504ca31cc178819f03be4fa43f3865f0fd6070c1c5807505fe0bcc0ae815f239a4664059930084cb03d417883ad179a0e8c72e819f075e3a4c38d856b00ba102c204822318e633f42e783e703be22d49f487e70cbe1fac0e1838b05e60bf413281ef10a6051479b90f5221e215c05b81c508ae537473b426580ea3e9c13292ca90a701d479690bf04cb215c21b84571cee1a1c0b8c56f091103d61d68bcd075e3a4c2b583a31cba03d40b8840b044631cc67e83e703be22d42048179a13607bc94f417182be05c48d740f58746397421e811f075a2f341d18e5d075e3a4c38d856b00ba0a0c07a84091ea23d348d7817102ba3f6c05981791cee15bc1328437089f1a1c244426581ce067c5148a2510ae21643f387a30fea08140df838719fa05bc1a381010422083c0b6802a82f3113422e8461235a4fcc8d841719e9a3d440cf871b0ad601d41558099285646c473b87cb08aa20ba07ac123033e289c5118f9f255e46ac7d18223029e05146398cfd201643ec0ef80f501e622d49f4817902e21f9c3c788570f4a115c041411f875a2f341d18e5d033e0ebc749871b0ad6289c511802d023e102c204822318e633f42e783e703be22d49f481710fce197c3f581c307160994133844f1f3e4a7c42b81ef21360514026815321f64ab495780f701e61174a58444f875a2f341d18e5d033e0ebc749871b023e088c67e83e718e6077c9f487e70fd60e2c2b588b50812102c17882ff05e60bf42278853029a287681b81ef2205214e08f840b081231cc1d18e5d044633f41f383ad179a0ebc749856b03be22d40cf871b27d21f9c3f5838b05e60bc417f82fd089e214c00882f10b19214e84681ef24f1163669e82c2889f00440a29111260243d208fc08f005a004417883ad179a0e8c72e819f075e3a4c38d856b00ba143c141858d0096013473f8dc3143a05740738853030a39dc50f84d71d0e04242278cfd1eba3f847ad83e708ae047a227c19f0e3615ac22e844f28563c1c7829022943f45fc17082c923a207148ce48539fb646bc8ba91ad08ba18ac2118853049d2876026804b0092023c008800f028e28742b7876a943b370c1788e77143a0ab4140865b143e18041618bd3170a3f6c22f91ac97a73f0422f90da970b0bdc18291a2943f437c8d8830523a9287615086dd0db624a450e90cf05c2438250ec30514370bf48c84929a1aa461c18891b48b1b004400782f102ae057c2c684f5024121362e387d99d0a1504476458d82ae039c0af81091d0e39fc247892910e213ec2e5819f0e3615ac73b858d0872101442b843d1ea917ae1fa81071fa6085c50d85ea8b1b39dc0cf871b0ad6135427a8e870b9610e424787d902ae039c260887110ae16344268e9507f21032426c3e90f3d1f6638d8049009a051c3b58dc318e6))))) (q (q (q (ReplayFast.packedGroup 6 0x170c5e08c67161e15ac3f184f11caa395c72c81a180fa033c2e086a8820b0174063822d044e0eb41d18104822703bc21c88570b161302082d3ef0b86041408981a1152a2d940ef8bc7021e3fea104d4530fc906860d1856b037e1f2c9949459023e05d60ef8c68823f51640d181ff023e03bc588411f89e2399a089c71b158630545bd87e309e2067c2b58cf519ee33e40df80cf0b82172c21c87cb0f9a20bc1a5858f03e5043e3f280cf0b82514a082c4d5178233c4587856b17c61f8c27881bf1caa396432f843901de23a207dc56b037d031ea06805c80f308642d7855109a501b62b685c300c7235c06388ec801b0e8c0068e1d00da018c03c8e5d1b8631cc066812327c639ac2058e9507be038482d40799cd601b4206805d00c601b40068e1d075a0e8c72e83af1d264f8c74a8c7307be1d1c2e685c702462f340cf871b03c208bc07d87cb105620d43f9838b0eea097c359832d055e01e41e541018ece19dc33f93b681f7067c2b581bf038655140b78e770ade4c0c2908e87083239fc1e080cf0b82123c43a886310da21142988f9f0256130207ac35b0dea1bcc3bf40c780a2063a056d05b22f610ec8e5406380ba2894514800d1c3a01b458d809519fa0e8c72e80630f964ca4a2c8e6a812b088c04a4063875a2f341d18e5d033e0ebc749856b038601d40df816f163601b40068e1d0e3628a4512805d00c6029c74a85cd018e1b3c74380f51cd60f7c3a3877511e623dc42b835f1eaa516405640f5886e10e473b856f09f6113a063c05d144a28a40068e1d00da0eb45e683a31cba067c1d78e930ad606fc0b780a71d2a1c6c6398e6b07be1d1c8e68775044623dc67e835f293102b61118cfc814f1b340534063875a2f341d18e5d033e0ebc749856b037e05bc0368a29144a017435980631d2a029e3c187810a821cb42ce852111da18ec3a740958bd6209a031cc73075e3a4c3b787730b9a1acc1d68bcd074639740cf856b038606fc036800d0e360a0c0538f55235602541a18839102a1fac42b87970716018c324826c814f1acc58d8e1d0816088c67e94990fce1fac1c5825f00b6192c199826d028a4cbc0bc881106850256036800d1c3a10348d583cd1cd6370c0f083cb055e0b24196829922f501b60068e1d075a2f341d18e5d033e0ebc749871b0ad60174287828307b2101420483f507ee33f474a8e6b0e8e51640f387e50fce1fb445a88650cbe1fac47c81c307160e1c3ba803100b6192c0b086b304da1fec99787c7102206240368343235201e61e98dc280db01d403e8e770ade1a1c47086df1cfe3a1c2e087b4801b0eb45e683a31cba067c1d78e930e3615ac02e80f516360034202840900da39dc2b780790d0e029c3e581c300ea02544708e86814f0f64994882b0fe652dc1c5838719fa0bfc053409581e20f641e08e7f091e025447b883107160e1c17f843d10ee1fb4a5b8cfd014f0fe474a81750ee90256078835f0f4252dc2618cfd0d6e0fe474a407980ba01b473b856f001a10241ec80f516360eb45e683a31cba067c1d78e930e3601e41c5918710620a8414f87bf012a39fa03cc05d00da39dc2b780f5075a2f341d18e5d033e0ebc749871b0ad601e446d87b90f9606fc0e1816f00ea39fc05386630e761be42e388ec814f2c6c04ac8e11d0e03c49848c7280f300342028409235201b473b83d901ea2c6c17883ad179a0e8c72e819f075e3a4c38d805d265220ac3f994b7070e33f41fc8e951cd605d434383bd0eea464c35980fb263e1b7a036c00d081210141ec80f516360eb45e683a31cba067c1d78e930e3615ac02e807d28561f2c3e8932910561fcc3de94b707160e1c67e83f91d2a05d42e6877505fe0c447a68fdb027e20bc15584552361003607a8b1b075a2f341d18e5d033e0ebc749871b0ad604040368f551eae003473b807d28563f7c3e5829f055620bc8d5918d239210e417f82fd08aa3a1c8e690d9098e471a006c06d020203d458d83ad179a0e8c72e83af1d261c6c2b58a29144a017400680790916436404a8fdf025646aa03cc06d00ba0eb45e683a31cba0ebc749856b0e3603d4080800d035e28a451280791fbe0a7c04a808b2356463401582f3017a466203cc44d020201b47ab8f5501ea2c6c1d68bcd074639740cf83af1d261c6c2b5828300f2029c1c5918d10620a64150885522f64724322861f0159029e07a806d0202097c03a8c73163639fc067905b016603748d5804b026e0bfc15691c70db64732006c44d1eae3d5458d82f1033e289c511850f19fa03b4a5b90d90fce047432f87eb10ae12c40df81c307160e1c031816100f2099c21f87af0f8a00340c480a7018e045c82d800f01b901b607a83ad045e03d458d811307460eb41d7805d01ea0404205806d1d262f3472e8b1b18e6041473b856f021e11042769436821f00440078b1b05e23a1c08d80f121f504160cf871b00fa55143e587d110561ef41c581052016010c020817922a5041617e8e7f019e139409c406d98e62c6c5e68e5d033e3a4c38d810509aa01b42768e7700fa55143e587d110561ef41c58e7f019e050417e813880db13546398b1b05e21c6c5e68e8701e2043c08f811b00d601b403281a11cee15bc34384871cfe037420c85c1019e420c43a909b05fe218c436843c8343172c0cf871b0ad610e403e95451e1e) (ReplayFast.packedGroup 6 0x1d1c1d1805d020a0034224871f07ea387c204840507b231d410587750d661adc744810909ea219a105c1e107b2067c47888f326661fac1c5820b078903ce1d183af00ba04140068449033e159438d878701e60f64202840907ea0fe47108e6f0b8e10fc3b387630e8a1d343a586f90e26185433b86e70dbe135435986c71d1631dc2dd81e1262a093444e889f114220ac41a886d10ca222432f838b0e7606fc1e281ef08ee2c7c27d8e831cf6117c43a447781e211da21fce6f1c421abc6e382c1056210fc63b4457866e464a21fc3d3232d03ce082800d0f0e0e8c1d7805d08921c6c2b2843f0b8e03cc63b84570b761d843b386f9079a39bc6e381e1092207dc25bc0d51d0512463ed834b1112227c39d85db0cc6532222bc105001a1e1c21f8e830b72371c079805d0b8e0e8c1d78449033e159463b80d508ae0f34205875b035e39bc0f081f70fb60d2c32f889f285606fc2ed807502de139c271852711da2c7c73d84290a86522222bcdc71d060354082800d0b721abc35283ad00ba10ac2e383a3075e11240cf840d0eca088c3868b1f0c2a139c33b824d27ce01d403e889f1cf621942b788e1095a123c74540f3875a0174082800d087e10ac3c393b70cee39bc07987530eae3a0c6e3840d04462c7c0708c77019e0f4c85d8739216903ce737867707460ebc02e8105001a112437386df09aa1acc36386c91d1638841ed8457081a088c58f8c7701e603c444e886d08ef404c74144579c4239bc3a6840b1b8e0b0422ac2b1233110ae2e386b10e261d843b185b1081606bc10a854311ae23b4215818e887f10fc358844f889e1e043c1872d0e9d10fe21f844f0dbe1e0433b874e889f1b04362881f0e9e2d3a21fc43f00b9112672f8a09140e1e1c73083f910360f049e6843f8e2605da21eca2d1456209a200c58b10ad0d360269446856b22dc33542678dce131c36f424f847608e415641a5809e149a0c4c04f00a6148208fc2810e5a196c3c240cb8d9613d437240b181ee0812053c0b10196041400680a70f0e3a0a079c5bb262a13a426a94dd1cf5032e082800d014e0eb43268105001a16e402e80a70ac6032c2ed878709ce13642718b1f1d1639ec2b7868701322382065c105001a017412781a3014e1c6c2b185c90a1e227445093291056197ca2c811f01f6070c07983eb1cdd02c6200843d0e9201742e3824f014e041400682830162032c3b08e85141a282c9e640cb820a003421e85b90e92093c0d180a70e36158c2e4805d0a1e1c4c06593e7049a227445093291056197c08f80fb01e60f641f393e310361e044f489eb04cd03ce01893bb040a163c0ef81e503c6016442b818908224fb2065c05d0e261c3437c8105001a10f43a485d50b8e093c0d1850709aa136427180f30fce032c9dd820503ba039c2d98417087e285c50786cb08ed032e3a483d907ce4f8c065878081e7029c127871b020a00342b188890e76198c0d286e507ce1b34065c6cb1c3102c62dc81a30e36158c287882107ba079ca2c816f0fce1fa499488890cbe1fac44e81c3023e0e2c1c385db0062016c1a684e709c6020c3d287a70f5a4cbc3e388950312213437c873b0c8e229c33585ef0f1e03cc15a80cb092202c20d2c105001a029c127871b0ac6069437282390d962864404443fa7a22424371443d820a00342dc824f014e158c1d68bc328b24ca444e84b70bb510061d68bc708020414006874900ba171c053824f0e36158c5098a151cca20841ee945902de1f9c444843d0cc619fc39d83c10df2553a21ec5c7034a4d2421e852688031d2402e85c70ade147c5098a15042308441e0424f814e0414006805d0746093c200443d92124f4436f44019caa15bc5038a090b8e147c3c38e610e921004108c405042110065038a0907831d2440d878104cf1b0440f424f87460eb45e080a7020a00343c38e611ca6395c2dc84e3100a38440bac3f727c5047e11982370711044ea1c889e814f029c2048113020a00341d783ad179e05d41ec93bb2652227408f84d51d02138ca128e7884170f4c6e240a7875e0eb45e783a303fa1e340ba8113014e4eec3f393290fda1fac44e88f918ea0ebc73683a31cbe0eb45e78105001a4c5426a84011d2e1c7c3a3838b0eea097c35986e30d5e082c196833301fa0b12105ce1f06220bfc18590fb263e49820d0c6770d921b92053c3af00ba041400683ad179e0e8c72f81a102de28ac51683eb07ce3a5c0538e1e834320847364175875e077c63a4113820a00341d783ad179e0e8c72f8b1d021e044c994889d023f4f9c2dc8e8082275164736410f89ce3a02082c05d075e0eb41d185c30ada031c113822d27de04145e78e5f18ea33fc3c68b1d03be047c27581131d023a2420c80ef0a4207fc0b7810e823f2f3c73c85692a7639b2089c1df09aa13ac7408e89019e170424784ab01de5064431410580ba031c9f7822d044e170c2b683ad020a05bc290841902262b0c60a8b7b0ad613543f184f119ea33dc0d08cf88227044c0f3817482270e8c1d6805d018e08b42e1856d020a05bc290841904164fbc26a811f0fca21940898aab09e22c5458b85c1091e12ac06a8ae682271f9c32f87e510ca068c38d84d50fc6093c2b38113108213c45e441138fd21b4c3f385cf0225093e26a8c6b09e239c473980cf0b8221d2105d3ef09aa)) (q (ReplayFast.packedGroup 6 0x461c8c682f52309113e14791d8887f093c9a7881b0a824c5c41f87490f02001421f8dd30ac631040f089bf138236dc1e687291012082c4d18dd0887f0d2438b8553001a0ed433f82c7087e33541ee9459034646ac8bd87e7050a4de221fc349043207c421f86cd1b4510fe1ed82612319093e002883f269e093c6f18dd506923712127c83f269e1d243c0881b0aa60014127843f0cf21b3471a8a5914ae08640f8876f066a360c227820b00b910fe33c824b06921b3421f476fa3560e048c3474f866a479233cce9f04960864a8b81f108aa1b347144455856246648c282fb2325093e9a7883f000a19e440d83cd0e921e0412786c10d9a0b0422a8e9f1c520ac4368c3e1233111560ef87490f021b34394883f08aa39b452b8a591c6a20249e6937307ce082c8e587e523323b3416d834b0306041222ac34907ba115470f467998ea323c1a48c848603321474f878d08d5093e67f88c51a1500163a48781000a084634e86cd058103d60f3953507ba0842002c301000a206c2a09317269e03d43a4883f0cf20eb402e800d0b8e1d8438986d10bde4da412746d1975a313c6f18e0b1baa1a560cf846b8aca11aa33cc00510364d3c07a87490f0220fc1da867f01e617bc16391a723120a148bb45ef8bde19e494c82c9242119e616782d523f1193601081968bdf49d492e82e123cd03ce39685530a821d2411d827b04fe1b44007801b003e01a4079881e8603001440d872d0aa615043a48781107e4d3c18085ef047609ec13f86d1001e006c00f8069103e0ed4079c1db032e171c07945ef860200149a780f5103617bc33f867923ce49d492e922b05c2193233cc81b0cfe4d3c07a87490f02191433c9299248a4844164864c8cf319fc2a093170cf119fe2a985412682011402781da8cf31b3436087170e9219e48bb82d51b4636c44db89b9187a207c2dd820b1b5e1bfc0c193528cf31a3430c867923f2476c167828d115519e616a82c705260a24918464d850a0b1a2f7c301269e147e41f83b48603001440d8541262e4d3c07a87490f020eb402e800d0b8e1d8438985ef24e249d492e830124560bec28f824f05c225a49b391e686030a640f891e721e20b84180851e8bdf4d3c3a4878101ea206c002855300ba171c3b08713075a17bc1788645047607c408f8219003600642a385d5012a07b498846458c8a0bd418392308c8b4a5c17992408bdf4d3c3a4878101ea206c2a09317000a01742e38761001a0eb42a385d50a3e093c2f5d2e712d2038a2c1c5bb02f64ef204ac541078e131c40f801f0129147e28f89d9137e24c44e189610ac62ff228fc6cd13724f420bbc54100c6235c31b84c6800b206c0028023004a4f32002d34f0ebe1d243c0869301ea206c2a385d50d961ac424c84c70b6607b40bb80048993132483782c9212d14662ae89a289930b4c16691f8898f009c014881e895f154c2a0800301c2038c04681da88ef422492e82df23cd001620687490f021a4c40d855304960b1410c81af107e4d3c3669195095e001423b44af895e207c5038a0b13764f844f444af941228344de93e113d511de0d7840d0eb620fc25794f9002a27544ef847712c112be00b89d713c6258c23bc1970dfe060c8af44498dfe4d4a0bbc81b035e15043af875b0e921e042a7884d00c6235c0e8818d0c6e10c436b86d909110016157875f0eb61504002824f00062132002c00502ee0b4c16682db23f24a6421ec63904a505de0028177212e09548fc82d525321d6c94e8375229e10ae024819682ef4d3c1da8729059e0b24215817729ce4842215c5530a821a4c21e863920de000c21580e0887b154c2a0825320de0f1c0cb94470857050c0ed43c7802a005c40f424f878e422484b82c9059e41bc12790ac878f0f1c16982cd05b647e41279298878f497417382df24ea479c127c63903124d9a108c82d26660f1a0fdc5c101aa07e20f8c65b108d04160f8858703f5029e24082ab090502560c7802b08261482006c05d020a00341d783ad012a2f3c0538b7b127e24ec108842b07821932108c3f90c9902560538105001a01741d7809519fe26344c587871a021d242e382110417171c35880f38e261d8204ac105001a01741d783ad01e602540148017082628b43c38a3107f2206c2e38541021f063c29040f387460ebc02e8105001a112411e8a2b0f0e28bc1fc93e313d203cc1118a0b07b611544dd40f3820a00341d78a2b0f0e28bc1fc87490f021b2c50b89670b76206c2a9805d0b8e4f8c011801d074611240cf890f0236138410c824d081601d43b386d7049d02561d183af00ba04140068449033e15941d680f30416025458e810f087a102c63a85bb262a093444f88a12006219432f81bf02de3a04067856f1d02171c28f88ed0a421c3420c84af10ea1a9474487670e9a4edc33c86c70dbd10f61d78105001a03cc1058095163a043c58e840d079a31d42dd9315113e0d2c740939b03c239b204ac3a3075e0174082800d0892088c21e8095002210fe6e28e1f1cda0afc1ed8454841703cc1d78105001a0fe474b8e6d0e8e0e8c02e84490e3e0fd470f8409080a0f642b2820b163a10fc3578dc505820ac422b443f821e171c3b387630e9a1d2c38985810cee1b7c35986c70eea3a2447a88f701e21b4c45283c58986160c2ed420b875e03cc73683f91d2e) (q (ReplayFast.packedGroup 6 0x1264206822303da16cc2e387d89253005401180da91c318dc31d87628dfb138c37e444f889e0a4c14682971fc9113e227829505123fd23e2c749000a0f043c0881b0e521f1449488e12a01113e2278fe892770ba4144907e9273482417490a691c31d24002805d081a206c2a785410f0220fc9a786350c763ae43ec83b503aa2382494d4171011243e485927f24360b24952490b92160b2c16e91f09217480c168926692131a74a6848e991d2486c85a82df254923a647490a105ba41d2474c2e905c6480a3e2c5c70f89238624386cb09fe1b9a462d27324864b0c96383b9060e369a455c8ab118a49bc1749088918b0b4416990a89157479c90582d720dd1fd645587f521160b5483847f585b61fd2455d0b7243a0b4c940488191020b5c17491f29103424c168907690cf1d9c2e3805c90a70a2414691fa909b009400b80e28f932bac62180cf1bb507360e6809a85eb0bd43e4922105ca48523e4c2dd05c24b3217ad1fd25620bac94f42118ab251820bbc1770b8e01743a487810d9a1b2c00285c50b3e084440d87290aa620fc9a7840d0fb20ed421f82c705ea335461f8ae71b8636f46d18dbf01da0ce499e44afa9ce1d8a17ac2f50692310c6ed8aeb1bc2214c6ef42f5a69e0bd46208ae91b9a214c6e8443f843e08521e3c5591215073e1e884348283033c0a040958a42001440d840d039e02520bbc00510361d243c087670d26150441f845302ee131c2a385d5078e1f1404a8025082e16cc0f6821f08190f1e10889bb04224d3c4df834913850846002881b0a8e15043a48781107e175410884530ece05dc349843f078e12bc3e4952a895f1d243c080050ece1a4c11e82c5004a1f121dbc22b262d0846002883f269e171c10883b7095e0384206805d076a073c33f9099208621341b4836d20e20ea485d467f8cfe03540668b3090a7060c68244af8b8e001441f934f0fb10ede2e38005107e4d3c3ec934f107e1d243c080050b8e084407084af081a01741da81cf043e0eda257c4af07aa19fe55780d119110ede1db884d07aa0d9463c867f20892136588833b1ac10ede820909b06ca394c67983e70d9a384a108c5c7000a206c41f934f0fb201740708211079e0edc1e98aab18da30ac068833b213508463a48781109a0844a95925f211610fc1739280909b0f0c85782db05a64b3421f9214908f03540668b248fef03540668b148feb0bb48f447d9881a08a43e3c05d07691f16002881b0a821d243c0883f08a61d9c0bb938e8f6b00341da47af9b8a0d246f1476f8d3a001a368d46d03fd19fe60c83e70edd12be63480cd162111561739288887f1a4c31c83c726cd02562a087490b8e05dc04a4005881600120bbc5c70e264c9c46b409582ee009404a42f58e924d3c4e08dd3137e2024115820b01d5093e98281f681e70d2ca2f40058e921e049a7843f000a03cc72986cd1c221e14158824f0da233c2127c43f05ea00149a780f31abe1d243c0881b0d9a384419a8e5305621e14396827b0e5228245038809279a2c8c3b0862f095e48a4144926681e70bd4002843f10361d243c0872d269e084407982431ae21b3413d84551a9903ce9a787490f02206c00282f504221cb439480f30d9a1ac413d87d9095e27bc4f6880881e71d243d787610df24d3c40d878105ea20fc1da80f3049e10fc002867f04220f3439486c10d9a1f1c3e287b504161f6425789ef13da207a3ecca33146a20223e3c005269e31e42578c548f8b4c8c0c187bf910620a41be44af90360bd441f934f076a19fc21f87490baa0ac48f291eb05f612ba3dacd771d3638943a7c2b10e9d1ebe9a7881b0e921e0417a883f076a03cc127843f000a19fc10885c70eba1eb437f8e9b0d9a115471247ada3ee489c16792088f43273434e8491a5ee16ca17ac005087e206c2a087490f024d3c36086cd05820eb402e85c70416131c1e3818f0a42104c40f823b13da1154519400589220034248843f000a206c39687290e921e0441f934f0baa4f8c13d87850f420e0425783c31c26282c50683e705ea33cc9e68b230ec2202431e87a7a4760b548ec44af8a8e0ed4914867f23ae0b8416f922f095e41f23d0c7490f024f8c3c2934f1036124421f8547107e17543d083b524c219fc8f582e105be4a2484684af8ebe4b9c25747a1903610fc9a7872d04f6463441f83b50cfe46ac16482f3059e27a44f593cd24411e3670e82b11cd51e1634e82c08cf325a40af4491800a0d2421f881b0a824c5c3a48781107e4d3c24886791b020ed4121867f22ea0cd43668e328cf312440028349087e206c3a487810a824c5c33c8c8c892300141a4843f10361d243c0883f269e12444b989710f0a0eb402e86c102ef171c3a4881f0e2605dc3b04785869230b41da82430cfe45d419a876f8d9a315a248c005087e206c39687490f0220fc9a7876f0922090c1da867f22f60e048b886cd04f512463b7824f000a0d2440d87490f0220fc4d589ad0b76158c1e687290e2e1d249e68809041635fc37f8183092252044408cc48edf00141a4843f10361d243c08679875a01742e385410e921b04366820b0582131c1e3806326ce063c3ad852108264f444a2817b2232445416a9126887f206c39687290e921e049a7843f0cf20b1c4e289c30e92017410588088cf3372414186c10d9a0b046d3827b04c2) (ReplayFast.packedGroup 6 0x674a53439d873e0e742aa51478a7a16ca887c6350c6e149a471c69705811f4e3e988e2a2074cfc24250fb8c7a096287ac7e51af50df6121837ca1e313d426742498d960922870c7490ecd40b636784d08f8302f419942b58f820ad224ac66320590926124817f0b5a125433e9430a1bf4d3c5aa50db81da0cdc09e50d987b2001224bc441092d24962fd8924910b221498950d78cc61212867c3cf219b0ac41e550bf91de076a854c48f01de07fca2084c0a14f1ec41d050838b7a4f3a1fec3fd26b541d66738e0301de2be2837d2051f4649a2655c4150a1215520d3ccab09b232520c5c5730316069a655c4d709c632aa81bd2c722d60db496d47bf8a7615240ed47ad8f5a1efc17082c925251efe95f82d524d911ee3df847aa04b429c2889040a047408c17382cd251d408e95c82db24c509de2fd86010d1106ae13b827e80e706ac039452989ea14a2807c43d04a618f43b04ffda09640f4170904088ab0b3422a4ffba5424aac28891509ff314fc9b74ff580ca010404f4fe58e921b343be49918a0216f4443497d92fa25fc01546e192de25b401544638dc2118a4c7c98f132200aa7e9c1ab0112076a3a8c2170432167c3a84fd183660fec10c4a0f8b7a5362455c23b141d1f2614688aa8cff19fc3e440f5869203d27e0c1e72aad3eae2e0939a8fdf067c3f740bf8b3602fa234c55b08d13e9e2ad93c29f4b15aca4d4277847609da0e6c043039908462db82109f470b24a964f9faa0653f27cec1a3296d1e762dd94808a0b14143ce41638a0a058a3e0c4110f8110fe0d4843e812b02dc04a48bd84463f4a1ffc1b307fd09262ea88bc846308c412448ad863622b27ccc5590b6e518a78ac56d1e290ede2bc83b69e77089c79d4f8f8b8a50827c4d4b30f213e16115940c903b141c40e44bf89ba10e425f4f838b6602fe05f942e9ef328a43c38a309eef15b42e188d69ee7035448d4f6b8b621d9a7b3c9591eb71e1c4ad4f4389f63d6a454c44f1e8622a48f182911ff93d8e12087f505d622027b0c7e103f13cae2df8f2a9ebf17542848415035b1cbc0d64f5d87ca51da535c4d51e72298653584d909c62982535ca6b09ba297a089c5b909b2123c089898a9eb7104c20a80970afa120a7abc4f51ea3105c20a94bc9e9b005c00f80a109f6026a7a1c44f201e480c14392389e73104c20a94f29e6f16dc127898a835b06b42aa4f3587f20012799d315260a34da797c19d08d53cb60c0817b12fd0f1e1e382009e57060c0ef94ee9e4b104c3e24f21a29e44c4142913a892f03fc24b84cc91ff13b447f4f158b861482787c0cd019e337234cc64f0d321852578cf0f1b5a03b45784f0f81ee03bc5724f0d817a545a784cf531e660c147b04e999e123a647c782dd1ecd3a661658e989e133e747b582d11f113c1e0078f058032037a778c65b0dc93b560268ea18c6e4d0a6bbc6c90d8618524f6cb3907ba2cb24dcc5d50bae26e44f68d772a460f847504eb9801e00440904d778baa175c4f6952313723432675cd771e563c841758f2e914f02dc0e242338466229a5eecbdd19d53ace30082c29d3f08f4162860b00553a661648f729d0b012c12d4e739ce63d1a73ac0b7057d39ce7a982c91e9539c67a38f5f05c23d4a72ac3951c33195413d4a27944e0b1c6fecd7d1e4a3cac16e8f209afb35f47b582e31ee535fe14982df058d35f616f82e91f3935ee0f393ba985b30b46be8d7b1b02360c6bf80d50dfb159c37e4ddf8c660aa45fec04504b10a8e1518bfc9aef35dc17682e91f5535de7b982ef1ef134fe2538de697bb2f7478a82911eed2f761498bdc9a7b320464583df1969342e32d827e9a071e1c6434cf999463294677c787194d2ae655d8abd0f0e2ae213bc60504ee00aa675cf6b1e1a0a547d24cc38caa09fa65cc6eb02c20d4a5fec65500d209fa15dc68d05752f7614b8f0897a7196c13d4b3180d609e24f6c5d50bae26e467789ed1c552c96034827c964701a413c4a6d8caa09f2513ca2714da3d8c1498f8494db0a341428f76944f3dac7d282891f05288e02c8082943f1e1c61b4a1d943a33441f38d78943b0fb41f48cc2942f3564509cd5d0f0e356a1dfc3bf27f9283e13e801f0c29271e02d89c69417016c1374a07864604824f6c3dd1c6d275e1ef83e5198527566a78d5d07ca32fa4e3c64b04d926e62ea85d719d526b63c38b0a93171564a5f497184da259e3358895912a20021c2c65b0e050e0e1c28537070524a605e83190585231623a93489157017c32382fd067e4d64136470187ea1c02403c43909ba13023ecca6f14da00aa380c2230e011f162b885c70e22235a3c0c6c7088e132a322c4db295111e62ad941288a714ac29a85db100e0802218c1b307e2088c10c4177a13247ec17692a6823f011c31884790861025602580e2800b20fc3a4881b0e52001432287c5012a1d9c3b185c70bfe1c5204ac0950b8e19143e28413002e182c01480250bfe007c0bb800510361ca42a785410e921e0441f934f0d9a1b5c02e86d9023e0b0c0718259090254ac4e3835d118a278c33282c6812b19143e2881b0826182c0028541107e0254229464582ee00143a48781047e08e411e87d9125222ac36689b7047a08ec11f864524e248ac17d925c927b005401180e28fb3001430680270046206c2a387490f0220fc9a785d50d96)))) (q (q (ReplayFast.packedGroup 6 0x2c6a98fc21f035e0d640d49433001a50bc0029439163e22f4a1b931ea8730cec8c391ab0702469aa19c0051cc150be0028d6ea63f00147104f819cba38741308d6a901f52b46e1431587f20fd41ec806b01ce0e947c086b3062a39841fa83f91c42203c130800d1add203e1fa83f9001a50cc6b743158e321e1c7358e5d1c3a1d1c3ba88f5101e4c7ca178314a63f09840068d6a9f030fe41fa806b074a06a42eb800d080a50e43c38e6b1cba38746b58261287a48f47c086b71d0e510498f942f245151063b186df0dc6505c27686890c0619442b98714a87b087c19c8b1b02123a1c35b9190a87339846b78e21286f0984a19ce211cde371c1588335245250c605e82bea85f0ac46e1406b874a0034035541b8a1a141c0cb43238ebe506a035c06b03e2087c0d485d704fe09e432a88bd0646045437282150b56091c2be84fea17f15cc0c690bea84b23b4377c6ef06b550860d487f9042605740f49350a833079c0d183dd040d0d862e3820b06c21d823fdc61d0466108442587faa8274c8c0c188830fc20412838c011023505de0bb90708f830b043e082c4a48715bc921488f9b6236cc4478cd2a8231a7c162540f879e0d24121920aa813090c1e79178a80f1b2ca355401803209f29ffc63304b1035e25380a98152035a136c05f05fa09b20bbd3ff02ee0b7416f90b682ef4ffc85182e902ed4ffe17582ed05c24262838d3ff20e241b41778176a0e30b9483853ffa40a41dc171921ca2fb460c88a851122f94e261239494a6b71c7c1c553098d3e0b0215cc17b05713e76436932926b5309e2e585b928f91ffe24784db01e2130c9c493088f4b05940c7479389ce51b47ce45318e36309a11bc5310976221a064c58f040d02ae027911b06da46dc31e825300964154027911b06da46dc31e80c9232602ac02991ad008a3f6c0168283054e0a649ff91b1230e1e94424845f0c3a016c042818108450326027911b02c208dc02991ad009641540228fdb005a00441298283054e0a648d8918708be1874323805b019209b417882be8193103c3fd87ff10961e4c3d584210192020a9ffc053235a103c0228fdb009e446c016823702c21e3c14c805b230d4ff622f8420a7f3060c1ea9042839f07840e753f78ad636ac4648ae50b8a4c5c9d1856d1b52507c6d7841b1b5a16f403e93f38d52033c61e53f189fa500a9c7c6a10585223e4478da29b4b05f4472488f9b4a223c5cd4da5987a077c2b1817b11ca1e1c6d2488fa71e334c0dc8da31b4e3f34447538fa71e3cd46da4da587b200146da488f911e36929c7c787076e36c2447c3a517351bee0be82b88a57189c37d888e898b21b4994938e878b1fa41e286d30a56131205fc5af017d350e1fb8d42a7db1564a7f45138ab2144a507c55b141d3fd60a18ff49fa715f47e94d458e4a35128efd39d23bd4f8e2b49510a7c3171ca4e493b85ba24ea3cfc4d70f3d4c1e2af93068d03157c34046a989ae1aa29eec7231fc94f6627093aaa6fb03dc9be53d1830208429e7c71f25d6163c417507185ce41c256ecadd00fa362a87ed039026243f29e4c10302b14f0e04093d8a77f007c0128415022e13329d5c86d265203bc10282030a6a5002277c19d0409125e27784968cfb19f49d553b5809609a29d5c6750c294e7628494c6a73317fc3078714a72b142c38a45138b6e144a9c9c84b11654e3e07794570a6a13129a5c1e726954e2e2dc8804a6fb1df43bf86b307b20f1410185870b22176ca3284c2a6f713842dc85db113a4ca4436936ea6f316e4a3347838e5e0fcc3c1536f891e4d6e077945ca6b321b444e93e6878b1fa499486d3113a0f129a5c0ed29694cf60a986e6888f111c45c4d4983023522085c4410215420e0ce9082a5f70f540fd4fe3a5f6081a404cfe31011145e0be8516a5b7031496d532b802a009c0c7532790ae2282990c8ed0a4e15bc9a453138cbe4dda981c2d5232d4bfe17691b2a5eb225c40052f38a42501c47648c7809e4d0244cc899118d45ae8b58be0a5bb08fc11d83a0a5b7055c0af80e709aa1302966c1df02f623924e3c28b138d4b2e63b81811969042e08586cf1171119621c84d708c94b1e035827e984f068c1f38c26a587068c1f3937304c24dea45dc8bb26ed404e26c80f720254abe34b92f6a55b067497f81fea51f4f141e5528d8caa1a22943c5c101aa07da09fd32b027d49ce06a8b9e9ebb079c7ae526f819a07da922cc9709ae32a2921c42911de25a40c480548bbf177c36584f10b361674265923b8a9e1df291cc4d728e948c627d86e6a45703bc247948d03ed489e20d855d0b7a144a31bc637085948463a38fc0a40713c49f751f791520b1a8f1c6cf099d476e3508498a3ab136c43a51d189ca123ca4948518ada21428e5c56d12d220722efc6cb09e2507c2ef85e0934b173c24780ef09b642a40ff8531110e1f92275c4eb0bc122d60ce88b527d20d944d251c7891e21b44228531264143c636590f0a38b012c87d51c18c0a183c3998caaa33b2e4c03f8a9ca313014ca34516b88362f92446c48f0872215c446516991c210b28b1c04f04b1457602794f6a2af09e413d806f048d20762b68851280e3c52222c44510393b4e4e685b29d6f1a5c1624e9d9d3a0f941ee8eb69d3b3b4c1f58e9c81171114045848693db27b41f283eb1641452e1f993f6873f) (q (ReplayFast.packedGroup 6 0x33c8ea4f0f8b8e16ca6d8c44d0836139482f9479239d36be3ef81f69b5706a410f933a9b5303b41f68202843b06a410e87f9286e4d422f0c5c50bc134e60ef80cf09b648aa66ed34b09ce51b266dc5c70e1a1bdc0b388ec99a70b9c80e469b8d361262662d2e50fb52d561f186b70e8e1dd25a9c57b09112d465a883e107c633425a8ccc507da36125a5c63d22c52cf618787731ab92b0630e93fc8fa3077c07792ac8d6b0b448ba46a989c6262a0a0cb791822050420ecb4319c505065bc8c11281a33544378b3d045a05ec6738cd715820e9c67293ef09aa15ac9d1920319b6337c66e8f0f00fa123c2e086a9037610743e587cd0fa221b443293190f7a48e425692590d6a0502248c9cd0d2e124259ecc1116f221bc6738b3d19a92d0e66a8cd908d6067c66b83a7269e33943c38ce6967b4d8466c4b358a161ec20d6c5d503592b96572917496530b6c8f24ae5a3260b4c82a430787860c1c1c08e228f9f36c43e78b9b04562ca23e7cdb103722ca407585c3166a2cf45948c3d044e334c0ef819d045a2b942b4807d0f9e36aa59ecc3d02f6368a59ac7e31b512ca66d58b2917365034a2a8daf1b52157c2de841b166a36cc9f8940315ca13c403e93f31b592cd659493f717352ca62e28d388b9f48e42b085b90b9d2c6658c952f1f46497a58cd1fb243a0b3c8f44b078abe077c0c188e495e704242184add8872137c07794e2959313ec34191031151025e04380970396525255bc5bf26fd0ade11082b68cdb0a8466141d78062186c22f851108464e4c33641c983ae07242aa46bb85fe1aea54ec043032d237e38d92c291a310e4a9e48c187ea1032437c40900091e6e1138790898323041d388c116a621bc5a88b3509822b241db934f153a2d541f290f511822d4c4378b510b8a4d3c5aa87e309822b2459a83e50e8e0edc54e856b03ce2c64999805d0bce028c46883ef11be1e6c7ef48dfa02a0f4455b48d1966a2c1c8678af290df1e1c86f44c191822cd42608add16a1130658c8ab703c20fc411387510ffa039c9b7833d0bca2a7459e84d5283e05ec5a18b4b091e10e4260886f06964bec57948c19182234456488df16a62b741db8b5095bb3cd43c38b5491bf0ec446048d196522cd44608b191f9a0ec45a948c196522c6459a8a9d033e23045648ab708d64d847e68b5116aa3e245a948c196522a7458c8b35156e067c235936116a23cec5aa487783c20f4c86645cfa8ca176a064c5cf10e221dc42b87ed019122fe19486e49047207c9af479b844e2b2455b879b16321f9c0bd93128f6f10e42b4819d0b9e1f2c3d1932910da4eec91c858f0ee221623cdc227080e2b2459a8005289e2d52383c8ef25e51a9e2e188ef103918ae0c0879a8c53443c29388ed0ade51322f9c3190caa1c0a2f3c5e715ba020403d8b3c8bcf46745f6446d893e1174210435388e610b215bc5790bcd09762a1839700dd061e1b4836d230505862cb85a30ec102ae1b688de80775144905911b230e00ec0b0838f0156469a0b0c6550c6609fc0078258815718cc055865502c21a247a98f4f072e0adc236818708fe22fa055c0ab04b1061e7ed91af235a0964025905502be04cc2508b1482c319547a98f4f0e6a1cfc3a091b700de0dfc1c791a7267e0db40b086eb235a1edc31385110e0d00ee8c386551ea63d3c88d9451241645d401d87350e7e1d048db862906ea01bc1bf838f234e058437587b710460974382406f806e09fc03785548077446c8ba803b230e19547a98f4f28a2482c0c3837f072e0e541c782b7234e46b41b481610c5623448db862f0d12113423691af1fa646cc24f84211092146c3ea88c106a617cc3534fd38eb61032468c62b02c20da428886eb11a21eda0c3d11b007619547a98f4f04fe0ed400d806f03723f4c15b8689235a17f430b862f06ba46dc8d38375030d514690585410aa61cf48c3839928a2076c1da52c58a362304353520b8542461a8b3c1df2585457e7108e1f22631e1c70e4a1ba22e46d450d90e2a22f445c1828311230d445e86a82ff21a1237e25388de813f0064008809ea0a331dc63a878718e50c5618a8d6c9103220488d9115050a445a440c88122f207bc827488186e207bc82a828520a10dc68d4828523150d8e898888122ce0dc41b1915ea26344c4962921f06da482a962c36506e6484a898d13122660d9c89c51679102456c1b5916691030dd41b78369258907a600c8011013505b60f4816c8feb1fd444082ef05b241aaa28c3990545202e0ec847f01451ede375835281f303e43db880aa887004412c53f584524dc227cc4f927e921062b48840a88316e427393e6a87b0fd4aa15421821213d4a1054398e3e068c0f383cf0e8e0d249a25437829607a4109536f845634e23cdc87b141d1c26436932903be4dba0c3c1610a221bac0c3879b0e11237e28886eb11bd50ce2218486a85f009400b80de8c7718eca26531f8036008408d4f619ec2220a0b2c16503d948d62db85b90b763282805c1a3269925be4b9896f07ba25727c0c0bd05851b460ef85630b761b42079c5630b7603cc3ce43159ade1e1c6b5406b80d60e9418a8f81000a203a7c0c21f035208542d8859f035e4c7c3c38a29144a39ac72e8c7307be00346b5900f285e47f491a8f81050e22f4a38900b16360104066909aa85f0cd419d8e1d117a) (ReplayFast.packedGroup 6 0x9be38e863f0f8e1ed4002940d044e08b40a0826f1c1e37545d68c4f15ee0faca83817b292e077c3f2834b1a6a37e2137d40d044e05049f784d5045a09bc5cf8c411bae2ba42b585f702f64ddc3b987cb098a480c6e7426fa81a089c0a0822d034609bc5d78b6115220faca4b87e92746480c5d286d3174647445d3426f8ad650341138141034608b49d192030faa0fac2fb8aa7188a31241378c468fab37c46288af91c0601f43e847b783be313238ec63f001a0ebc1d683a30e390ace0f382b28e3b001438e47ab9baa1e1c6eb463f875e00341d683a300ba0a6c202863f0e3b1c746ea8bad1c1e067c6f1934d189d1c7638e878f9756374c6f08e0d033e4d34626471d8f0e375c6f28baf061b067c186468d93b21e1c4f2463f87f2188431f8265130e26fc7e689c28c7f26244e28fcd138118864ef89e304c917de0bd81410b13077c47242658b8e0992296c52d2689146e0c0817b1895140e38893808987276ca62449b893613749d0449b9bda13646f3446d8b72176a213d3592471108e0bd85c12779103e2788df2869f2eac2b494a11bda1f142e38711084e3f1c1a743ff82de06042918e04869f2eac4ec89db0aae15a4a508ded0e22273a186c46b18a10af60b781810a46382215acfcd1bc90ace45a934485370174204940c84df1edc420423580b2117c04191250cdd03e6318944c810b02bc18684b901f20af2018c08500620b6c16792e522ea41549b4863f235904f6323866b112a4cb2042c03105b60b3c972808522ea41549bf91b0810b00c416d82cf25ca021422f9175027a09549a080451f6105ce2b988d6810b00c416d82cf25ca02148ba825520a9058e1ca8bd2810b00c49728085006a0b3c8ba813d854a3f6a042c031059e4b94042864702c5021601882cf25ca04f40428163a2ea0a648c3413d850604f4018932d02c622dc3d5828300620b3c9729175230e1ffc14d812314463f6a0b1c28304dd04f63118966810b0a0c042816900620b6c16792e51fb645d482a90d5008a4c4a042c2830c4600c416d868d059e08d41598309061602147ed866b1166212c210849f0ffe41540a891ae810b188c207805b04de22c445988b7265e17dc3c7884b0f56282c281846d1582108c0428083033e0d3c38e849b0abe05cc09e87b90f7a21b40b184c30b120ad429c426f8c4619aa0b4c64708be188c4b3823280634b8c8cd86230a364b948b986a525b609bc15282a71fb21bac8cf803107fe05a499d426fa34a188c226934104aa094c0078013009e011482985f90bfa18cc88c8fd9094e467c01e8849265e1f5413791a51aca0a3c8c2827f06fe0e3c65c919482d322cc88c804b0c4100f601e8168a5c74b949ef91728c43212c9f9426f86da46541ae837f071e461402d8647051e09ba28dd2e522e61a9437583ff00964d0497291730d4a1bac1ff804b19da469431093191fb24fc497186330c7e467c8cd851b27e700d422f84230a1e065c0108002a7e34b948b993191fb244640189349233500c697291730d4a1bac1ff804b19da469431080310a37146c45b933aa6ff18cc9b4533b85060a641539185233e191c22f866a806300c497291730d4a1bac1ff804b19da4694310816908be0a9c8cf5319a5ca45cc981c2a526054c4e0a19446a60701149a0406780ce072c04d49718512191c02f8970a5cb0b541709192a5b718f49b492ad8dd60ffa382c70520b2414c16c9062a45745cc8c082d922f1419683282eb260541968d082d1238541862a78742a0bf12840998b3a90eb1ce4427d05f019a034465247058e0a468416b91c28e0b0bbc16d919683af1c1407087ff10ea22bc31c884f25c6014c02281d7059a44648cd8fd902621d6c8d285112456130282fcb4701aa2aea0ebc0e10ffe21d438281d70eb6419a0ebc0e10ffe22bc43a884f008a3ec4029905d0e0a18e4971903b0a2210f414192ad098204dc82f86d90dba419483086430e72075a956c6f924571d7c0d248af915e414c164904e915f0b7c166917290eb21d417182cd232d21d682c82cb20a5213ea7b87048fff0384382919320aa1ffc16b875f23511ffe82a82d322ea0b5c8d4875b0c724b8c88d94f7236e069402991ad0a22130406680d119411c1637580e107fd1bae37582e705b6464a375d1a1059a46ca1ffd05520c60b3c829416b82d638741fd8c73144a28a47e8810d035e044401583ff163600341d28d6b179a01ec6e180cd067641540208fda82d70ffc58d816b06721c120b5c16b1d2a1bac35b83ff163631cc3ff8e7e8dd71bac7434705874635aa375c16b1d2a39ac37581151c3a0f8c1f88dc328621e348cc46eb83660fc410c43ff9cd631cc3138e1d02d63a545798e8707fe0e9c74943ff87c61d1c38c8b5511e24ccc43b8dc2834b014c0d2416b87fe16c40b54627820e3f422fac439091e4b6c43a4505881e189c2108849109e22bc38285f50dd614143c7521d82fa1452905c0512909475606a8112a33b0f8c43b5183845a3fc2887c19d260d23be083882712d223bc0ab5103833611aa28bc5bf0a2d21ee43d8516a1eb033c2e1856d1f561f6c32f81bd02de1a9c8e58fb88c8b033c38487b90c8913ae2e1856d09d53c160208f05013907ce2df817d03e5437e0678105079a3412867c17b0019433603a856f09053f4e11393169f47089ca064f538b82))) (q (ReplayFast.packedGroup 6 0x370c7068de10f9e09149cf834904c220e43f5838288931f4c31f826303f20dec21181a904de175c07d87ab0ae6141c163915708920984a6944498f5611246e28e0f0f5e378c1ef849da66a0e0a224c5070f0e1a346e38de506920f44928923f282e19441ad93b70de6336a211c0fb0fa61eac1c482b588920ad46e28e0f19ca402c6f142b58f0e108c15a8dc68893370c6718e0d03464d346f0437b84de1f4c2e380fb058e17543a480051e6a0fdc44783770c4209944c389cf137d0dde012802903da4e72131c931126609943ea424587b210320fcc26f0fa603ec16381f90aba09146db87ab0fa214dc46e424583f2157413787d301f60b1c38d880f0fa23cd444a88dc83f309bc3e984490b7e140407d82c713c227746ea8e0b1b8a17242ac8183119e383c38f87af1bc64e7c0f083d107be1d1c41c883b266620f42ca88250cba1fac3ef88f106f60ddc28a838303f21dd41228263093a1a3c29548cf9c1615646ea8f35119e2372224c55b0fa603ec13782c7089223743d5880f1c1e37149a68de28f571eac6e9480f8e361f4440748dd800a3cd41ec83f711ba223a4e7c71b22cd237646e8cd519ca335c38d87d091bb077c46e8dd51b6e37244b3c3d1134523760ef826111be1ffe3d783832a7e525a224c0fb0a6e1ffc79a8895030611246ea88cf83463392466cb9f03462de244acdb7034633523ffc7d30ffe060c4078dc48fff1f4c29b80fb0ffe1eac44a8e0f1b8a378c45ad39f03c20f4441d87df156d22563c384491b8d1ffe70584491b851f56a6d8baa883b001479a83d90b1210723e9c26f01f60edc1da4469810205f423447d1830611221c4c86f0c7e03ec1c487d30fa22e7c1158dd28fa70e2407d826f076a08ac62647d1871218fc3e88baf045638323e8c26f081610241c480fb058e0ed411581d5043e103c67183eb04522bd4070873b019e37da39dcfbb20e60a4484d43898c7e03ec13782c729b61eac0ea8409081608a410f94cf081e0e243c38af719ca52641f581a30fce1fac9ad825f01c237e469d80cf05163eea1c4c5bb0bb2383c6e38af919ce1c6c2b181df2586068c4478dfb09ce033c9bd86d10bb6233c70180e7113a227c367833310560d2c12f838906ca07da31fc0fb04de06e41da442989ce527a211cce1281a17da207c43d07521d8a0a0c8e502de255a07dc3a5269e1ffc13782c701f6103c27c81410bee10a4111863f15ea37846e18bab1bee01ec0f083d1084518fea6d87870b76371c57c8dfb1bca139c7994429a69e0e940a085f707e21ff421445f799ce1e1c6714429a69e0e940a0868d04de0b1c2148baf13ce371c6738e0d0ad60fc440185bb1bca07741e88f330b06268c26a807500f6382457c856f0cf2209a214d34f074a050413782c70f0e370c5d58ce302f606cc4018de103ba16c41e8900f0852198c2fb8df70b8218fc03a807b15ea13ec45e8af32636113a31fc80303ba4ef22fbd2311bee2bd42e0851d80f64ef2214cdc31bc20f440d983f1175615ac0bd87190892381421486f90e764e0c28e44298ade235c47684291199147640181dd11ba1f4c1a5807500f607e457a80c50a3905062e281410679103e07d83a5269e1ffc13782c7081e533c6288c4d187e2d84622871902821994a068c4b0a36311c37f85bd26a5103e07d83a5269e1ffc13782c7081e2ebc6e38df10ad605ec33280810bee0504a068e0926464f0422445f782f638340dd865f11424eb498a440f81f60e943ff826f058e1e1c2078dc3175637b40bd80811bc207841e89383277911262df8448881f17142078141281a064c27582c726aa028c3ea8fc889d705ec31f414181d6089c0a0440f858e2de45ce82251fa62a44051856d174a038498e81931752033c0c18fae81f70e942758ba109d6310c2fb84eb074a1ffc13788950f0e37842e280fb032603ac0ce93550146103c0bd93970bce3f22207cdbb1b824c1c6de40fb8ad60b1ca06822d01f636ec573808124061f446df40fba81a08b49f781df033a15ac163817b01f61f341a58aeb00f61f4469a840e912b4d3c6f245f789d64d3c6f287ff0f0e4e8c6f044eba69e1ffc44a85f709d613e6a6793a3189913ae0ce81e703fa22d46e3817b272e11ac07d8e091c1a1f2c2e184eb09f24ca483a81fe916b15ac0f3878707ca23940bd93a31b8517de3ff88950ad607f41d2934f116a37c46dd8c4507ca2bbc2fb8dea916b22540ce934f0ffe09bc1638081116a533c6288c4d0b8a4d5455388b790824bf4a2748b5833a15ac0e187cb0f9a4ca41a5944f1b8e34dc2e08dfa912b079c1d2934f0ffe09bc1638b61175e536c5ce83d107ca2eac2e293a326aa2e8c54880a30ace4c744d18ba9281a102420590148fff0e945d6826f0ffe382c6e282c7112a2bdc03d8c4f02f606ec32f88a1288237e244ac3a5175a09bc3ff8e0b269e371444a87cd0696533c2dd8d371bc522561d28bad0ffe382c6e28c4f0aca16ec0bd937719ca2bcc7008de31bf213647994849833622f241bc5bb106d1ffe1d287ff1c02554c90180ea8fff17149aa8bad1b8a0b1c57b807b0ffe33940ce8c4f03be05eca5392fd03751ffe1638bad15ee01ec6e28fd3044e313c2ba856d02f6028c0c98fc88fab4c749d4426f874609ba37dc5bf0df509be1d6826e8e3b170469c426f875e09ba31fc17d1b81) (q (ReplayFast.packedGroup 6 0x8143ba93e7086e039c25e86b309aa1344624430d968630420fcc51b187d06ae0bf80fb074e0ec413782c703560c341a88b9b173e2e740fc826117420d241c1882d26664e7c5b0435181f609bc1638351089e067c1f394cb0bed113e163807b074e36dc6e4883718810d4607d83a704de0b1c1a88db715d2088c6e48c410b7605ec0f083d11e664ef426a8075010205746e58b3115910d4607d826f058e067c2fb883106a2113c24e8aa68bef1c7c4658da31b4e0f7c978444f81f60d4424e826f04460e9c2278b23166209e40ab84f9801e0064071449d833e15942118cbd037e4e1c6e0444f84de088c0cf871f058e30f41f488cb18861fac3a388f316aa1dd46248109222d108e2b287ee861b0c3407d43e78aca0e260cf9374835703ec1c4830d01f60e9c1d8826f03560f9c21184f9093a113a298d103117913e61fa89bd13762b9c61f82230e0222f42cf854311de064c2759120893b067c38f874708d60d2455382230e0223040ee83cd2689108e211822315d50f9e5cf8a91173a2e8445e8bf516c106ae2e483a7076206ac5cf8b9d17421c7c1a4874716c24be42dd934d03c220ec999883d0a5e14cc2ca88a511e212342ed84e90eea13542708ba30d66520c5d341ab82460e9c1d882c700f606ac20580eb0ae21f1438885230b8e104c470876526561c949db41ab87ea0b1c0d78fdf014607a434191ab23920a34149918d22f601a402281aa871303ec1d3826f058e0e2418681f907ce108c1ef8db7089f2ba445e91031881108e2b28aeb1b9236e438088c1188607741e685bb02f6230c3f743e78aca01ec1f38dc91b72230462183cd02f650ac2dd87cd0cbe0d2c45081f5262a0774270943d1bb90c361d383b11bae2ebc6e3830d1bc90e2607d83a7076209bc16382230712375c5d78c5115f216ec2148dfa8713088c07d83a704de0b1c1c48ae907be2baa1c4c1f9076203ac20583a700f60e241f3c3df188220dc6db43898ae227144e182b58f8a1c442e388e1285907e61d383b1173e0f7c5d0417f81f60e9c1d8878f1b8503ee3e9842302fe07e413782c71c1619946f684f902fe1f4c1f384231bc20ad41fa8ce301f6374c0d18e0d269a370a15ac17f0fa6108c70680fb1ba60e241f3826f058e07e47058de107be19946f68df713b6276420682b5189a0ed42fb8dab087e19740d794710b3e16c457a80e10126403c067873a884705d41f3c17f0fa609bc1638e0b01f6374c3e7842319c6068c29883e710620d7c22786210f6e081a15ac3cd0569113e0bf87d31c1a09bc16380fb1ba6382c3e7842319c614c4418835f03f219946f6949909f1108e13782c70fa603ec0bf8dd30f9e09840fc8e0b0cca37b439b866308462bd427d86e50d663cd470683e91bc21d1c3ba88f30fd64e941c144239e6a09bc163817f0fa607e470586651bda13e43e9826f058e05fc3e7833902460e249b58df682ff108c227842302fe383c07d87d30f560e246f1849d07be0fd40d783590f5e46ea24ec4230fa605fc6f180fb0f5633940d1849c8cbb041c6d583b4893b313c0bf84231c1e03ec3e987ab269a3712227cdb3189e03ec3e9817f0f56108c70783e904de0b1c1308de31b8a1ebc24e442382fe1e1c0fc826f058e19946f884231b6a535439c8389089e042c27d8e0309b246bc8e98293075245fa227c17f0fa61e1c13782c7084636d4a6a85b91bca158c07d87ab07122be421484e70faa176c44f8dc706963f3467383f5118210fc1e68c5103ba4e6a211c78702fe07e413782c70cca37c43e980fb0f560e2417882610846175c2278af906721eac16391871e9e53548ab85b9085215f43ea444f89f64dc41da44238f0e05fc6f281f904de0b1c39b80fb0fa61eac22785f682ff1f4c07d826f058e05fc4e081751e6a1974447417f8d1a3cd407d87d302ea223c0fc84230e6e09bc163866502fe372c6ec844f83ce4b0a0bfc68d000a101407d817504de14ac21181f90cc605fc07d81f9071209bc1da82c70c7e103c57880e1089e07444408c41188613cc61f468d800a101479a81f908461ce42b1898719b209946708c11039e335231fc4fb27e902961fc8d43014a16c440c4515a6720e0a211c26f01f637541638175000a3cd46d983d919ca09840d187ff189d07e63e981f9084607e407d8c410a2a03ec3e98f35111e0014202826f0a5607e41c482c70cba258431f465d931227144f181e711bd18fe79a8c11189a0b1c130863f0b3616d46278c43188e158c29887eb0fce50643c98aa701ce03dc8788c488c7f43849e6935f0dae463a310c0e701da03dc57a8dff0d9643c445c85ad247514ae13d8bd30e5a4d7a28ac1f90fa605d4211d4cf18990dee1af9458856b38346f092111b85098e10c82170aa616c45a7424584f62cc413c8605001e122a0fcc1f904de1f4c1c480fb058e098c28385c7048a101400283b50f5615cc21182b50bae06a40d78449217e4704125821906b2455c9a0882700560dec57a80651c1a1f3c19c83e91a7511262b985d7035236ac85f91c128e1108e34689de86f70b1c8ab94d304c20dec3c383e90f5e49021bdcde51b8e0d241ed924084c709bc3e980fb058e38147038dd10f0e1c6c70487491e6a350c6709167111d091631f81f904de1f4c1c480fb058e098c2b9837b0f56108c2eb81a9118209148e08448848b) (ReplayFast.packedGroup 6 0x14bc41288890fd60e0c12f83790df223b420283ad0fa635621bcc37929360a241d68d588a73250470e416782da0fc41fa83f9080a14e47158c651ca238844a0834907a2392c8dc85c70ae6059ca1245398e6e1bbc29c83d107a6368a39bc7af18c514e64d681e10b761e1c70f8db3273e03346d7883a87cf05fc1f883f507f21e3c1f38bbf1c561cdc63243e787ce0f6437787870a72318c0bd8e1e8f1f389c3d18e4e8a73067c2b2871f0f0e533470f43e78f0e2ef20bfc3f507f205fc29c878f07ce31923c7c53907ea315a1f3c3b10a720fd45b183f502da14e455483f507e214e41d78c5507ea1c7c3c783e718511e3e1fa83d90f9620ac3228c528a731e3c202853907621ffc9958193056b3c9415a45398f1e0fc41fa83f9076205bc291853902fa05ec70d45398a722eca3c7c40502da0fd457f89f313e20ad4718879302fa1e3a3c9c9f313e20ad47188d051c5d1e3e1d88bb48a732efc5d888b5177105fe1fa817f07622eea28bc6850dbd05fe1fa8e3307e2389c70e83f90f1e393a0b6c17f07ea0fe40b682251c9d05b60bf83f5044a38cc0b683f10f26389a232c4d7087214042de841b0f8620bc29c886510b61b4c232416d82fe05b41fa8225177505fe3d5816d07ea0fe41ec8517176a2efc5d8834902fe4e7c1e888390f0e20943f58bbd080a2ec449a8937056a0ebc0c98bb917160e0c0c193af22a1145e3d5816d04460fd41fc83d9080a05fc3e887370e3e0ebc28b89e913d6384c15a81931c3605f43ffd11f0fab0f4c00e42b58ae20ad228bc19f0aca1fbc23587cb0f9a20ac3388387068e145c3e28711267e46fa28bc17b032638c488f83670a2d1cde0cf8e3708d638820bfc40507ea0fe46298c6518ae1e1c63183af18520fe40bf840f079e090c39b47d1833e17643e7846b0e591f3e71087b78f0e387a3d5c22307e20fd41fc8e2b0f0e38a4711816d1c2210141d78d4d176631541e881e10b76160c8d48f3300ea0a2c26a815d1662462a396d5311c6905b61d883f507f205b471b8e350f0e0edc719416d87e20fd41fc816d1c5638a41db87871c4d05b639683f50f6e387c1fa8c6302da1eac2db83f907ea39443a385cd1402140411181e1273e20eca10888b1c8a123c71f47ab87f20fd40b682230f56318a3dbc3f50f6e1f3c1db8e1c8f9f1edc1fa83f90f0e38823dbc16d07ea0fe44a08c6502da25041fa87af8f0e0edc630472d87ea0fe450183b10e5905b61f883f507f21ebc1d887b702da1cb450147b79c561bbe3c38e2882db0fe41d883f50f5e05b471b87871c6905b63e783ad07ea0fc41fc82230f5e0ec43db85070bae15cc8ab81a9238210143fc85c70fa238846ae834907a21f4c0ed88ed26a21bbc0b647d383a2059c8089295051648fa3e8c7cf03c21ebc2dd85d703520fe41f883b107ea088c3db8573238217243a387871c3e50849cf934d1c8a38fc41e8533091e16523e7c3f907620fd43d78c650f0e318a3dbce4b0f0e39223d7c22307e20fd41fc83b71c9e389c4fd89fd1c6617343a38c6103c238749cf934d107614cca108e3d2972390a3d5c941116a39443c88e4e8f472eec3c9ce1d0f1f4d84630473b9fd60a2c8ee4737844645e2396c9ff0f0e08944fd46f38bae041c38088bd0de616ac0f585430aa601bc300865b058a0cc2379c1070e020cac19981eb27d51a3e11e823b020e0fd4195408f842e0864245859f0a86023c02e896902ad19760be865c8d1b00449b34645833e4bc22fac4db0c89159e43184ac88cb119403a85f488cf05f42df856710c2119c39c887a8cbb15a48154621905e21e491345f781de137c21c819d289221022f6d2fd1081161e0c48cec8a374cdc9c444638ab6106c26b843908c5140e20d90bc89d700a400b818f1039130e0ef879d04a2080224ec71f0e8e4e7c2f6877489371b9ca5586e4889f067c46544278086511220ec3e505710ffe2dc879286a316ec0ef946d26e50d3e00f8029036e32aa186c1ff113a0af629785da81f748cc87c830924bd007607d83b1003909be1928bd2803b05fc07d883f28d6007439f84051085007607d83a702fe03ec41f8723276620cc1fb801d1f1251ac35983d9057a2eac5d18b9b174e2d844668ba116f209bc0f088d0857b05fc07d883f0e464ecc41983f7003a3e24a3582bd1b860ffc626834f08390af6359826f057a0d442dc830d188a36ec7998dd886a337346de8ddb0d2a311a186c5b9084d0af666f8dad1be64e2c6ee426f893637a42718df2803b09bc07d817f28d620fc1fb816304de03ec0bf801d1f121c8c2bd87430e22130c9d985031e72203400a8027047a26dc49889bb139627440ca818109b244fc8aa82f322910076391857b0e861c3c129870b28d60b1c7f286c10d8a13ec45588a91e9a203400e8015013505fe07d817f057a0ec43c8840b01d61f14388852324161d8a15ed3a302fd06ae0ef855f1b4905fe07d83b1074e05fc0d582bd19ae36dc5cf8dd70aca0c349bb87cb2652513c6e4430d82de06042918dd0857b06ac07d82bd07622ebc5ce83a7119a2d849a68ba0857b05fc0d580fb061a339c6e382bd10423792186c17f03560c3407d42b387d61c7c0cf874706920aca186c30d06a205bc29181f989d607e21a8c3eb0e3e067c2b285c926ee23943e5865f0f46161c2c7859303be4ca43f988a110b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa430787b1002e063c1f983a70c160094302801f1286253c495834903064f741618281126e453c8a182f3227514c601483b1002e063c1f983a71e5a14c4014860f0f62005c01286050bfe007c3708349075e09fc4af82591e410fce39185d5082615c4290859d0efe2d3c1f9834e8a6301dc39b8a6b1e6512ee79a8901123e240c4828f2f12210e6e44e846c846f08dc3c784bb0eda0e6c3d580170052009400f85310f5f0e9c4c74531802e00a4012801f074e27bc370853114111eae1d3891286ab0d544c542378eda1e3c25d839b046e240c9b08910846f0f7c38f819f0e8e08dc4ae896504461c0446081dd079a4d141a4896a846f01dc2f187470aca1c7c1ef8737033e172c0f08a6b27ce227444f87f30eea08dc41785010f5e088c3d1c0b31ea91e3e25d876d073601dc48f899d13fa1bbc4c08a4126c228a225dc76d00ee178c1d387ab0f461cdc38f819d07ca079c3a385cb0f1e14042af944f0fca1f9c3f6888710ae23e425d87748f470f940f380770f451eae1f281e700ee29043d1c56527764ca439b889d14d6176a3b6c39b0762240449b87a3125a1db41d389428f4722f4377819b1256250c9a6893e8edb0f7c1d8807712a2079c0d1841314d61f141e3894e8ddf088c313439b8eda0ec42f1860b0c0a0bc436a86ef07360e9c35b82f10c1e00a4302801f06ba250c14087ab0f46491a3d5c261075e24ba3d1c349127d14d687b90ed05e643fa1cdc76d0c0a182c17886d5004a0b0c2f186b707c601dc00f853502421eac3d187f5222243dc203910d21fe0ef41799101073643b23fac60b004a0bc416180f712ba1fd4945840725060f444c647f586120bdc959923d080e0e6c95483bd25351eae305802505e20b0c302801f0502100c888925706124a2a3d1c6b70c16009417882c321c62e148da45358d6e0f8c11187ab0f4614d429b819f16aa290447a86d328b628e23d5c3f123991e8e00b8029004a007c1d787a31482282423586e08f470f8c38f8b5511e61fac32288cb13511bbe3d186ef12091e8e03b891f076224041f181e7033a1e8a377c3b10eda181430582f10daa178c35b83e30f56175c4808017005206cc1f886ef120613040c8817d22dd1eae03b891f076224042f189130e3e2d5447b88a50f56240a3eccf630fe914e629c91fd23d60b3483947d387ba0f7c4d047d1a8da525a3d7c4130f5d1cde39b89810b7e1e3a39bc5bb0b6e1cda2eec1e703c2257203bc3b10aee01dc39385dd1fa6266a2eec5e300ee1f443e9848f002e1c9c01481910ba2172c01285010b7a1e44113822d12ba037448281e102fa136c0678d3520921f5c2ee88450e8a0dda3e9c5771fa624b23e8c0770aee3f4c4cb40778bc601dc3c885c508261f140f381fd0ba208b41bb87450e92124c3cc8737098217040de4799891e079c2e585bd132206f43f2944f1245124e24781e70b96253c480895b13221f947ae41bd833a269203bc79100ee08b448d40779f1e13542e284130f8a079c0fe85d10e6a178c2e580170052009400f894b0fb20674280855f294e0ddc4bb87e50fce1d142df879902fa0d2c338865f1a6e221c90e944b037a124c01a80768f8717141bb47af8f8a266a3d5ca6b26291e8e20987c5098229ac1e3446d89b211b23c9c4fb1e711e3e20987c514fd1cde20980170052009400f87c512f91c9e20980170052063c78a46ef8ae21c9c65546bf9e7619463a483768bc728645278413002e00a43778a770bc6194453c45e38bc628ec35f934f14fa1e1c53d45e38d7e29ec2e38fcd13323cd453e878714f215b411385e28ddf00a430787b1149e1afc53d80170c0a17fc00f850f0dfe4e643778a3b069201744d8827f04b24924909828525391bbe35f850f273229ec37f8017005217fc02e83a5136209644a68195030244e412189d28d7f1afc1d38a3a8d7f00a4307837f06ba28647928a77002e1afc53e8a4f06920ec44a68195030221bc88e46bf9e4a286453b897b116a293a35ed0652455194678a8f85031d186e2d485a30aa917c62cb85990ca117a674184d709b239eca2a8e948a7314e416f82d324c114e684d82c92119141634b8928885f0f4c93743e78b3e3daa1c1c6bd0be21afa1bcc8bb02090ade0c493fe8537004400981ec832f03540668b4882ff054c070403d8c36117c01e416d854a43ea03bc0770a0902ce0b3829b0166059c0b683f51a9e05fc0cb8bb482ff05b41fa80b315fe059c11394551c5a01fca068e311c5e0fc4711819f02fe156c2f48a0e82ff05f462b40b382ce089caa981670536089c0b683f5032e0fc4059859f1fe20ed2059c167044e02ccaa882128167059c14d822728aa05b41fa819701461014a0683f107f205fc1c18379002202cc21782b686f30de408d4383a63e4f6c838819086f35034007842f01464f6c06e817f056f3f847d88fdd1f9207bc62c8c5b0836317a0bfc17f0bce2a4c2af8378832f089ca06945503520adc9b7857909e2167c109931f0706076c0cb800f20e10e0e032809f02350de657e8b0d15522a4c2608b0116062c9c582819f0e8e1c7c0f085010b7e223212fc1e10ad2106c067817d11a905fe0bf8b8b00fa35420bfc07b00fe2eda0b3c40907ea0fe40bf872d07ce05fc1f883f507f2059c7278e4d18c20f6471385391c8e15cc2e38e1d273e0d241e8934d1072) (ReplayFast.packedGroup 6 0x3cc0648262835b06a445e40c99e8625d42b180170052009400f83a50dc21c6c79a80170052009400f86e10c0a25744b780c901ce03dc4b286cd07ee0ccc1d6827e8193068c21c85cb283203243f38401100d03ce0cc80a50bc603cc0d685bb0ac63d0c1d28787134229a4524945909ba51b20d6c3a5014a06a445e85d70bc601dc0cc80f31e86470400f86050502005c2ff83ad03b21a2412c88a90f0e26d2079c3a51e6a08a47a1860f00520d7407981ad131a0f441a4876d237106b62dd856328b23f349948a11113a13742ed40f383c2158c00b8029004a007c4c78a37141213741e889a301e628f40b785730ed5066605283410bc60e940cc84bb133906661d281a9117a27f479a8a4107b61c6c7a18a65150e1d1c3cf8a70814b0d04052819914e102960cc85e3035a02941ce83d9000a0e743e98787074a29221cec4e10ac625dc2dd85db113a4eac4cb42638f0e2612052c1ad0ac6087c0528263043e178c30580250c0a007c05983f107ea03c414082c302361b5486890d30616438a131c21f014a06a42eb8077002e00a430980250c0a17fc00f843f0432167c0ee83ad074a046c12c91c104fe1124460857d03b20f3434488a912be26cc4d189a8835b066448d40a5804a007c05241998682178c0d6857d0332079c13185630f0e4dec2368923113a3d7c3cc42639302247c2e08d3907a228a20ccc1ad0afa06642338904833306b42be83410332119c4ce419984c606b42be8017004a03742f1848f00ee172c30785090052105400f85630b7211b444e889f06960e744ae85d707760efc0ee8991033225f21dfc40707f210fa1ddc7471e6a26121cec1e1019e3eac78e8f19077e211482b83bb06ba0e7482d42638bc60d0410f895d133a158c236889f033219c44cd9323131906b61a085e3004a007c27f81ad043e177408c826312ba24144ca899d019e1bf40cc899a84c7005c01280dd091e104c13184db01de3e7481c9113113a1294067897509d22602131c48f123e24642b1878708da248c44e932910da516425f89130d661e0a0d6c34109fe178c2098025003e06b413181fd0232167448f891909b24012131c1ad0a1e0d0427f849304c625744ca80cf1b61098e2f1834109fe06b4249850f002e009406e80770c0a17fc00f81a908ce098c08d83f5118210fc1e683ad074a07649cc93670b3e07742d8868904fe1d8445486a512be26bc29882c684c7136c10c80b301e240e4068801c814b0fe4052811b04c5124e482891f0f0e3cd449141ad868213fc2f1849309d6178c012801f03fa04642ce8903123e16ec2b184d90f0e176c491889d035a1e6699494591225167626d90dc89d7178c1a084ff0332124e00b802501ba29fc4bf84c109b24b820ccc3410bc6104c2b985c70a4205bc233890509b60662233c0770bae06a479a83a5238106662ee895d133a033c0cc4341876e0d02203c8030b390d063dd84930bc6172c2038467125624b44a58949120207842e08f3b044e123c4ad940d0e8e253c280841b0681119e2038017004a037424985e308ce1ba4113895d120a265412f84eb13351ba600b801f013a104c0148025281a0644374897512fa240c20d807d1fc11ba63cc84c10dd2298a3ccc41302fa448c81d841b019e2462233c977132e297c48d822700fa137ca06846714dd124e2e885e303fa1fb4116840709d61f0c3a2874909261ffc3cc897f0982298c03e85f48fff25dc53a8aef14dd1fd63cc84c123a2298a3f6c84d002e00a4a06819128aa07f42f18413004a007c3f68119013a37bc481890112362464260841b02fa448a3f6c84d28aa503400b801f09fa057c3eec05d01411eaea9591f68927124c4a5478fa50649ac16e91f48eff49f493282dd23dd1dae209876a880f104c00b8415003e15d405384f7080d1cde2b7810f8826005c01485c7021d16760d491c08a63123c26b85c1250e03543ee4237846e24ba0d6c509082a15cc0d644bb94823f3451444078136120a1aac7190f3d0d3e78a95251eed0d06a478f52814f104c20a857509ee029a11bc07d00f626ba03bc3410e46175411b83b100ee178c41f946b07b21acc1aa8951269e20cc520899d069e067c0f3857b15ba2992127c1e10b764c5406683d3049d0d062f18077076208dc1a0835512a228a44c09361074e29021aac5e3046e13841d884130f8a101c49f894f0b6e24ac0f0818307a20d52203c5e3046e01dc39b84e108261f1420393e7113e0d2c25d896b03c205f469a8a148977138400b8029004a007c7998f2d0976067c1d386e08977502c9f34407802e00a4012801f12fa3ccc510434192b62a1c270834113090ef60f3839e868316ec1f94237876201dc2f182370e6e0d044ad8923150e26141de83f39e6628c21dec4dd0f2629a21a0c53112d60ec41de83a706810ef600b8029031e0fca1a0c531076224fc298834102fa28821a0c077076212ec00b80290322183c1ae83bd223a0d048ad840700090d06111860b002e0ec40148191046e1cd4012801f07a61e248a78893102e0d0417882c30242450c17b90ca877b01dc1d884bb0a62005c01481911452182c0128175058627ac50483db033e0ef4261898d07f2088c89043bd877a21bc88c453180ee0ec400b860f00521ec40c783f3074e16747968531148226041a483d122b61db620280048b3b)) (q (ReplayFast.packedGroup 6 0x143c23e81930746446c9de8d6f201e0a4488a447d97a205f463b43859d221e1c746432782ee00720b8c04d1daa05c4a4242bb864e0e12057c2f7015e0aea004c0092621119e17082e7209d119694b920d05be42aa224c44908ca4804146922288cb0a2414292ba8893496c91b829323c11096083943087e744bc81e913705ce00721ddc23d0022009405e848a83d7094c9a085fb0223004416240c7a8620afc0f5821680ab0eec0d783f31e1a50c405e81150222041c1628e9f0d2e0154063805d0b8e490c27f86e2880f188c962842480ab0fcc05e82c50d2e3c3402a8791080351541fec2770dbd01561f980bd058a1a5c30085fb077606bca1881111d3e3c3408a810702221b8c36f83fd00aa06cc1da868309fd015603b85d7042a16ac02a87410e7a1cfc6a240558d1211f423980e104a601521fec1a907621a242be809303b50fce1dd85d7042e167c2d585b103d61e841dfc333057d0ef60c08c2a877702cc1fa94310f0a286a1cdc405035d0c3e18782fb05fe4732187d1ab061e46d2131c26323220be48c2426385fe0bcc8d1422187a20d241ee81e703460ae42c485850a59059e2ae85010b9610e431040c9a086410416e903c814f03347b9409d8f0e281203bc167019201dc2f180a714aa088448b897301de138404e86d10d66068c51a87830f0e2972110c077014e29540b380c90bc608841148973128e06741cd8a4b09ba098c368439b833a13ec1cd84d914990e6e2dd8413082a4bb412690cd14a1088603b80a714aa178c52684d9019201dc0538a550ac6059c0fe85e30c160094302801f0f0e088452e812113e60b0c002934f0e9203dc9be90d30ef60a0486a82f90a69098e07b89f304431e1c0ba8a5c814f1eec053816700ee178c1db8a4b122e17dc4a3416780ee098c1cd822114aa089c2e2833d002e251c01288c902ce2932110c263073601dc52a80c90bae15e41108735077e167c9b7439b84c603243c380771e6a2972131c0771325029e2ba8413002e105400f9455014e13dc241822d0456026a11bd415092a3e9a064c077073603244c941bd846e241a064c0c904c617441cd80770bc625cc0ef83b7128e1c9c52885bf0b8a460c1bb89170e8a06f4526439d83be080a1cdc0c90f36098e131807714a9098e0648263073a0e6c03b85e314ba0eec3c98a4a877713642e786b328d50e6e2f180c904c60e6c1ce80770b96104c3c982230f8a292c528856106821adc3b889f3109211921cec07714990e6e13180c90bc6005c0148025003e1e4c1cd8997132a158423688a10cbe1ebc1d8892d131a108c4ae439b8bc601dc06482630f2629843c9839b0ac2293423688a10cbe0ec44a38973033228321cdca5f0b720ec44a48a1127ce228432f819912e90d062b0923910da0e6a131c0c900ee104c3e28a51149a16e42f1826309c20ec44a393e7113e0d2c506818121be25ca186c57b090d098e03b8916833315940bd937682cf037437440c980ee2962052c58b105d02762dd81df09c203bc1e284c5061901de04e80770bc6059c0cc8959014a2a243a3944f0fd24ca4369889d01922a1439385c527464d543fa8a72819315942368a72814b06644ac80a5019229cc54285b504c506661db8a8503320d04522934f1512260c1f287470332079c1ce8a830a02262c44e8c2714e50e762dd84130c16183c30285ff0b8e15cc2c0852107a205bc3ce84c3069614bca2f4341876e2a140f3860b0c1e18142ff83dd034651641e387e515064ccc2e38983019216049cf8a8882cf027403b85e3133e175c79a8a8906820edc0d48983074a29148e083df0afa15cc5338a83073a059c35b849d14590e764c1841313c6213453980d50a050d0604e80771e6a2a243a385e30b96005c305860f005218142ff8959130607840c7858102f6278c4268a73091e170497d80d50fae3c5c42242638aca13642368805113a280499483fd28b229120d5c22d2819066627084dd12423d0c53341858b762b3a064c5d5030902962e285d10d7d02761a080c914e203241a081ab123e26040f080a512a2178c2e58017004a123c2e080cf09b6037404e81990e6e2a1c53f87470a0253c40f9409d923e254400b801f013a13fc532807d1f7906ae0528341019225442f18a7103322a1c0d5899d04c60f7c1f18a410dde27f2131c22312a2066454387190e8e123c4c081e10b96005c0148263032229fc0be8991224223c45aa80b284c7043c39b854314ca22f43cf89fc835703241a080a512a2066454389810b82513c3f2834b1a6e28a20ccc9810baa3cd40028749133a0f641bb85c7035629fa064c0a50bc6158c0648263073a175479a8005269e1d241ec83770b8e06646bd87e72652197c44e846d14724bbc53741999e6a158c4cb81990f2a11b21cec2630b761e1c53a84d907e5098e0f08563129611b444e93291eb63cd40ba934f125a24dc9b989428333005c0148025003e3cd49a7899b25de263a0c2cf350ca103ce34486de819303242dc89768193178c05280c9120624ac27093e7113a4ca41de826312b9032600b8029004a007c064871b0e3203ca064c0c912ca1e1c0ba8984819324ac20980c912ea06144af819904c73cd41314199802e00a4012801f0bba25743c392c301e726149a786e0819313743c389851e6a05d44ae880512c902962f180a50332) (q (ReplayFast.packedGroup 6 0x22ec0c248498042004c06d4843a50e4c142364841843e088c1138bd1163e3a5412784e71d0520ce3c38cfc905b1e1c67f48258f0e2f3a410d2b105aa498240bc817252d1936008864c903b0cec83648198ce60e423cfccb30f0e32c22dbc1e7251e5162259c5590b6e14041ef871f0e8e17340f39459078e1f943f384d5110e215c246843709661e7c6374817a41a119417082c9259210cc938480f8dc20b12406c80d24420b24944480d859e2dfa405c63d26d11fee4e682c1057e249406087fa900f1e1c63048058f0e32323ffc41b09c63e62304c35b06b2182401082c48ff7141c2d947f5a29a4504170912c8fdb1e1c59c47d3819a504a1bcc17b0ad60de2261c48f09851f46205940c8f8704dc09590fc8f5f06742b284a48f432d444ea43db87b635346a783df1ab90f6e3d083e307b635e23d0cd7107d2361230bca1d0c2e35323bcc5ad0ef2134a25bc4b729310f1607b83c48f3f132c26686b301ce3f8c3ba46798ade024427d86788f3b068c2524783901a1e0a3cdc0b3087d0af6273898b0306227c1a590de83ff1ee43de932911460af40ff42d38b9e481493482d321451e660ba82c08f2b4bdc7694793a2ae47da3c1c57b0e464f521fdc1b307f651ca3b8cf77261a2142210c623007210823b5c0bd02351da638586f6867f0b3c09582f7015e409c19f455f9f3e540c2ac855f18111cde75886951df914765bd9459178114560bd851c84c30f6c13085148dd320ec3ef8faa8dc30044a1a46bf882a01dc29681170d96134a1eec3b116c90dee1ee837b25811ae60f0896689d316ec27446adaa560072353cb1900390dee1bd883a8c63402414792a48a1b143459a4621863a50c218cc3192861185e6ae83eb197d15160ea80a286a718c41a9447588ea509a243cd751b320fac66443b38d161ab21b3cf7105263ea20cac1270f91012644b86b8807b1a9c7b2803d1bbe1a9c7b2803d008a3e1c28585070a1a3e4c3b58f9100923c8c0b68f970dd20a947a0825b0a223e542538d911cfa0a341b68f7f1f160e3c1ae40498d4e3d9401e82a504a900f63538f65007a0a9c12b403d9f2600f43538f65032a3c2c2a2853b27be3e44243845f06ce1d6c8ae8f9700923d021b3cf911e463e1c7ca82e71a7d012678586a71eca4f7c7c8845f1f0e0a5c283851100ba362a01ecf871e160a5c3538f650096188412a804926ce33b49ef82991e82185c7cb8f911efe00f432393930cd50656285850d0f623e2c7c686a71eca141c1d98f2300961afc1b283670e6e3d040ca8f968d7f0ecc79186bf0d4e3d940258f8d0dc20a9c9ff46e19e163e1c3538f6508763e541728f930c4236ec28385450a76462424346bf8d4e3d9421d86a71eca16a42cc816d0ed10ece3538f6507664c0c78543b38a1614343d88f8b1f1a1a9c7b283b31efe1afc14c88c71f0e3e34171936d1e811afe3538f6505321cda1d9cf8d0a1614343d88f8b0d4e3d9428386bf06ca0d9c39b8f411f2e013c0cac1950766539a35fcf870516141c35f805d1f2601d43538f650a8a14ec99f8f91090e117c6b146bf8d4e3d9428386330ed60a9c37091631f2235a435f8f968ed71a9c7b2850723111cde3538f6506ca0d9c7a08b4b1f2d09b6323826c808f011c75047278c3e0a24323866a8e070bfc4e346218a0e1882374c5070a1a2a722cec45f0b391b8628585070c5e1cfc38a46a79f0e1a9c2058f488d7f14447a046a79f1a0b7400e46518082151429d80a1013605442404621889a117ca3c8f9080b30164095808280930124a0d45e98a76451a250c45d09422b6c3438b3a8bc70b2c85b45dd8bba178c84382d92131178e17782db24bd1776851926905ae4a9a2e7c5cf05be0b9c16691f28b9f173c83b82c92125173e16782e120d5045e00f8025022d156e2ad93248b97117482f426b8e5609aa2d7d0252139169e4578ae4813b16bc2e58a010b4e27f479a809c8b5f172c50085a713fa01dc2d784f5082e1054012801f022e134c365809c8b97169c4fe85af09aa104c3e289f900ee13b44fa89f708363e641d885dc8b5f172c2d785a713fa104c4fb85cf14021f1479c89f913ea106c8e78f990452177649b817d12c9173e2d389fd0a6a02722e5c535140a169c4fe89f709c627d479c8787140116be4868535140a169c4fe8413002e00944b2878714021f1479c89f701ba27e44fa84e72181169e2d385c500ee13c49aa8227097d169eaa9807684bb154c12e459d806a1fea2c5c3dd2871118e2de8462885316e421445858abe48722c0c56d0d4d02be16780ae82c70c940b1434d828e0d322bec2ab101515e61508e54897f105c25f40bf8b4e02fa0b6c04502d915d606191da8abb030c9c745359ea201da296cf5700ed143e18c87030c0224a2281c5cb238d13ae2b993e0834f17640d344c38b7a505225fd3bf00ed12ee2e191ca896f09447d544a58b761f4224ac1a30985124e25b8dc689071cd424181a900d6101410c44838e6a1ed45e8873507e2200c3fe85b109063a4440185af07e21ff40d9821918ee39bc00e83cd074635bc249816f092a129458f80cd067641547ed8041288d129600e84250c4e1f3c158849d866a464a24aca31145e020403d8e7b163e490c41344938b7607840fa93bd0696020403d889f1cf62c7c98a89c90bd23a2a241cc7717a216ec73781e1079a) (ReplayFast.packedGroup 6 0xf942db83ef1cb503a620580e90b4e0fa495640e9830a06e432e81e100d6102c1e6800d080a0e9c12a800500621d7c3ad80e91fda4464314817d19f602b474840e98eb61d7c00281b90cba0784035840b079a115c0568fed19e218a445580e919f500c6018848308ce46ca0c2c40b001a08540c28031255a11a42414185842a01ac0c28cff03721ed49a78d01080a003420581eb02d61dbc18c940d10650c660dc819319f605f4890877322510856035818519fe06e43da934f1a02102c3ab8319139a4abc10a88328633003421e875b0ebe01ac0c28cc119fe06e43da934f1a02102c2d384011fda18a476a831919f510068c98787067633f44648ac2830b06e43da934f080a003432e81e108160f340568d6f08ae100421e8185007a3d2c8c991730b4e0a449b28fd90bcb010407141858eae1d6c3af81b908160f344e68eb7255e008410a85e91d2a018c0c28e9088030034241840103d605aa200c76f000e1b8c36f840109aa09dc74a824f09f62c7a2e7c6e30dbe13ec13b44838062468222bc40b055e00c422b92ad08d346cc12a84678592460222bc2af0372102c3af875b087a169c7f686291d223b5418cc17d22fa0b2488d40ad8e8e513c1f287e523564ccc1e582cd059e0b24056429b910e14f4283875519da0a6c2d9413b8eda0bc4205813b11c6097e346825d9cea05ae0b5846723020b7c83142158b8a17a498b416ba2ea4bfc82a413b8cba01ac09d82b1081610148cc413b87c20f8c68040c79192075a035c40500d6102c063816b0b8a0cf43a88107001a028c09d8b6518d62aac615808106763f6a09dc16b0b8a102c0068fd30a8608540ee85e509aa031c3a88115020e039c19e856d04ba01ac1e6813b04be3a3c801887a84bf102c2e2833d001a179426a856d04be2b4c2608b130cca11a458a425f8326102c2e2833d0cba085c19d8d691ac6097c6b242178146446c7ed817d0bcd04ee5e78bc5152a2f245c680cd067601fc92c938d027505ae12e806b1e6a0c6412e8f3520a20974035840b042e05ac3da42178cba0784063825d00d6102c1e685bb0906227c1a581f503ee05bc22b821700a9120e20593150f6a3f4437781150b9e1e1c24145cf8fe22c7222bc40b018a1bac2d383e9801a10f2063c25d00d63cd432e840b079a0fa422b80c722be0ac43dd4457879a102c32e806b04ba120c1f4cf3507d217147e9856d0ea217942a181932862003410a81dd0b62403c22b82b10b9e31dc7488d6f02fa0cd48a044578b8a0cf46a584571c3638540408c530b7e4ef22e7c3e30a72051c07043e996ca2f445d88bcf0e8e0f8c43b8719266623c43c38b55179a554c5e44319979a20945e8425d80d60e6c0c9840b04ba0154202821684bb01ac1cd840b0cba101479a81af001a0e9c1ac83e9032631dc5e88e9102fa447488c83c32241085e18c85d70776085c10c800d058a16ac300825c87d306bc1ac85cf07d246ac1e191a687d30ac40c982cd05920fa43cd84570de6075a3cdc88b2269173e8c983e92331115e70d8c5302fa2ec21f4c3df07d2357c379833b161d0f2620585a680d70ec403542d38b9e0b4a035c1a9076e3cd432e840b079a120c22b80b30f3606bc10c859f03ba01ac4208a2b18ea3a4c70f88bd022a51c458e8e89217e033427083c888af115c1d2885888af0f8c0d482f110ae115a241cf3508163a542418e9688af0ac43a3871f115e28ac63a8a2d10ee4ccc4788b551d12508422b8b1c915f1d1c158878718e628945148877266623c45aa8e8728422c6c0708337019a421a42cce5d1cc21e1c72f4857857e50c4060821290833de451647f189c23a223ddc3e323311976205865d19e61eec7358f351cde1fc45e18787076239b23f8ce650816197467987bb1cd615940dc8f351cde31a41e680d510822c443c38e6d073639a40c9817d0ffe041481d8e63069615ec44f84fb0fe21a0c2368ed511fe399a1cdc40b0b8e1c442b8839b00c5210663480d50816197467987bb1cd616ec1e6944109ce227c1a58865250e04140ee859102de05f497484ad1cd2106401885c70a4e14844e687550bd11eee63483b71fa615b40c98bc31cd205f44648b1129ea399232ecc6903be0f3432e88410fca0d2c9438e648cbb102c1e68c690cba2c44729934f1cde21643dd8e6a8cbb077c066865d1cd2503473585bb03ee1f5c99488411ca64d3c1d3885190a239ba32ec1df0b7e07dc3eb87db2652197c4208e53269e39bc42b8e6b0b8a0edc19e8bc31cc6067432e48578f0e215a420c1df29324fa486c8e6e86ff0dfc45588411b8d22ae1ef83eb19e51f7e0f085b707962dec41d82230fbe49bc54a48878b8e4f7c44348a5980e1ae45f548a38b8e149a44bc18302f6301a44ad14105ce40fa449d26d212a0b9c949488d911a0b3416d9158911b4104167904a8d1b0b0415f85fb0d19222e8a99045059e10ec8b648878b0e235a440c22d22611bee1f286fa90f716fc0be93bc87933cdc74742d59d2e33fc1e48bce85a70b4c16a82ed16510b5683682d5210d0fa61f48e1307be38421f4c3e307d2394a410c82123f921067378e61108254ca43cc3e51c4121b600980e290c31fd4167913690b71d2c9f2941087931d1c0f383e50792513a1f9d12f07e644dc3b782cf225921663c38e5310af0e9c73648518f0e39b20c2c56502fa)))) (q (q (ReplayFast.packedGroup 6 0x213449e88e7088e1852246c1df033a07ce66281f2891732dc6398b731946420c658448383c2344a218cbf910863002200c4f520190fce7b389508743549c1d090bb059a4a121d0c2e3059642520e7c7871806073c5b94395914a2dda1c6c38d051a0a2c7df438d9f660a5c84243579f6e41fc14790a0862305546ef86e6861f056478686e28173002420580b8856316b43c093b681fb177407e82b1059a178a158c0fd25020b8c84940fd85ca0b9c167908a8013002420280fc84cf0084436420790c244ba0a0c75b006103f600e83a3074e00241ca838d04ce0fbc1f883d9269e115c07e86bd08ae23241878311142e05041038d81079e0ac407d831985fa48b20a0c31902822e643c38b96863333443c38cce828315940a081e71b061e1c6c2431184860c4419a917486235024396430f88ae0c5418787cf066a03ec35a9192861f38743c68e6b066a1d3c91490ef24be0a24188890b0dae49aa133c009003a03f431083ef07e20f649a78405071a0e9c1d188c901ce099a103cd811b422e546668d59079e079c3a3819d05620f2c9e2820684cf54ac0628fed12ae099c70e878d093a35aa133c1b504ce0aee4168d0084cf16ec0ef82030fca0d2c0fb83d310a1098e3c38e6e836b0c6463b4121887a095c12986df04ce17e42fd86d481fb101405cc3a3081d00ee2838f0e80370b4c00e40098746002400d86df04ae0e9c246401b801210341d383a307fa4d3c3af875b0eae10f400d84310662007403580b90f42090c7398f450076169a05cc53901723d6401d40b9807a3dd41648fa080774b9c0718013008207b40ae84f523bd006e00e83a3087a0e9c1fe801b2846169a00dc3a3087a00241d383fd003600ec32a86e5028e010a048d1e5078647e201dc01b0e62004c20683a3087a1d6c3af8009074e0ff424185430aa2018c33081930cea00ec7fa80438b4e007200dc017002a1ac420687570eb600241d183a7274e1cac37b838f003600ec0a580910d121b9201dc009081a0e9c1d183fd065a10f43ad875f079a007403585a7018a051c31486e5008602e4131830f007502e66148d5b2826355a021c2431fae45d41459170803710341d383a307fa1d5c00a8017274e1d6c39586f7071e10f4358875f03263fb402186790d1222a42d382c6801300241d3840d07460ff400e801b0d9202e407e86cf00ee048421e869b0b4e39cc071801500264e9c0f6850b0645048600e80b9074e0e8c1fe81210dce051c9564121803a0e9c1d183fd04ae00c207fc79f196902ee1b5836d07e5006e004801d01720e8c1d3840d003613d407f80bb0916095c37340bb8d8e174c3af875b0eae1ac41bb80bb03da3e0c2a3850d0402152496e40bb804e239c39583570ded006e9a783a70746007400483a101720aec20686d50bf2094c245875f0eae02ec241801b0042048205dc5490a9a06d47c180bb02410e862fd86af04a6122a004c01d074602e415d840d074e0ff49a785d7035e200c3fe81b30c4e2bcc2d5807709061b5430680091f8e249441383a10a821002241c6030e62429a05cc40d074e0e8c24180b9091b122c00e40b98ebe1d6c3ab86b10db21b5c0ad815d1fda0104314934301c6006405a80b9014219442f485b30a961202245c3fd0061120e12a9341008a055a100c75b0eae08021fec3fd000e1dbc21985ce87fb11a422b815b08ce13ec0088eb7058a1b0c1fe4469817a3c3475b85cf0589119e22b815b02ae13ec050801900d20b14361833288af39d415f943102b6055c00c801109f60282200c5c712d2221c031875b05a5043e27a84cc811f041c45e868f0de6150c02e810f011d0fa646483e91d3a0e9c768837901aa3b0a1f4c2b90b823b0a1afc17b0441097e0c1932326164bea100c6f7274d01ae20583e91192031c056825f00d608042338b7a8403102c1f488c90cba031c0f080ad00d60f34100835f1799080632e80c703c202b412f83cd0b76080494381f708022f1a100c5bb0f0e0f940f087470b9a1f5c1a593290fe6227ca2c8201073a14bc299853701ce176c422877509aa123425a86b3099e39641d38e888803097c063878701aa0ec474043e98cba031c056825f00d6102c1e683e90802115c58d878707622c7222bc45708cf33f43c383b119fd115e06681e107ca0ec422b85bb0f0e07dc3eb834b26524f6444f934b073a3a242748e1f01ce1b3c5c48e7888af07841afc35f0fca0d2c9438e7e8803078454a8bcd019a16ec3c381f7179e1f5c99483a70a390fa62e283b7283e2dec54a8bc90e3a2f1a1afccfd28b20e9472e40c7879a197412f874700d630541f281e7018e0abc1e5883b06be4eec5b28c1528b20e9463340c788160fa40638c7287d301ac60a840b07d2097c3c38c75074e319c0d1865d07ca1d1c1e685b709660b246388571080a221c8bd43e984be19740358c1507ca102c20291aa86331e1c63a425f8eda01ac32e83cd1a0231dc0f380ad17a20edc74a85bb074a3984a2c87e50926234a10ac031016e05aa0dcc1830b7e3d84991418584be4ab20b2d471091504ee2b9888681d3203441040ad81d20abc0c2813b037219740f0806b08160f340b28193015a05f488d8215222a00340f5421585be0b8481d8433224d05964e685070b8e1f1429193df0dc2059475b94111ce216ca056ccfb1c3605d47488747015a) (q (ReplayFast.packedGroup 6 0x8f425a8784888f1034a73821182ee03aa0c2c5c7088e171c105840b0916102c2e389cd03fa17643b087110536061424e80c103da004c071847c830b39d4a188785030a1fec784888e841708442e389cd08d6102c246820b0f0a0afc22b86df0d0e124a105c2110b8e12343b0870d041611ac1e689cd0b76159411e84b50dc613542ed889f069612740ee81f502f61436035801c893b171c3b0840b0a0e1c042d9829b1ce20072249c01101821b842f492f2891b11ac20585c709171d34a088755000e1b84241d32108fb05ac00e446b8b8e111e3b187670e26504400880b726ce0c9a108c2110ec6102c22386df24621a74786876f058a055c00c80110fb9111e10887630326102c0048447089205f4893911b003a0b9c170903b26fe4452224cd0719f61a5468844478816002421280550546055c73a8317011d084610885fb0c021a7437186df086b13ec218c05d0e7e1a22108c2110f3208f497b82c10e0210c2108c6f902fa084426a800906f110c66968d1d13361e1c69588190dce1b7c91884f50d6634641a08d24883f1a0463a43798dce1cfc3e34301847a12d498042b3860210d420f8565033e0acc1bc8430856715941598c8f259a3452159c19f0aca11ac159441f883e2fa4a838b75269a303220fc5630f0e107c5f54435886a30242238be6886b067c21a8ed1196e4d347814435833e15ac1bc8c8d086a344a180c3011a122f646418eb50ad64b32180c4490aca11f43c3830088fb321c9668d0c889354245ed44479f9a2e0a21ac19f292e16243f3817b11123e9474944319f4a236c3c393291922552468b42b399761a541598c22883f526c46d8787265251645c34397a2d62f7a1bcc88529350bd647193090ecd0aee371864f0dcd09d60a9933d0c9e1b8a131c5c70e961c343b241cfa3ae476416591dc810b021491682c92465021616e82d12451017e87391e5240e48048ec805f0d220212087c2dd05a249ac7ff922924c20a1c59e40f3859249e43c7922d20020a2c59e40b5882a043c03b400981e61abc35880090812073c05a823d11c63adc01280b90e1a12d4249861481731b8401080110b8e018c451856f290902d607981cf0b8e02e4004840b016a1ab40a6cfed0c5102d607986af0d62002420481cf0b8e141c05c822308161d4c386814d003a02d4a958e99028a4b9c2d98331088e12620a6c1cf0e1a03cc3a980090b8e141c05c822308161b5c00e86af0d6202d4a958e99273a16cc49e92e708021262079c3a3001210240e783a70b8e02e420587630ece1c4c386874d01e60074a958153109a4cf4371893d0d3103ce11e82c1096a1b8c0a684fb066609d407941cf801203ac1d38009045a120c05c822308164d3c0c981cf04c60bd41bc81b5072e064c9a7822308120e8c20f82bb07da20b215dcbb11c2e0aec674441f845a0c5420f83351102387a20fd15302fa20921cbc7871d1d0de637c836308120e8c1c7839707aa0de40bd818306ea2ee45c083ed24290e5e28d83970dfe30e46318b75066a0fb40c0915285eb1be40c982f506c610241d1838f083e32ec37f8cb4883f0f5444b8379a26645448b0913d04860bec50942f59a0231dc7488e8317a20aee06a848c84c7157c9a7826285730e147474263a46a0aec13182f503be107c1ea843506f20fb415c83e58f0e30121bcc3d51c9238ec1bc8bb885eb0e5c17a81b4872f1e1c65942f59a920e52131c1930a3620b413183d503061e1c89983a30486333a15dc2bb1a0234cc6918c251a5a0f5406a9412857710c463b8cbb194e2ddc8418cb4839f0024241840b045a157c05c8223269e0fbc0e7876305ea1be41f282bb072e10c60ef841f07aa10d421842bb9a2e0aec0f08c2487cb157c1f282bb0892078428d44498f0e34521f2c55f072e0f940ef841f07aa1e1c21a8ecc88630f547808eef180e0de606a8378883f107c748935d17a1107e3c38e8f26ba2f3a1cbc1b5072a352407f439596fa2dd215dc51b05760f5421a82d59a5a098e3c38d2a839f002405c8193081608b41f78397093a1cac28586af09160e8c2418223269e11a42198dfd09221d6437b8347071e1f0436b86d90d9e23a40ac807504c6073c20f851b03c20e6468841cf83be073a131c8e9246a064c2af850d039e0e541cc82d504c60f4c3c3847d277a10c216ace6d07a60b521cac3951dda367477b84d908910e563c38e91072a20dc76741cf839e254c65941cf836a48d42af851d16ea0e545b486ff039d14760ce943f049a1bfc65284d9195914364748193083e143428dcc230f0e3092286c3d50732160c5c0441f883e1124660449d847a1abc35883ef0939122e1f78009081602e4116874b0e9a122c3588397047a127675b8025274e35dc249c2750f81122e3b1849d02ed120e05c8009044608b4205934f07460e9c07584930916120c610448b83be122a249c55f0326146c245849307aa14340c185192266090c6cf450d9dfe300c765817b07ca16221ccc3d503064fe48998d7f22a10e5e358952b1d32053c0a28153109a3b5449e833106561b5c3678d7707320e5c242850b0a1902d62cf85ab0b4a16c41f384912a5602d443681ec8a3730846948cfd1a5e097c68f450d8afe146a25ac6cf00ee35da259c6e5029a0cca24ed33d282e1c52249ce8d1cd63a545778bcc888f1abc471952b028a) (ReplayFast.packedGroup 6 0x192425e841b117225e4a5841b58b721be43cc823d12ba30943c38c2320524f5c60d84e327860ebc607410b8a26011c37c80b91d6d029635787990aca08f463e8c87182e042c3c380a5190a0ad4640410b8d5e1e64643889d2652513c63c40478a261abc3cc81bb030a159411e8009008e31f46818c85056a3204052889f0ce24fb40c08c66814b1aa42368c7b016231fa023c5130d5e1e64352800907fa0614111954b0aca011c8178cef0b721e1c05284fb016232bc26c846d091e093444f88a100ea219444484a91f4a106486b40b189f6125c085858c814b1e1c05284e3193902962b285c90b721e1c2ed824d193a227444f88a110ca22247d2845f08b2029425440478a261abc3cc86a500120ff40c282232a9606ec2b285c9036a198c02380b11846326c6528cbb0b72138c38f85db113a227c994886525d6163c2c8882f08a212a2058c18503760ff411180092a96144c0da8663008e1abc3cc86a50aca08f415a92350162135427a854d0bb615c4247889f10ca12a42b285db1142197c15a824d037e117c965857f183502c61fe823d03760ad4075818504460024aa58513036a198c02386af0f32159437280b100ba10f420f81f9078a14fc830441fa57a4b5416e9224878b3c34367855d099907e60d38571193d02c63728f0d0d5e1ac411e870b096a0b0c484801900221f740ac40478d5e1e64358823d09f602c415a8f390af640a49eb839108862d4c0238480816313ec37286b30b121ac46118cbb13060fac0fc8401096a32b40588c6309b20f120fcc263083e32ca0dac5130d5e1e641fe8223037606142a8855b03f2308c4c18c4f0d5e1ac411e81b51a9232cc131856f0cfa221c37288e9096a229a0fcc6af0d6208f415a86831e7215ec07586e520521d0c78683af08121c2c21e81f9121223a22adc5130d5e1e641fe82230376061411e855b0b13329460e8ca7056a32843408c6c8ab7144c357879907fa061411181bb047a156c2718c1b193a15fe2b5868118d5156e2dc8565047a176c44e93290afe0ad42ad8c9727a231aa2adc5650b72176c44f86712786156c2c1c05d186915c62e48ca51926329c15a84dd0ae1154628986af0f3200241fe81850446552c0dd85650b9208f426a84fb09ea15342a88ca51926329c15a857188721c7c91a8ca10bb614049934551847a15940c281bb07fa144c26a84fb09ea153435787990012088caa585c908da227499485510ad610e42b882b50aff308ca2c8c8e8ae34ca460f93cf196915ae64d82b5192d15366568c9f192a0ad42dc8ca90bb64c3c2ad451387fa06ec0c2856500121d8c37c851b09aa13ec27a8153003a01dc0bb85370dbe198c2a4854b0e9a1d9c2da85c70bb6227c4508671111215347d2856b27a2144c636841b0aa232522b5cc9719664f0c3428c348aa34f442318c6a8a9b31f463d8c7f08c63202058cc2318c602c4656454b8ec618f411e86150cee0ea22a4c63d0c06098c21845378ec618f429b85490e161f1a2a4c7630c7a11aa29bc26308d5146e3b1823d00121b8c37382bb0d3a3c34a0b848d02b2377c0bb80eb12c612761318614891b505c34e823d109a185440c848c87fb06ec206820b07fa1b8c786831f1212056a1fec76309f60ff405b82c50bf618043a6869d0ece1b7c2e3843087fb1d8c00e8177081e0a9c0b686df1e1a055a105c40d0d5e10cc16280bd0186056c27d820b00ba171c05c8753092506ee205849d037610cc75b86dd017a056a0ddc49d011e1014004840b047a0de427a86db00ee146c0dd816107fa115c33d87410ce61cf49db87610a3b166403783328a37127420583790db613ec0478405139a00243aa875d0e7e0ff43e382a109260afc199c333028e11f224ec405081608f424e875b0eaa0de436f84f50d3a1e14364829b00ee0d8402e449d880a2734205800903760ff414d86df0d5e1d7c3ab8eb70f82006413f8725255e17a214dc69d1e1a1dbc162801108cd06ee047840b00ba171c7e38007058a02e423e408f880a273420580090d1a07ac047805d0b8e0a6c7e3880f2641031e0638c3e830b061435781bb08161d6c0038eb70172006400880bd02ae056c27d87dc8377061435787990d62159411e800911c610cc75b8025018202f438081bb02b610240cc81f9091b098c3e341bb830a3adc00880190b76159426a84fb0bb6228432f848d00ea028486781ba891b061436c84fb11c63adc0608701017a10cc35787990d62159411e800902ae10243e0848d0333102415a83af0331123675b8025139a238c11e83b500ba09cc2e393b70925122e6fe80ea833303ac0bc819884170b1421984090032004405e80a102ad07f613983b48333103402e80eb0d5e1ac40c987c7087a066467d8be3131a33dc9c89029260e1be49eb8cf483f3185425a83330caa1b920f9d0af21360b7483941c39dda1e1c777417983be06740c9843d033205e465e81f30f9603549948e832932395a0bcd4ed02f106661ea817b2266454416f904282f30674aa485890fce05ec0bc865f0fd63a4472d8d6903860a2c9ad4185830a082c0ef85bb0aca07f41e6840b06f213542ed889f11420d2c32f81f5033201ac0fc43798dc63c343b7815a83fb061410580090ec61be49ae81fd09aa0de20fec1fd0b7615942ed87af11420f6432f8005081a06641bf8e5a88d7))) (q (ReplayFast.packedGroup 6 0x18549db86090ded011e11e82b5041603ac111822d075e10f43578799008e002427d81530dba23a40aa810b17de15a476f4155832605545e6410b875e0ad40b0819918e63264040810a80eb011c1d7823d056a082c116822301321abc358902927ae058421e80090e861b942ab88ad1e1a01d40a788a882c3366c6668c37172a364c8878d8c80eb082c204823d056a03ac111822d03260ebc21e86af0f32011c00488e902b201d40b08cfd18e605e45e64161856a03ac1d7810b02ab300c1cc8b7282170ad40cc8cb1194618ac64c40f58e7e1c2c25a86e4814b002403087c68133105420b807709ea069a030c5c7047a002403082b505ea0ed404780990812188418f820b014a055a04cc5c700c20bd411e82b5081a026475b80250215026613185c7047a1d8c3b387130e9a504423580250f821b7c32a8614811f02dc2198063a8221d9a030c3cd0356171c02382af0012018421280bd1e1a3adc16286df1f8e198c39f86f90f6a018c5ec8be7170603d4604406380121ed42028005008e018c04c8e9d0565018e202800508160f340aa4061880a102c4e685c7001201843ad87550e1a1c4c388837908d60ed427d86df09260a841df4061880a001420583cd0356171c02382af00123f1c00392f705820b140ab870100421b8405c80b100ea018c2918761001a155c3a28061011e05566f08c8d07d2344a047c08f0133342461093611a61023e0ce81e71d3a0f2c9dc883880c32f645f38b831f823022023c0470816018404785c71f8e001c16286e10172120a047c047081602640308009080a023c02e87c708ae02c475b82c506f2058436f86011f8e1d0439e851c8163004405b80bd08cd02663c2831f0131018602389cd08161d6c3aa875d06f213ec030869d0f0a0b1418f84930133017414d4061808e102c3ad837909f61d743aa89cd0dbe18bc030860101a6124c1624061808e023c023875d0eaa2734205875b06f213ec36f806109260afc388823d09ea01dc1b08277080a0a8419940618c5e011c205875b086a0de2023c0990b8e011c3b1806109f602c436f94170862034e30186730e2902c604c85c7008e018427a8763001202c42fc860308d502c634e8077047a0e443e340618ec6002437186e705763c34246815902b60c4410840478132171c03085bb008e002435886af04161d643cc822308663adc0088021032203ac157860926ce034c1b18bd106fe2f0c3a383d30fbd02660588767086602c43b386af01320b02085c6b100120ed43e38263274e12d433b82730965026605887670416088c35886a50eca0184023823d0012273475b80190022008401280c1036e17a404c84fb09ea1b740aa818502160964370849301d637f42d981a117962f1c8ea8bc8834323a41ea83991f360d9c5c940d397ae2f0406993f8821709cca7b82ac813327343b38eb7018217a410582230032002401081b7017a00940088765047a4f248f1810b013206840c2c6af0d624e9c1c8844b0a16098c9b3848b0de1042e3b386b104b2028408593a70a16098c24585b282171b2433a86e4816308f43a5874d2612504400c80110042009405b80b1274e042c36e867d0cee02849e4410b8162082c11e94110e961ac42358025274e1d4c2d893090e0200640048021036e0d743a687490b4616a403080470dca135420487c1021609cc12382b503d6155c0c9836317822dec1bf879c821707f43e040d3a4e62f52058d411016e0094984874d0e961d24023823d0ec602c436f86c9063e11ac1c88713088d02c63b1823d0a9620640bb94da814b0aac36f4061808e2db4030874d0d5e1a7405286df09f613d43318b6b16de02c43b187670df2171c2318b708163011c03086af014a13ec34e86df0d421d345b685b90162171c2498fc7057e1c440ba839481632da40048b67018e0d243048b6d09ea2dbc24784fb16d610e433184d516e20d4c11b846308360dd4047920e80c3011c5b0800916ce1e645bb80b10d62018410582c5018e004405b8b690c120d249b383df080a1192030c0b10d621a94004804716ce1e645bb871f16da24ac5b0823d0816088c5ae81a307d61e1c5ba82b516e2156406980610e16206426c840116dd02c60238b6d12562d8405284fb09ea2dac5b780070162102c1a0876302ee1acc36f85490a9502c60528007008e13ec3cc82c50032004405e815701420ebc1ca40a58dc63c34052815b02ba02dc2f240a58816146a023c5c9047a00242b2818503760ff4111954b0a261ac43578799008e1be405280b112ee30746538cef07d61c7c65282b5205232849eb85010ae2327c27a81e2816300240c281bb07fa088c2898047014a1be435787990d621a94aa585650b72042c07581b503ca32d40fc85db113e2284432865f037e32bc0588c9d25961ffa0dfc48f095214440df41f989c6136464e80b1195d0796352856507d61c7c3c381e51966018427184d9193602c465641e58f0e16e435786b10aca08f4069897f20524f5c2b584e327860ebc61a40d38e3e0fac35786b10d4a172411e850100c2135427180d3016225d481481e385621d942cd8781274e1da41a381a7086e21544188386834f0f1426540d380ee2bb40d340618a0216e42e485db078e227444f85910b26078c0f293290fe620bc43284ad040a1dd421b84110952034c07380610d66) (q (ReplayFast.packedGroup 6 0xdc05f87570ebe1abc3ad86b1008e00f402f840b0012213449e826706b210141da80052052080437b86730e4a100429e92e701c6477c02081ed0de6091445483db233106968f3927706ea450a05fc05f008e002416980bf0bde044e1338358817f00dc02f804705a621340358009017e3fb43fa836923ca10141da800523d61cfc385870f0dce1b7c8f8893d02a235dc7f3829707b502fe16987ad06d60db47f6912c80bf00dc023805f017e10f40894191871a421a0b4c88d032206841678fb720fe4274850835702d10686864836d2159064616682db25320db495f40bf80be00dc205804700ba02fc2e394f70eb6069209ec13d204600e40b8926924ce3ffc914862308be06ea0b8c2e708aa4a44917900705f606d209ed087212642447da907d211e423417d81688227102c05fd2ad0039017e9ef825510163fb40aa4037817e00dc025803fa9ee33b43b14037807e00dc004805f017e0644089813d0dca06840f188a8827b054c8ba4113808e00fc01b91e50012017c05f8191003a029435886a5121e03140d08fe90226135427e84fb09ea1b640a98147289a103487391ff07b2187422f813d03cd044e01b803f00be02fc0c88009003a06847f4804723ca47ec05286b10d4a243c06286e5037e01d48ba822d028a213449e90e7036e05c43678d7704c63b542428d871b1a36240898d8a82e335646a98d5109b212146aa844102e106de178830917a6073a0d0c14f22e900de01f805f008e002405f8191003a243c09181a1006e053c0a88143081a1b94872826f039e0a3417e81b6806f0684023805f017e0074487803f02463f9c01b81b505fa43940a29172836b0a5c0fc403780be011c00480bf0322007448781a1007e3f9c14b80a50d6206d40e78037040a1b940b8826f17a6121400286f303ca47aa102c6a5018a002426a84fd09f613d436c8153081a0f640f341a1808e017c05f80090322007448780a50d6200fc0da8123059606847f5829703fa073c102820b82a645e2102c0370dca09bc5e98171000a1bcc90a848503cb363c0f28d7283fb0a5c17981f9a6c608ca0d0c90f0246053c0a88143081a1b940d090e902c6073c42981b7a6c609b20dac44d289a06d4165921708b6117c90c81511fd506d68f6845b08be1dfc0a88fe6807f011c02f80bf003a0294358890f036a0b74164803f089a513493d845b08be1dfc0a89000807f002402f80bf032200740da82c905ba011c48780a5007e13ec37281b7010a00dc137840d029e05c424241b78526187c091872711624cbc13690f30286400401981ba807f017c0238009017e064400e890f036a0a4c16482dd0c3e02943588123289a49ec01f81b70dca07e404281bb0e4e40044588143265e09b487941f99ae609bc5e980050de649e46c781e587d6331a0dbc153232d06d602f8047001202fc0c8801d121e187c05286b10d4a031409181b5036e06ac01981e509aa13f427d84f50db2054ca26840d07b207e422f81bb03cd07e695082d124c5079e6c68d89171e361c6b9848f0b72067c256886310560e2c9ad871726be363a0f2c0470012017c05f8191003a06dc0d58033121e06d430f80a50d62048c37281bf037602140f1c65b09f209fa0dfc44d08c2117ca2692b68377016c32392de836f0024023890f036a0294358814f02a2050c20686e502c602148c9861f05a243e4079813d089a116ca2692a0836b0a2414a80850356053c0a88b23081a0c9437241aba0120b447ff4191803a02fc426805f127a002402e82630b8e011c00681910ece4e9c7f685071d324b9c071801300820d74156865b0dca05fc4ab41a1a1d247ec17b91e883231d2c1ad8fed003a0d8c3a980a4817f011c05f86ac82f31d4c9db86df0cb2195c30d40bf808e01840bc863d26ce011400b840f0472017c35780bf02be017414c86d904c6221c30a853f0a82198205fc05f02f218f49b38011008a1abc05f87590ea6103c009822303da06420ccd283060a43ca05fc5a1093213d437280bf02b106462f4858700b905e69ef876322ba05e20c2c035046905e620781559146017205ac4170169036606c8342821f355c0898d5280bf017c153840e81d73ee485c87032101017e023805f0d5901d63bf82cb2401017e03a941701d61abc36b80f500be017433b8263127a1852079d27d05924a8a02fc047003a03ac36b800900be042c1118145029e21bc20483311c32043c0799233253e40241438616821f47ec8ee8feb02f2485202fc07501d61b5c00e80470012048c0878155044605140a7886f08120cc470c81cf00be0b2c8f58fe702f30a2c30b405fa3ca47f41dc805e82ab03ac36b801d021e011c0aa410f808e002416882dd232605140a7886f08120cc470c810e82c3195415192c702b905568ba82cb22e5042e8bc9197059246a207ac415082e132c03b40eb808e02c203ac0470dba01d49bf80b1803a029658c80a501620b2c17291f28163481416c91e4814b2c64a9782eb20dd01d636e804700c303f400e404787fa102c023800900c203ac03a933d0dbe14dc0bb407580ea011c1fe840b0ec600240bf8275091a1b8a03ac3fd0816505c03080eb008e1d8c04c81771bbe0c3c27d85490a96180421840478d5e0b0405283af008e102c20280b11d6d011e05280990d5e1ac411e90290012011c07a80750ce6) (ReplayFast.packedGroup 6 0x17e63a8e791d2633fc2b084a4809b10f44878e99009a1b9402386570cb2021c2aa81c706c50136062843d0d4a135436c8147009a071c03983630e7235b2026c247042601d420140038056002400d83ad045210f435786b107620e94206803d0eb21d4c00186030c0a181c38a8401009a017c5ee82c71d3210cc6fe405f831615cc28386070c0a02840af81570db2017c0c68103058254ac3c9405f8ae64bcc7fc947b03b6003c00886610352281a026c5730161000e01587530eb2002400d83ad045210f435786b1076200f402680030db201c42e9805f0e2a15cc050815f0163074438340a18ae6141c2f5405f80060024114803d003600ac35886af075a10f43ac804d0db201c4367840d074a1844307805f0805021e6b58d6309c63592023c77f008e0b440794071874a0ec40508229081a1b5445f831f02ba007404381d10396076474c844b0e0e4e542aa400380561d4c3ac800900360eb421e86af0d620e9437284f500ee000c11e8433058a15d430a80190182142c13f8a270b65000e372800900360e9401586af0d6201c43ac86f9075a10f4352803d076e02c41d883a5075a08a40d6827b008608a40d487f909ea135406281511152000c07190bf00e502c6372804d0012006c1d2802b075a08a421e840d080601d4963827f001e0064043948681573a04762940f1d51025e04b87871cf63afca078ea4812f346c7518ee51cf2162c75e407380e636346c984791b3501ce4ab807280eb0cbc0a3814b0f550136065802b0d5e05d4004801b0a5a3cd4114840d0baa1ac43ac803d009a4d7c2a085530a8e153c9e684c7004612640f68776809b0ec41d28229081a02ac03a81d103b20134383939480eb08a436c815d02be3ae4a1140739ac635a46b28d670dfa35b2023c075243100ae004801b07620e941d68229081a1d8c01586e70dbe13d40b18077008e01cc2cb85990b8e249404b80ab009a055c19486d51e6a3e0475c80fd268247da055c77b01431bb4399409780361d8c00483b100e6171c49283ad238a007400380a480e70024114801b081a0e941d8802b0dce13d403b80470dbe1d8c1d6876721c216a42d1874b0e9a1b543998329009a055c8e2802b0dbe0024114801b081a1b9c27a87670e9a0e941d88077008e438436a831f016101360ec8096808f1b7c3b185f90c06181c36486c50e2a171c2b98767080606a40bc402b80361d8c00483b1075a08a4206803d282e4f2c34480d30ca6171c2b982b70ece186c0e381cb25e61484026801d02ae1884169401b803a0024114801b075a231c0e883b10056011c00180b70061011e0ab846905a500ae00e80090452006c8ae86af0eb600f43ab84eb0c9a0b1400185a6803700241d2801b0d5e1d6c004802b000e044c023801c80cb4d444544047875a08a421e806b00e60eb421e8229034a011c164914f06ea4a72023c43d22ed00ae00d86af0eb6002401e875709d60eb421e83b7003a01ac0158405000a011c1d883ad045201940d685a708d2056c27a8073102e121c61689d71af254846684073830e44541b5912a80cb0b041ed8538808f00241d6801b087a0074035875b0056090c03280471e7a3db41b68f7a80cb3dbc79f836d1ef9011e00e8009075a08a400d843d005b1abc3ab875f0f2a169a015c01d003600241d68229087a18242d3401b80120eb4114802b0dbe006c3b781eb08f9006e039802b0dbe011c00483ad080a001400d8255028e054427c8d0b115200b407482c6805b0cac032401b801208a401586df00e6101400283ad0246006c0ab81f1003a01ac16993df07524d049988121005a0bc40b4813d0322224c0b8902324ba49a40559140803702349a0801a80e70e94004402b80120e940048229075a011c36d803d005601cc20283b104ee11a43e082a302ad01ce1d68007076209da015c00904520eb412b803d003a02d403580470db613d403b83b105a617bc49e8267028e05447fc87bf080a03a419889b91c320284039820706da1eb43aa875d0c5e4b9c344802b01a615cc4b440b58c12044c169404780120eb401e82290dce1b8c15d837904ae0ec434485fd0c5e0e941ad80470039017e1149421035a1b52023c06b0bde02ec3d6403d8c7e0026004801c806f132423b4009806e017c02383c9007a00dc05a80090ebe053402e4009801200dc05a811300d6017c02387ad0bde0dac1b68fed040d02d601b805f0816011c0a040a186d21fd418382c90f4d00f601b805f008e002401e875b0eaa1d7416980b5080a0ed400280e90e7e1c2c38786e70dbe24f40a88d7717a6019645483da807b00dc02f8047001200f40c985c71f8e3fb40c985c726560b4c3ab80b5076a014635887c5205201449eb9484807b017c01e8047079200da01ec065007a00dc035805f0816011c0048123109a044c49e8267080a0ed400280a10d621abc3af875720521da43a184010a7614f497380e323be01040f686f3048a22a41ed8d47206e205c7ea81fd235502863d685ef01761b7a032c03700d6017c2058047001201944268113076a19ec33980a1127a4eda050c6730cf61cf44268769127a23ac30a82010b361eb42f780bb0d450196169875f0eae1b7405a815f02b60ed439e806527ae19cc050801500260d64100403d806e017c023840b007a169a05ac077016a174c0848376807b))))) (q (q (q (ReplayFast.packedGroup 6 0x34d41e6816f1182017410b8e390672362a079c071044a13042e28227067a032e03e805d01c2028c7d840ad80e2171401e93a30012130406780ad17ca2e045f684e501f22fec27880f3283d02b601e80090982033c03893a30142032c0568d111d923aec2ef84e500fa3b3c0818e3101da04246d4410389e21784a72857d000102b6065803d001213040678071274617140568d251a3213c4a0f84e501e7102c00e80e101e502b60388009019602b426093a3007a17040818ee3289e1f941a580b10039040e0388009019602b40ce84c1007a033c9d184e500fa044c45b80710bb23be43c58e4b09e223ec448810282274d2c07681098fd21ef409c410385e21b3c00083831e0a4312056c4c1007a033c9a781750bbe3e247568e41023a3bdc00e80e11f9a03b41e980ad2069032e0048071274600f406580f91a21032e01e80090982028406585c100ba332c67d83d10a2903f611383f5022a1d4207cc4c10bea01742f340cb8faa1c72055c5cd044e123c05588450ee61adc3d140ab89b6140a050c1df03c2344204bc3d5003901c601e8071012e32c45b8800909820e9c64084290b05025e038803d0142025c5f2800909825104450865f1cd2108c1d38e9a812f0284038803d03c202ac0658f35001213041d38bd71796025c1e886e881e70f4c85940cb807a2e040658c070e8e0e9c5eb837b1795032e5c0946b269e05d43598bd7177251643f486d320261b2c5fd40ab814200f400484c109ce093c00e40a180e2300c76580f30196300a04cc59b0b5a1d92038c03d0abe02640388ecb1d9a1e1c7678009269e3cd40ba84c11d3634441ff8e308133157c01e8cb10f3e32d49a78f3502ea00246408c1f18be0ffc26040718abe00f404c80f901423cd400283d900e202ac5eb40718892067425284e700e103e604c8c031d5e3a340bd936104423bfc79a8d28817f0e24a65844e813307842af803d017e4d3c04c82b9001205eca7d84c0817f078401e85c1180600242608e8d07a2145405f40e39f9a3a32065cd2901c6032a079c3a71e6a3abc77f93611d19038e9a78eaf06be3a32065ceff1d1a4d841d38eae817f01746cd40bb876232ca05ac2d5016a516460540b59d62516469540b183c210ba055cbcb180a3cd47e68b808143176404c82b90e6e1a54605409987ca301a04bcc07273e2f2a046c3b10f0e3b32043c3b11d9a1e1c79a8ece80eb134c03b405f879a102c0fa81dd100501360668104807b013401e8eeb038601d4026803d1dd6070c650805f1d82013477793611cf9021606683d503ed01360268ec080eb0ec45f9404da69e3a9c01e8eeb009a2fcc65086951cf90136026807180061302026c04d1e6a34740ba8e3b01da4d3c75384f31cf901361d88eec807b013468e800309824e8c76b83b717e601c401e8eef076e2fcc0268d1d000613049d18ed71942067427885e10a7e17b40ef941d1b52039c8168e3a80e317dc773405f874e3a9a026c3b7044a089c2608bf31cfa064c650817b1bea0384023c0cd207500f679a8d1d1d823e24776934f1d4e3f3473e402b80964ffa00dc3910ec5000e0048229007a006c1d683b100561ac421e80030dba4f2c34486030ca601340af80f9086601d400e8e9900be011c1b181c703a617c430d88d70381011e00d8009045200ac00186dd009a057c2198075007a0ec41d686b1087a007402386d727964d7c1d283b7062a021403880aa810b006c00483a5075a08a4001802b0dba0584026815f086600741db83b10dae00f435893cb26be0c540428689087a3a6402f80f9011a05cc043408d8b8e021e133842b22fa0e12042c085050a0a1c0d54075801208a401580030dba01340af83b1075a00f435886890c060e94133835c80bf1ac43ac87530142034a026c0030012006c1d883ad007a00ac35886890ca6180c9e5808d03a2072c0ec85f10c364bcc0e04003803a0134001802b0012006c1d68229087a1abc20683d907620e9401e83b711d254ac11e80990f320b1405e815b02ae13540e8821d00ca1ce402f860906c5017e02f885880cb019403a82dd05be42ea03ac9392555019690f920905c641ea026c0030056002400d83ad087a0e9402685c704ce10ac032835906c501ce8978373241101961338009074a0d6403240719cf2138c749406580560134133884d127a167c00d8009075a08a421e840d08660e9400e890f00061abc35883d9076200f41db8073062a019403840739012208a032c229035a06a43fc821316620192038c85900e219947408e9309c6017a026c01b005600241d68229087a103421983a5003a243c01e86b1289a031400186a507b20ec41db87650b621d243a5835b02e601342a181d303b20d8c49e884d10b2100404384d5028e084c02f873900ea01ca02fccff0346017a043c6e5008e058c4548086809b006c00187650e961d242d88009045210340158433075a10f41d2801d1d321ac41d8804d039605440a1821323821b9449e8d770805013600d80030eca1d2400483a50452103402684f50a5205740848402809b006c00187650e9600ac03b804d127a4e9a026c009000600f401586b1289a05cc00d83a504521d943a5835b0e9216c42d483ad087a1034219801d121e3a641ec83b1076e01344548163048e1b940cd81c7035213541b1805f00eb1994038c0971ced) (ReplayFast.packedGroup 6 0x44143e4924c83e343ec39241e783ce43cc17990ea83cf0bdc18c41d9826e04c485941c983e240640978fc483871bd41ae41398d3a196c09c417f82da40220b0c4a7213101260bf804902c24a9c954868b0dc61b7c34281d9254218cc39f916300564aac8a881e7213106b660981ad1551058636f86e300924a9c0bf816103b24a840159099094e070c65184fd09ee072c6ef9008838725dc65282390f0e329c9af82650ec61ca4a73416182fe0a9c36f40f38b8a249a024c0490dbd020e0178082817742e417f9080809301240bf816d0ec50126001817f04224cfc10880bb089a082c030821700920584079817f0c6608e437184f709da2ae403b83c082c307dc0b04049824e04c42f990b9216e4164840868b05fe1c0c32584091002012485740bb81e602ea0b0c1c3154902ee0bf86330422458c9a4820b00c208e434493cb0dc6180c30286530caa058405d81c909fd02ee27880bb0432070c7dc901d202e129c5a28b470f0e2d220e1c28b2102494c92684a7156505869a48161096213fc2e88f1529ce070c7dc901d203e405c7e790210d16079e25380390a22101a0b0c1e71f72407480f8213202e3fdc345862302c222641d9421995c22b8c3c38ade842f3ee480e901f0426405c0ae868b094e188c35541c99e2a12ba0e1c1311e5242c482c9043217607240e140bb87821df405d831d037d0846153817e80173ee409a800a83cf04c485c90b703ce4202093c2111f72049c7e2421399a63ee2108c12b026240d2105c6df02fe012c15390fb0ec5081e14b828b24a101be32a874100dd02be800901d015e3f120ccc19905f20bdc8864201a4fe406c96b833f221107e610081f8840b0754206420183aa0dc20ffc1ff1fd60a5c90d41ff85260a4480d41fd8e760a441428ff683f307548bc41f7862e15e2072d24d01ca492a03ac41500e905fe193817f0dc507d624f92a083e304dc095910680931dcc02441e78d16074a0f2c1e523b905fe0bf820b01c105fe0bf801d05c203840a991c282ff05fc8d441e5a4660b8492940e58462039418141e38c7a12d20edc639047212720ecc4732691074e38192f502c1074662d8c9f01ee30720e7caa516be01f4617406f8e7a01ba0e5cab3186201fc64941c7894604cc55941c38a22179a05dc6cb017507062e290e0837f1a7c7c041b7952603dc54d41b5954a2d7c61985f7185d06b607680ef18b906ae653841b193906960688ca6833740ec82e851120cd06461dd8eb6831b0b7c8bc418b8ae600220c3c40b0f2105e61fa8115844e103203cc3f5287a045403c4171a01205be09290f881fb033407e413d8b7e04f2073c17d01cd05a6213858082c715b42e1896901ba1b8425d41618c961aea069c5f901a503fe20a80fe82bb129c21041578e421da20a6c5bf0b09052e30f897082874f7c1a740ff8bfe183c07f4141882a105c03a413d8b8200f209cc31b0da901463e284130a461c442e38fc700a2145a090c4cd00ed039e2df80e68227167c7894107819a4262081c6dd064d03fe25a8417297601da07ec0d5168903e6341857b27ae1224372870b0cb2126a079c73f0ec5039e1eb8a0e81c70af469040cf8d0e48c2065d443058502ee3bc877c816b43e4788925e816733045698d651ace02ae26d80ca8143010404f80dc811b105c35f407185821a9a004c009076201c4004808d183e0edc79a80fe811b01c40048c8b017601c400483b71962000c260803d0b72158c3c38cdd01e5021e86d80ed03fd01c60048071011a0edc0438eca811b00241d8803d0006130404684e7001201c41d280cf1e6a0edc0f085c105720f440fb834b113e176c29785631e024d34758408d801201c41d2803d1e6a0edc77f8eaf07be1d1c2e681e1043e06a42e0805d1b363a341e8934d06924b042998261107a16540598e47091e02ac10c4071807a002405083b700e2344476580b5011a3b3a05ac0030982139c2e0934f000a05d474d83d91c62068c22980ed0da242a476694071d9101c605080b5001201c401e8003098200241db8d2909ce17042b185db113e0d2c7d583d119f502d601e800901c6039c1d283b70762000c26080a1016a1f941a58fab07a20ae2073c3a5076e000c26080a11d5e3bfc25b83d11d19038e00480030982028401e934f000a05d407183d907621704273845301ce068c85484a50ac615845408a831dee092477040e79d6238942b18cdc81c74d3c00483b71d5e0ec40718efc8157045477a4071876234aa004c0ab00e200241139455192e3cec65a803d19161d1c0738c5f07c61e44aa98cb306aa32a2073c0ab191601c4004822728aa325c79d8cb516e200f41fa80fd0ea232a4922805d01ce041c2478c35098250a4438885f0fd6496465983a7190234f4638871f0c8900260558c8b0156307c00484c1007a01c49d18c9709ca2dc403e80f918be4d2c07687e90f7a04e40688c4a81f302ac60f8009098200f403893a3192e13945b8807d0bee040c65440f398be05d465a40cb819e170424787090acd02b63dc8138815701c401e85c5015a089c19e82250982033c0558be501963aea055c03d00e202b411284c1019e02ac038822509821714113833d00ba00740708b930bce028c19d8fb68157078401e8071015a089426080cf0b8a089ca0f833d1e7617040798edb1dc61d1c05587d71f56)) (q (ReplayFast.packedGroup 6 0x16c32d83270d4e0c6c01783a3008100be18d802e80b7006c36f805b053a103a02dc6e30dbe006c19386a701e6054c0fb840c80b30c4c94f40419e0e0a0201cc65b006b5004a5240338e5e14aa017c65b1e0e09f200dc16d00660c9c152801b02da00cc0bc925324664204173832700c20a0c7fb813100ba0d1440a88130f521ecc01790eb0dbe0c8401a402f805e04c417380a900b21134067403382da00cc020805b0dce054415280f68067006c929923302da0a0c7fb8033055a1b9c01c814721d602540d8403980964ed4916833f288e43aa019c01b02da0a9c7fb92330506477401981e5024604ac09b83ad21d6462c927822f069a083436d8038819f129c9a4924c8073039492a40358b8e06fc3b3401b8072018406786df1e1a033c01c8327003605b4152803481af2c2c5848787161900d614180af01ae4f7c01a40d7a54e4024952909902de18640179349089a06ea067c03902fd02be0938160807305b401c80af02a20aac37340af82da00e4152817080b70aac0b6403982da0a0c01c86e7055a02540708123019e051c9a480fb02de0d0c100881510221e5c9a38233015d00e60b682a70006092435380b700ba03742e38017020100d601a818504160d1401c881510261ea43d9819500b6117c96b80d72211065680d81951f89061610982e701aa4b5c88592d305fa167201ad0b5216e3ee401a90b0817702ec9b18fb90e0642e20bfc16d02f30a9c19340fb83ce03ea0b8d0c70d4d05be9539009254a4a8401ac61908be00d40dd416d8006058e20780f2806748cc92981e5006647720a5c00301e503de13486a6806700cc31240f381c20c9a078c631051a0a2c80d408383fa03dc8fd405b80b6020a045c253268217eca6b407180e2022a050cadb1b0e01f45c8408b88c2405a038c45b08ba406a029d0b921020c2c845404984f209ec00c8eb28057134c18684fe8037006c2e287670e961d243b180f300924e8c02986e709fa13c403881e326924a8407092a7213201842538f0d005501c695286a7064e47ec038822102720c8431d82f1014248cc87c92a12012117c0a54053809203cc00d85c50ece1d2c95382490db6505c34c92a3082607d44bb402b993e316c55980f121f1006e04582490092058c04580f3254e09240248763000605b4122869d00e200ac8e290fb267e426400b80452542006c80484a700a6072a0b6c3af0115058e36486cf0d8601dc00d415d830a402207bc2872011022e0798049011603dc0ae86cd0ec6000c55c824521f64714190804502c305c484c415d81ee022c024815d0d821d8c12294d721f5057607b808b01e60124114876302ba018434e81610daa04e43279233254a0a3c0bf4161811603dc0ae806101e6426495381ab2546128c67c415da38a1d8a07bc08b01e60124353832723f602dc0b186cd063608a49198003050e3504804408b809205b40bc80f3254e0924024808b0d9601dc0018f3504ca04748c490f9254206b40e88161054e1b9c0ae829901ed0576484815d053203ea0aec04b288d022e0bc80f3254e01240018ab904224264030869d038e1b9c0d586d50c824a9430c828309fe113433588b31096057495088c508e24024045816e8357012434e87630c7a03cc95382490d8e13b410e93490b8e4a8400484a7035632943c38ca2838f012400180f3254e1b6c15492a3038e4022108c00301c105e602486a702c601743b18713048d058e038804881ef24240a380fa81e703dc07987630e221c3c2e287670e960124108805d048a43ec008830081e703dc2e287670e9603cc3b180490dce4e8c27e84f102c60edc11881e302f2085c0da423181ee4e8c0b180490ec617143b3874b00e24d245a58f1529cd058e07b80f30dce13c427e93a30b8a1d9c3a587490ec60124110863d076e08c403081630e2908c62e287670e961d8c0f1930884431a9c1938139016e350415640f784420914001876301ee1c4411082490e1e012438584b5001208d407986e709aa1be411b865b0d8e0ec427f805303e230dc61593d116bd08861d780f7809203dc3668221081e01c2110c0f70e92219a07bc04900062ae407b816d04520cec00e416d8ec60924118871300b903de07b800301c2018207bc00315720124038876302da03da10ec767276e009416140f3800609240799417009212d43a587670b8a1d8c38586cd1572088410e8228849308e411e86a6843b087410b4221809203cca0b8221048f08f4118c4b50393098c02e402b8c9e00ac9ff8061002e08da079c00301e503de7868909024d03ce024864f0db603cc3608f35269e1b2c29a8071023a08e400d8ddf03922aec5548ab515562a8c5578aad01ee13ca079d4170092193c0798231046a08dc122c40f0d4d08de11e869d003508d64af890306720272118c68927462ae4114833918c6201c63242299872089650f8c3a81e7505c024864f0d0a088411e8225120603cc55c42258db601c415489090015088615386a680e31a9c34e8070836b06d4607421d8db600ac6ef800a842f1a9c193831b016e35040fe400b83b2002a108c6a7064e02dc18041f183e20a14146921a83e34774149925083c708e40f141b1867e48b2029c57b03e2014c2bd9433008a07c2045c69d06421dac10886d50362022c2eb8657088a4622105c20b25a1084619093568417) (q (ReplayFast.packedGroup 6 0x7249d3400f80060384022801b0056002c00783a704f1003e0078019007e071435640458006038400d800b00560a6447186ac8057000c070800b00060114015801b0d622ff43568317081a075408c402b842201140158099000602bc00d817500a20862022c00b0006006c35786b104e608ec022942f020d0116139823b053201743568263063605049d3402b8006038400d80030056011403886ad0d5e0392028c43d005d011610880af0132011437284d500561cd41788003001608ec00d843d056a007401784c115a623a41d88adf00a62a3c0c08f98808b00ac001800b0cb60c6c005801b074e09fc007801904b6037c356402b80160a7c00d800b0476000c04c8273008a1b940a086b10d5e014402d93b10a7e15ec31b802a808b002c1398271000608ec00d86d90636019c35893a70126011442486ac8133006c04c800b0006038436b862d0caa0504357823b274e142c00e93b7016a0fbc135843d06620e3c6fe84910eb21bda05ac62d1986003c00c82591d6e1ab204cc2a10015016e1c8809880a700bc02d80d900a500ce019935e81530224024405b82ba43e2029c61d0cde19a422f8643203d01169db835902ad010614c800b8016014c070400b8036010402286ad0152002a022c01b0c72016c0228259054a016e02d86ad0016010400d80a98d261e6202dc01b00821b64029800b0a6a1b2c36682390c720f0402d83f90239016e00d863900821b5c06786d901fa014c00586cd0d26016c56880cb01f5016e020801b0472002c36c853504ca0172029c00b00821b3400d805b00a602a474288a7029e0372054c00b0036010436686930152014c02d801b00e318e45fe405380b6002c02086cd003601c474288a700a601d60a280dc80a7002c02086cd003601c445380c50dae033c02d86d90a6a1b2c352805301f635646aa8265021d01c600d804100b6002c36c85350d961b340ac815f00e23c343564071847218e41e0820d1d72096202dc04100361b5c02d843b055a053c00d80410876002c36688a701b9016e005801b00821b6429a86d70d2601d402d82ad029201c202dc2390c720a9440f805b02bd01d6005801b00821b34349807501530b0435640758036010436c82a502b101c63568f0d02b5016e204881a80a708f407d89a68017006c00580750036010400e82112a561b5c02d800b0d62014c12388e280a7000c00d86b10db23c34033823d003a1a4c029902901760ec40e280a30d920e449eb4053843208a40668052801701c400d80410db210ec005863904721a4c001843d075e01749b38263001e004425a82c301ae03ec00b88e7023501c6020801b0dae0ab4067801d0db21a4c3588003042254ac47480fd047a241c10c8adb056a40a426080f922d22b6403892ce80eb18e403a409384724edc0ab93310756094a03ac04501ed019e20a84170241014e03390348083006c0298041047a02d49fd8025082e01d418e81c480cf426409790b28083010403380a9003610f4033c06700360074029805d075a08446fe85c70a0e1a5c16284910ea602e2033c04100b6006c00e80530d2e000c033809301cb0b1405dc3b103d1024e00d80030d2e1f0416080f101120fd45718ad315ae2b542c58abe80cf0104001821100ce016c10c801d0036014c34b82c503d208a406681d520b1019e020805b0432006c07880528083000c00d804100ce1a1421e40678036014c02086dd276a377c07e801d00ce0a0c05d80e51571019e21e801a80830104155806681130fbc160406780361b7407a804100a6049c1d8801b003a1a5c00190c7020237f408f823d025611bc23f867d0126022413180670aaa1bb40fc8009045208640668083039a4162095c003013f027c16241278006046634b81e9058904067b88f9b05be3ca2020c1010082000c00e801b0dba1a1407080fd01762a94085c0d515b5040600d862d00a61a5c11e86dd01ea040433b81078392185207ec0fd020e4a8c0ec9018820f04cc09a90088203006c02086dd0006086400e82110452033407ed09903b23ee2078c69708660b1405e80ae80a7006c0798053075e10f2067c0f1019e48ca07bc2a504b1033e07882071fed014e00d80f30472014c06780eb9e6a023405a40538006014a041d0432162144485d405380a6020c07980a980360174357803f110e005c29f85410cc2076a029c0830506038400d80f305521a1c36e800b2692007402980a9068620543cb8ab901d603960cb884f0f0e03f2054d00921324a8c25092a08107020c00d80f301ca038431c801d04b2014c0078011008a03dc10c8a1704520cb41fa80cd0232426425880a881ef03c49e380f7245902a685c908121163ee434881d28017002c804909902664a8a041c01b0dba03cc070801d1bbe014c080808301ae02a41964101843208a40058106815302a400e40e581f60cbc50b80d701073a1431c801d04b20cec02292332012426407881330dba4a8a029c08300a60b3407240bba13202ec84040f7859a48ca079c0030129039691682ff25050376085801c819f0fdc19640b5a79a4d7a054c40903ad025607086ac810748cc92f830b2551016e0f8923310a64a92020c08303fa48ca01ac199016900be0ff91fb20120a54952401b8006006c01782990036016c32d804100c20c6c01a4041805e4ed4122402f8036) (ReplayFast.packedGroup 6 0x1e40ef80090b76176407180e680e30f8405783cf00e1039e3c385d92a623b1c273808680a301443c38d01057a348a03cc033001200ac03c8cf3057a343a03cc009006601e42ec801d01c7033404bc0af07aa504a03cc04700660144004405f9c7e0af470f40518056038c67f40478762011c1d8800900a205f40734051806614341d780091a0a0e9c04b8bc6808f00240c18033024600ac2ec822f0326048c023403380121564019805f00f21d248a580f10006001459b8b1116420f6402840f1805601e43a48d43011a452c004803300be1564391947f0006245457f8b2116660d4426e8783165d01e60198079001200cc02f8003162203c458383b1153103c61d389ec80f3000c07d405f8056000c56340338012156402f8079000600cc9a7800507b203dc35c80f081ef2c74595818307a21252019c00303c200ac06c83d10a322d6c01988b5153e0e9407c407980be00242ac802b00062b0c35c8aca80bf0ec402f800900f24f74a35883f0d960f6400180f107a22c1c0db807081e3176407b407980be002400183a713da01e458380f080bf0ec4015805f0e92452c0018a8d15861a54562405f80560e9c0018a8d15862b349b08ac480a3068c37f8f2a809b0d2c0c1804c80573cd401585d901fa0ec4428805100bd03f601585d901ca01461d68003043e06a4202801d087e092c02880e1015103ee3f68b3681f32cac3c38b2c80a316c42cf900e80573cd407d802b01f205ec02885650006176400e83d5009a002c3ed834b0816197c44f87ef288203f41cd8ea90f0e3aaa07ec193008d03ee01580f902f61594001801d07aa03ec3f786950f9a0d2c33f810481f7176407c801d07aa002c205802b02f601440018b2d0f0e2cac1cd819301c2211c81d40f9800600ac0288079001a025e00e85d9015e394c6b084291cc901e62ec80f71621017e04b800a80a30e8c01585bb01f205ec2ec801d07aa002c02f834b113e4f9c20588030b6206cc1f8824b0ffa0e9c001900f01f60864270805100f2365c3c38d9880a308640d983f10496007450b833700a250ec88d40fb84864454a1d80a881f317641d3885101ef02bc00e40dd80762492057c06b015d036658f8787163901361ea804c80a3102c028402b9e6a03dc0158beb128a1e1c5f4839b056900ae07b80e7000616ec2ec83d1001600ac06e8aa10736036206ec5d907a2002c00185bb0e8e1e1c00e839b153e03745ed80b11fde4b02015c0030b7600ac55083a701b330342b1801d01620d2c44f937917f100ae0d983f10bb2039c1e8800b01ee000c2dd8787074e0fcc4aa8a9f0b8e102c00e824b01621f5c1a58835113e03642748bbd17e200ac2b78969031202a207bc0e70006002407b8a99057a2f8207bc0e70012060c0c980030bb207841e8800b01ee102c28c8047153d03de2ec80e707a2002c00481830326000c20583a7008e03c655088b5152d039e2ec8bc301ce2e74035800a81d70f5400540e787a20f4c5ce40e5815e007206ecc0d07be2f6a037c2a100dd03663a3919c80730c6c01c40d78c2603fa067c03510f9032e01a90f4818f0e341ab40bb8c5e10c205ad52b1d6e05da057c3d3001501e636780788153169c75b816a8133456495c8511257d024e11e94eb11b101d613982ac80e3077c55b8251073900d63b6803480d31c6c0b3405b83be039a01ac187006901669f78008808f0384023801c80a3033419b9054807b02c41289498806b000c01a803d0fa2130201ec03d006a2d1c02883cd0b8a0edc205833d166e007454f8059167d00f62e2935500a20edc205940d0326002400e806b262e155c01a80e100b6035412f803d03c22a6202dc051079a0074035840b281a00240c186ff2646220c414837d006a017456d405983c2106c0be814d261607ea028c03500a2000c55d4051806a0edc205940d0326232420580c7281a002437f940509aa4c5c2ab85c5067a00741db83cd156603845458ab1007a060423d941f05da130c55a40358fa200d2022cef317ee3484762841d1d0100d61db8035008a002409181930816038400e806b109e060c81d4045876e329409185c50816501406380e1189e00245ba8193067a213c0c08c9b00fa106c7d78475208d00d61db8123079a00d42e2840b262e50140c980e1003a002419e855709aa01ac06885bd0dfe00f40229323037221fc2c881e110d20e5c255404596d6106ca489554807b01ac37f83cd030211ec82682410eb63ff201ac3cd007a00d401e81230b8a031c205801d03260cf437f8b6d194e324c0c085cd0e3201f49f1819f033a31f460e88030b620e8c618900f0146090c7e54041898a1dcc9d54035803a1f4c035403395762d6c56586fb166d00ae0d78164803704bc09a8fac801f04cc819400b8006038400d800b001e00ac287843d0d5900ae005800f003601040158505012900ae00780410036002c28280750d59003e005800f0056000c0228b250bf22ff4591806901c21ab444d83a50135003e028801b001e00ac001800b0066229c7428f0714da09f413c802f0cb64d3c01a8a168067014400d801d0d5e003c0158003001602bc02d80330432035c19a803521f24aa4054805880b700e421e952a80a3000c07080af0036003c0158003001608ec02880eb01ae238c01a40539bfa00ea028c01b001608ec32d86d900ce)))) (q (q (ReplayFast.packedGroup 6 0x3140bb862d076e000c9d180a31fd21b749f79201085a172c8ff40678086004c03391fb003a020c121801d00061fdc55580d118d9020e00180670026007400583b70b8a1f8c051900900df073c06a80a080cf007416f8013018a010c0808d7d00160edc001808300ce0e9c0358feb005e0a2c03791dc8107004c00e800b0006020c066810a810717141db801d05be010c0098aa502623fac3f180a280ef000c1db806a80cf0074009800b00060edc16f806700d74e8c05140678b8a010c0098feb005e0a2ca0b91dd0fc64a32031c063212e0b2c844406385c60b5c92e404d9d6e018a023c009007b029c01e82e305ca430c86485112095010e009840e805b0e840168ffb01060b348a2851124f500f604c82ef0b5d00b602680ff0b5d004e20580430006004c205801d008e00f47a38f45042200b40b54047803a18241ac88490b4d00f6205801d00d6011c8d3836b06d246dc88d875b0079011e00e806b08160b8416f807700ce011c054406788161d5c3af821100ce007203bc40b003a00f43ab875f0422019e2d38f1d1e36124201ec01d042a50ec0b540138816010c00e934f002600d41d283a70079010e00e843d04aa07ac956402791c64c243b04013842200740358043267e10f41299341118e0ea40f588a30bfa004c00487b1004e026403b806703420db416688928087102c021801d02d6064406dc3f511c5010e205804281af000c10c40a98816449a053cffb01060b9c8b292d30a224b62045c08b003d005e00b93b0814b005c814409d802e0fea04dc0170781025e00b93a6812b005c1324091802e19f2046c0170c2901c60388c7680e701cc8fd4027811a224c01385111129023616782db0b5d015695683a9053201746768013002254944e6941100aa1d7444381ed0bd101de94c90ad059a49d2033c88d2299011e1b491bc806300742058030806f102c0b54029806a2172013d023211d008e11e82390d59005600e823d047208fc00a8211006d00560148405000a007401a823d0472025c00a8077078624f429c4015804602340148405000a007401a8027002a0cec0338095031e011c001891c808f024c048896d0a46011a033c01d0422019a04bc0230052102c11e823922e502561d283b1147e024652387871485008e0468029003a01ac11e836b00461d6c49e95288047007411e8239002a008c04a408d8052101400e806b006a08f411c8015004602441b5808d24da1d6c04ac2d30006036a048c23d047208ec11f91fd012247645298381012628ca046c405000a00740358035047a08e4121836b00ee0f0c074875b256901de5298a5b13561e1c1d78a5680cf08f411c823b047e14e401b838123b2475c16690688053007411e8239002a008c00180df2a5500960778109073d007e21e93410096018200bc01f000650bc00e80170bfe00949b380a4804b019c2e380770ba6104c00b84170a121d6c19181730f4a149a00fc003285e005c0148025003e3a7c04a406780ce3cd404640678136019c078809713061e1c4c0409781360024001801d0066029c0338a85003a025c52a409b80ee1714aa9822700ee13c407a86cf26aa12fa046c1750119019e0018025003a0ec403b860b00ce1b3c06b80f509e208bc16281d680cf005c01280db00ee105c30584150586019c25f811701f6134a033c60b004a0b0c00b80db00ce025430580250586005c2ff9367075e02741d88077002e181400f809b04fa3fcc08284ed0dba02a2082c01f0c0a09f400b83b1013603d479c86d7015322a40de40678c160094161801701b600742ff80a901f6019c10683af04b2169a07dc6d9012902a600b802501b6007403b85d3082e14242ff8141041e0ebc12c80a506460b4a052c0250169025600e80170bfe4d9c1694093874a4d3c00e85d9012a0fbc00183a3074e024c117840d007a07ac21e80fa807b000c117803d01c205aa01ec06b000608bc3ad86b1042202a400886e101724d0c004803d048645f2049c0950746000c1f7801d0366035c052840b081e037410886ad1d6e00640088021012503760708176814b06cc1f7824b01ba08440544095814a0254205801d020a0974018410588161a3407dc3a301f503761f888030ffa16c41d1900e814b0254205801d11c6000c0eb4095803a000c1d183a7081e02944718094814b0f9c3b180a50fb233ac4e6930901ba0b02052ce75014903fe165903f0a22423a026c2e305ae45042889262807b013401e40fda0aa416416e904e81f7095495640f983be0824aa4407f80fe2f1207bcabf154a4d7454740f1930a00cc54340e780662aaa071cc7700563a52057cabb00562d5a043cabd00662d6203cc13f09dd01c663383eb1829017e6488805191d014601a83f1022901360048225006633346b59397172901166cf802b187100f66cf8c39006700f43c3801d009a05d401980090bb2038c02f8044807b00740268175008e00cc0048045057a00f47794045809a05d402385d9015e214201ec0090066011c026817500a200ac2dd8ec507a600f402283a51d5101460158050809b013400e405f857a3b1a026c07903be00cc00485bb0bb2033402f80e301ce00141ec807101da021c10184e70fca013473240719c5e0af4709405f8066033403c81df008e00242dd85d900be03b4043807109ce3b12073c033019a) (q (ReplayFast.packedGroup 6 0x95400885fb058a1c12003c01b02460384027800588120014026801b02461434003840d045600341da80e10aee0c9c9ef83a9002b231c02340078a1a103400380050a1a0134206822b001a147a003c6a5000a013400e801b02461434115822701c2001c007800d087a4e8c024854503e601c400e801b0246033403d80b2800f14340068062800b001428680f3000a1434006801e800b001400680150a1a001c9ef83a904aa231c01e4007800a143400b8326800b00541d8800d000e00640028314800f003421e86970812001c0274019801a10f400a850d003200e436b82051151013e00e850d0101006600d801d001a10f434b8015009a143400382c11d6e006405e804b081a002c33681d5006700cc474403d803a00f40c58046802b003400a4033867600cc83682951f6d00ce17490e7024a3fa200ac01d0036048c2868043002a02dc75b80dc802b010c00d8123002a0074286822f0101005e033801a802b005c026801b0a1a0054027802b18ce23040198f3501c61e1c63a82b5075e00246158559017e0f72027c01d18e6143403b4017801a006c00b812301c21434045806311c60c9a00bc01b0246038410f85d7009a143400a83f500b6038c1da806300a2010c193869700921ac40278773002e1c2c3a98759096a3cc42484017864e1ac405281230226086c9eb854301461c9400b81030001018e00f86ac80a3143400e801b02460384086840f0169013600e850d009a024c0288082809b0e940318033011201a49a793a3009a006c076801d066e2d946368c7718d60fb4035404d80d2006c031803301da022400e8123019a03840269553023a40c2026c01b0246022400e80e100d203349d1934f00c600cc00e801b024600342a28409009a01ec6b740638112006c091850d07de0e8c20683a501c24e8c02480430a8a0c9c356807b0d4a018c0598c2a80f7007400d833b1f6e01ec03f4089803a1434049808398e601de00583d31cd501ae03e807680d3024c67e800d074a006c6608b7b00f6007467b80d10676048c070806b1f6d016e9ee87b48037000c00d8ac300b63e8c1138aab01c251542608b151626106c00e80d50a1a45a458883d32161016e00d8ac3163600ac555401b8a1a2c4400d80e51555006e00d934f161e068c2868015012a130458a8f892746177c0678b1d16262c5c37c80688037020c58d83b700b61ed40418b1b076e2a5458a8b1f00b62c3c1f5801d0a1a005415a8aab001204f406a801a810f023c19340838a1a005406c82b501cd016e58f805b01262c6a02dcaab003a016c1e98b1080b700740708b1501aa0edc0ef8a9527462c4c2b4819d0a1a016c9438f2700121f5c1d39203163a2c5c38c887280f31d9403c8762806700cc0018afa80670074019806782460382019cc531c2e034428680331c3a384c1e98067176208ac82c40678066387470983d31c2e1704068850d016241643eb8227265233a4a2c95491c224d3c03340338a1a005404182b50066314a041c50d002a1edc7108c53012a00ca03cc74b012d01de272807880e7346c26b8d2680df1954778401b82fa03e2007c06309e215740d3853f0bc10006007800100de006c7e1406389e21b3c03b8072801f018c0074081810203f4171818c810303f48d482e922e901de05e86cf09e23adc371407389a2133c29f94de80ab1d6c405840b00a9006e3e1801a80df04bc0948fb680c704b4031400fa1fa04dc007406787c221e2031c7c321fa049484f403f807e007202bc0350e221f144708770809f0074006804303e5013619b83ed2135012e3e0832c808f00742928046807f017400683a32662050c005804f00ae00fc2e38011009a012c031836522820b5c8204057aa4a45743b1404f8286002c16582e3007e171c008804b009e01340318365207d012602b8049003a019c17482e30026010c062952b02ee1a5c3cc8081000601cc9d1807700de3fa2040c057009200740218013018a54ac0bb86970f320edc039c229019a035a02bc04900ce03140218013003a0ec402b85230dc202d202bc01d05d20b8c0048193225e07bc1de8b5e809301241d38057009203140098043003a05dc36b862d2a561a5c0448023016a238c3e080110042030432a809d0d12103400183a5274608ba02bc01d0026010c062952b02ee012403382e905c63da46be88e9074a02d405e90e700061b8402b81e9225e12447f481ef0ea604940398aaa80af03140bb875910ea0192024c043018a004c00e808311d2019c17482e32a5605dc34b8799010e1cd4048850500720124873920705e20c5c32191fd081a1dcc1d8878911fa23ec02b889107260e0c33384b9089a48049e98fe9024a02040018aa08123010c45483b1000600740098043018a07a405a4087803a010c041806705d20b8c04388a9076a07548ba40878006004c00e8043018a54ac0248317081a019c17182e90072481c8fe877302ee14148738087024a3fa40ea83b4810f0074062952b02ee1a5c3cc81971579020e00e806705d2010c1718013018a54ac0bb86970f32008c04180990006024436b8263240e45d420491fd0ee600740cb81a5010d026600e806705c6010c1748013018a05dc36e9201000654ac34b809923fe172c04f8fe88133004c021801d018a05dca95869702225212041c01d00ce0ba402182e30026) (ReplayFast.packedGroup 5 0x89c00e863501b608f404d80050eb6002c1e7805e803708f400e82b5075e0014004819327f203240c0836f16be20745454019997600ac7814017801a003c20580db0d2e08f4358804900ba098c04688e30d9209cc3e0400f801a007400c822d0002003c42783af0091003e00680190d2e08440078017045600d411e801d0f320ad40028193074e00249fc80c9081206040f98b7716ba0fac5b34017a746015c00b400f8032000400c8035001e009c00d400f8d2e1e640068019045608b435287532746003c2ba8021004a2dd455d8c23194a32b464d80ef09b6010403e80ac804b00740128acb168e2d3459f81df004614c2012c6f90ba200740128d271a42346c039848f0b8211e4256800910d600ec3f0800503ba0212012c1df00522fdc76c8ee900fa137c012402983be1be400e80ab17fe3b740ce935d0ad201f400480cb00470f5400240219df632ec5ad8ef3015634ca00dc5c5001a08ac01a87651d6e1d2c010806d0042003411580352a3e008a00cc00d08160064021800d000608bc09d805c80331a5c3cc800d000608bc108801d075a0ec400280eb157208a402482431039004600d801c801b00b434b82c50186030401780110d624d9c0108005001a006405c803d074a070c8df4019801a00140168697058a00bc00886b126ce08440048ea10c9a0d8c42d8029003a0064005400d800a00b434b82c501860304017803300221ac49b38211003a1d4c3ac800d007a19340248dfd019216cc005836f1e3d00f61088053003900ce00886b126ce084400e83ad00ba37f405c8753007500be3ad8013075a02e402e402d8006075c00e4027807e010a011c0050f620d8a00cd17d05d2066a000c0011192007407080190002503402e8035280a1d8c02186dd0037019439c88e880330004003800d806a232407086ad262e554c2e280350aea021c75b8753018217a2000c035045a08ac11380e100461024006800f00321be400383270d2e18d404d93a30036000436c802700ba098c0b488e300ea0232013c01d01c20c9c3528409009215140f9801f0ee6009c57181b51b3233440558d94804f23a4454802f0cca143c0198b40803f42e483c82dd214900069d18227045a003c070822b27de0164372805d1e1a04e40248545018e238c00080f6803708b407080350032001c19393a30dba4fbc06980ba803308b400e80e1001a102401a802300320c9c03286970e7223a436e86d70b8a009c03c806f009500660a1801780ba010a006c0350d5a018431c8007001a170c3f18770801b1ab400e800923120174463802c800f0ea40a1805c800b143400e8005000e003421e934104a6))) (q (ReplayFast.packedGroup 3 0x4c00180090019000602f800300020384004800680030004647400f801200d40e040078aee00d41d78327000e4cfc00a400d875e058a004c00d0816003c01f8008801f010c004c211001a002420586ac80130034205800f01b6008434b8799002e087c111822704220074008800900ba010c0f980650016006c00c86ff0009006600580af0032011419d877320da007c36b8039127623a2008c6b1001a102c00780db0d2e1e640108017044e08f4108801d04c60ad404688e3004e11ac02581f3003e19543b98011003100863ad80270eb6003c00e8017001a087c11182270422002c00d802101d60012010c00d001e) (q (ReplayFast.packedGroup 2 0x952006c0090062001e00e80090026102c1d6805d0b8e0844003876128221b84990816a800f084402a80368007001c0a18002800f001c001805d04a5001e01a80030c7a4e12001c009006a052a000c003155e003462b8007191e00040078c8d0ac6024c63c8f3518320ffc644400d800e05d40004007875e) (ReplayFast.packedGroup 1 0xc003800b000a0004011801c800b001c005801d079e0012003c009003a003400788c7075a3fb420580072559003e2058007255a003402a93df02aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39312 : (runProg 6 (evenMask 217) (s39312,get4 s39312 0) p39312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 30] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h86 h88 h90 h92 h93 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z6809,(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4412,(R Z7428 u88 88),(R Z747 u16 16)⟩,⟨Z1618,Z5041,Z1618,Z1618⟩,⟨(R u113 Z2511 113),(R Z5491 u86 86),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z161,Z3713,Z6950,Z161⟩,⟨Z988,Z4682,Z7601,Z988⟩,⟨Z1884,(R Z5132 u78 78),Z1884,Z1884⟩,⟨Z2670,(R (R Z5629 u90 90) u102 102),Z2670,Z2670⟩⟩,⟨⟨Z331,Z3976,Z7125,Z331⟩,⟨Z1156,Z4817,Z1156,Z1156⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5246 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2966,Z5861,Z2966,Z2966⟩⟩,⟨⟨Z475,(R Z4172 u78 78),(R Z7303 u16 16),Z475⟩,⟨Z1371,Z4931,Z1371,Z1371⟩,⟨(R u45 Z2297 45),(R Z5368 u93 93),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3261 u128 128),(R Z6354 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,Z6854,(R u65 Z28 65)⟩,⟨Z810,(R Z4448 u90 90),Z7464,Z810⟩,⟨Z1754,(R Z5068 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R Z5520 u90 90),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z191,Z3760,(R Z6977 u88 88),Z191⟩,⟨(R u92 Z1024 92),Z4750,(R Z7653 u88 88),(R u92 Z1024 92)⟩,⟨Z1956,(R (R Z5166 u78 78) u102 102),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z5662 u93 93),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z352,Z4040,(R Z7180 u16 16),Z352⟩,⟨Z1190,(R Z4838 u93 93),Z1190,Z1190⟩,⟨Z2203,(R Z5289 u102 102),Z2203,Z2203⟩,⟨(R u107 Z3028 107),Z6044,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z528 43),Z4252,(R Z7328 u16 16),(R u43 Z528 43)⟩,⟨Z1412,(R (R Z4955 u86 86) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z5411,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6462 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3599,(R Z6905 u88 88),(R u65 Z62 65)⟩,⟨Z883,Z4496,Z7514,Z883⟩,⟨(R u107 Z1815 107),(R (R Z5090 u78 78) u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z5566,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z3816,Z7016,(R u65 Z237 65)⟩,⟨(R (R Z1090 u86 86) u93 93),(R Z4769 u86 86),Z7697,(R (R Z1090 u86 86) u93 93)⟩,⟨Z2018,(R Z5195 u90 90),Z2018,Z2018⟩,⟨(R u120 Z2815 120),(R (R Z5726 u93 93) u102 102),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4074,(R Z7215 u88 88),(R Z379 u16 16)⟩,⟨(R (R Z1225 u32 32) u56 56),Z4875,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u107 Z2229 107),(R Z5320 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u92 Z3098 92),Z6182,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4324 u86 86),(R Z7364 u16 16),(R Z589 u28 28)⟩,⟨Z1473,(R Z4979 u90 90),Z1473,Z1473⟩,⟨(R u45 Z2338 45),(R (R Z5437 u86 86) u90 90),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3401,(R Z6732 u16 16),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R Z6927 u16 16),(R u1 Z101 1)⟩,⟨Z941,Z4596,(R Z7570 u88 88),Z941⟩,⟨Z1856,(R Z5110 u78 78),Z1856,Z1856⟩,⟨Z2626,(R Z5597 u90 90),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3861,(R Z7064 u16 16),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1108,Z4796,Z1108,Z1108⟩,⟨Z2058,(R Z5216 u86 86),Z2058,Z2058⟩,⟨(R u120 (R Z2889 u88 88) 120),Z5804,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4130 u78 78) u86 86),Z7257,(R u1 Z414 1)⟩,⟨(R Z1306 u93 93),(R (R Z4906 u78 78) u86 86),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R (R Z5341 u90 90) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z6284 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4359 u86 86),Z7405,(R u45 Z628 45)⟩,⟨Z1586,(R (R Z5004 u93 93) u102 102),Z1586,Z1586⟩,⟨(R Z2482 u128 128),(R (R Z5459 u86 86) u93 93),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3458,(R Z6772 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z6820 u88 88),(R u1 Z9 1)⟩,⟨Z752,(R Z4424 u90 90),(R Z7432 u88 88),Z752⟩,⟨(R u96 (R u92 Z1657 92) 96),Z5048,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u113 Z2515 113),(R Z5498 u86 86),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3719,Z6960,Z176⟩,⟨Z993,Z4728,Z7608,Z993⟩,⟨Z1888,(R (R (R Z5140 u78 78) u93 93) u102 102),Z1888,Z1888⟩,⟨Z2678,(R Z5635 u90 90),Z2678,Z2678⟩⟩,⟨⟨Z335,(R Z3990 u86 86),Z7140,Z335⟩,⟨Z1160,Z4821,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5253,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2971 u62 62),Z5972,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z484,(R Z4196 u86 86),(R Z7309 u16 16),Z484⟩,⟨(R Z1384 u28 28),(R Z4937 u86 86),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2305 45),Z5383,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R Z6404 u88 88),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z6869,(R u65 Z32 65)⟩,⟨(R u96 Z820 96),(R Z4452 u90 90),(R Z7489 u88 88),(R u96 Z820 96)⟩,⟨Z1772,(R Z5074 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z5529,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z6983,(R u1 Z195 1)⟩,⟨Z1031,(R Z4754 u78 78),(R Z7657 u88 88),Z1031⟩,⟨Z1964,(R Z5172 u78 78),Z1964,Z1964⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z5684 u102 102),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z357,(R Z4051 u78 78),(R Z7185 u16 16),Z357⟩,⟨Z1194,Z4843,Z1194,Z1194⟩,⟨(R u43 Z2211 43),Z5298,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3037 107),Z6066,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4264 u90 90),(R (R Z7334 u16 16) u88 88),(R u107 Z545 107)⟩,⟨(R u92 Z1447 92),(R Z4960 u86 86),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2323 109),(R Z5422 u86 86),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z6582,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z6911,(R u65 Z66 65)⟩,⟨Z904,Z4512,Z7520,Z904⟩,⟨(R u107 Z1828 107),(R (R Z5095 u78 78) u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),Z5574,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z251,Z3822,Z7032,Z251⟩,⟨Z1096,Z4778,Z7708,Z1096⟩,⟨Z2038,Z5201,Z2038,Z2038⟩,⟨(R u120 Z2820 120),(R Z5732 u93 93),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z384,Z4088,Z7221,Z384⟩,⟨Z1255,(R Z4882 u102 102),Z1255,Z1255⟩,⟨(R u107 Z2234 107),(R Z5326 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6242 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4337 u86 86) u102 102),(R Z7372 u16 16),(R u92 Z597 92)⟩,⟨Z1489,(R Z4984 u90 90),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5443 u86 86) u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3418,(R Z6748 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z6932,(R u65 Z117 65)⟩,⟨Z957,Z4620,(R Z7574 u88 88),Z957⟩,⟨Z1863,(R (R (R Z5116 u78 78) u90 90) u93 93),Z1863,Z1863⟩,⟨(R Z2650 u56 56),(R (R Z5602 u90 90) u93 93),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z304,Z3868,Z7073,Z304⟩,⟨Z1112,(R Z4801 u86 86),Z1112,Z1112⟩,⟨Z2067,(R Z5222 u90 90),Z2067,Z2067⟩,⟨Z2893,(R Z5820 u102 102),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4139 u78 78) u90 90),Z7266,(R u65 Z446 65)⟩,⟨Z1315,(R (R Z4910 u78 78) u93 93),Z1315,Z1315⟩,⟨(R u43 Z2251 43),(R Z5346 u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3209 126),(R Z6302 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4370 u90 90),Z7414,(R u109 Z657 109)⟩,⟨Z1590,(R Z5009 u93 93),Z1590,Z1590⟩,⟨(R u49 Z2490 49),(R Z5474 u86 86),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z6781 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z6830,(R u65 Z20 65)⟩,⟨Z767,(R Z4436 u90 90),Z7440,Z767⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5058 u78 78) u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5509 u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z3733,Z6966,Z180⟩,⟨Z1001,(R Z4736 u86 86),Z7623,Z1001⟩,⟨(R u45 Z1899 45),(R (R Z5147 u78 78) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),(R Z5642 u90 90),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z343,(R Z4000 u90 90),Z7149,Z343⟩,⟨Z1167,(R (R Z4827 u90 90) u93 93),Z1167,Z1167⟩,⟨Z2175,(R Z5262 u93 93),Z2175,Z2175⟩,⟨(R u126 Z2984 126),Z6006,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4208,(R Z7317 u16 16),(R Z507 u78 78)⟩,⟨(R u92 Z1389 92),(R Z4944 u102 102),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2310 45),(R Z5391 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,Z6422,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z6885 u16 16),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4468 u90 90),(R Z7501 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1780 u102 102),(R (R Z5080 u78 78) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),(R Z5536 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z218,Z3793,Z7002,Z218⟩,⟨Z1044,(R Z4759 u78 78),(R Z7663 u88 88),Z1044⟩,⟨Z1996,(R Z5178 u78 78),Z1996,Z1996⟩,⟨(R u126 (R u120 Z2771 120) 126),Z5695,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z365,(R Z4062 u86 86),Z7191,Z365⟩,⟨(R Z1198 u88 88),(R (R Z4851 u93 93) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2216 43),Z5306,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3045 107),Z6090,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4288,(R (R Z7338 u16 16) u88 88),(R u107 Z556 107)⟩,⟨(R u96 (R u92 Z1458 92) 96),(R Z4966 u90 90),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨(R u109 Z2327 109),(R Z5426 u86 86),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3372,(R Z6715 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z6918 u16 16),(R u65 Z70 65)⟩,⟨Z908,(R Z4532 u93 93),Z7534,Z908⟩,⟨Z1840,(R (R Z5101 u78 78) u86 86),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z5585,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3842,(R Z7054 u16 16),Z263⟩,⟨Z1100,Z4785,Z7777,Z1100⟩,⟨Z2047,Z5207,Z2047,Z2047⟩,⟨Z2828,(R Z5744 u93 93),Z2828,Z2828⟩⟩,⟨⟨Z392,Z4104,(R Z7229 u88 88),Z392⟩,⟨Z1275,Z4889,Z1275,Z1275⟩,⟨(R u107 Z2239 107),Z5331,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),(R (R Z6247 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4342 u86 86),(R Z7384 u16 16),(R u92 Z605 92)⟩,⟨Z1525,(R Z4990 u90 90),Z1525,Z1525⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5448 u86 86),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3436,Z6756,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z6937,(R u65 Z130 65)⟩,⟨Z967,(R Z4632 u102 102),Z7580,Z967⟩,⟨Z1874,(R (R Z5121 u78 78) u90 90),Z1874,Z1874⟩,⟨(R Z2654 u56 56),(R (R Z5617 u90 90) u102 102),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z310,Z3882,Z7096,Z310⟩,⟨Z1148,(R Z4806 u86 86),Z1148,Z1148⟩,⟨(R u120 Z2083 120),(R Z5235 u90 90),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2930 113),(R Z5829 u102 102),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z460,(R (R Z4146 u78 78) u93 93),(R Z7293 u16 16),Z460⟩,⟨Z1325,(R Z4915 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2271 107),(R Z5352 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3216 64),Z6314,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4378 u93 93),Z7418,(R Z692 u16 16)⟩,⟨(R u96 Z1604 96),Z5026,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2495 49),(R Z5480 u86 86),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,Z6791,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z6850,(R u65 Z24 65)⟩,⟨Z775,(R Z4444 u90 90),Z7455,Z775⟩,⟨Z1731,(R (R Z5062 u78 78) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z5514 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3741,(R Z6973 u88 88),Z186⟩,⟨(R u92 Z1017 92),(R Z4740 u93 93),(R Z7639 u88 88),(R u92 Z1017 92)⟩,⟨(R Z1939 u102 102),(R Z5160 u78 78),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),(R Z5654 u93 93),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z348,Z4016,(R Z7175 u16 16),Z348⟩,⟨Z1186,(R Z4832 u90 90),Z1186,Z1186⟩,⟨Z2179,Z5279,Z2179,Z2179⟩,⟨(R u43 Z3005 43),(R Z6037 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4228,(R Z7324 u16 16),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1395 92),Z4951,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2314 109),Z5402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R Z6457 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z6895,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4484 u102 102),(R Z7507 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5085 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z5553,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7006,(R u65 Z227 65)⟩,⟨Z1064,(R Z4763 u78 78),(R Z7669 u88 88),Z1064⟩,⟨Z2006,(R Z5186 u78 78),Z2006,Z2006⟩,⟨(R Z2809 u56 56),Z5706,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4069 u90 90),Z7200,(R Z375 u16 16)⟩,⟨Z1207,(R Z4858 u93 93),Z1207,Z1207⟩,⟨(R u43 Z2225 43),(R Z5315 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3063 64),(R Z6169 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z565,(R Z4316 u86 86),(R Z7344 u16 16),Z565⟩,⟨Z1468,Z4973,Z1468,Z1468⟩,⟨(R u45 Z2331 45),(R (R (R Z5432 u86 86) u90 90) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3392,Z6722,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z6923 u16 16),(R u1 Z89 1)⟩,⟨(R Z932 u86 86),(R Z4544 u93 93),Z7544,(R Z932 u86 86)⟩,⟨Z1847,(R Z5106 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z5591 u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z272,Z3854,(R Z7060 u16 16),Z272⟩,⟨Z1104,Z4790,Z7792,Z1104⟩,⟨Z2051,(R (R Z5211 u86 86) u93 93),Z2051,Z2051⟩,⟨(R u120 Z2869 120),(R Z5793 u102 102),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4112,(R Z7234 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1301 u90 90) u93 93),Z4897,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2243 43),Z5335,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3201 126),(R Z6264 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4350 u86 86),(R Z7399 u88 88),(R u92 Z611 92)⟩,⟨Z1572,Z4997,Z1572,Z1572⟩,⟨Z2435,(R (R Z5455 u86 86) u93 93),Z2435,Z2435⟩,⟨Z3452,(R Z6766 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3707,Z6943,Z152⟩,⟨Z983,Z4656,Z7597,Z983⟩,⟨Z1879,(R (R Z5127 u78 78) u93 93),Z1879,Z1879⟩,⟨Z2664,(R Z5622 u90 90),Z2664,Z2664⟩⟩,⟨⟨Z323,Z3886,(R Z7109 u88 88),Z323⟩,⟨Z1152,(R Z4812 u86 86),Z1152,Z1152⟩,⟨Z2093,(R Z5240 u90 90),Z2093,Z2093⟩,⟨Z2946,Z5842,Z2946,Z2946⟩⟩,⟨⟨Z470,(R Z4161 u78 78),(R Z7298 u16 16),Z470⟩,⟨(R Z1329 u28 28),(R Z4922 u86 86),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u107 Z2275 107),Z5362,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3252,Z6336,Z3252,Z3252⟩⟩,⟨⟨Z696,Z4400,(R Z7423 u88 88),Z696⟩,⟨(R u96 Z1608 96),(R Z5035 u102 102),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2506 113),(R (R Z5485 u86 86) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z6810,(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z4418,(R Z7429 u88 88),(R Z748 u16 16)⟩,⟨(R Z1624 u93 93),Z5042,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2512 113),(R Z5493 u86 86),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3715,Z6951,Z164⟩,⟨Z989,Z4684,Z7602,Z989⟩,⟨Z1885,(R Z5133 u78 78),Z1885,Z1885⟩,⟨(R u120 Z2671 120),(R (R Z5631 u90 90) u102 102),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z332,(R Z3980 u78 78),Z7137,Z332⟩,⟨Z1157,(R Z4818 u102 102),Z1157,Z1157⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5247 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2967 u62 62),Z5867,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z478,(R Z4180 u78 78),(R Z7305 u16 16),Z478⟩,⟨(R Z1381 u28 28),Z4932,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),(R Z5370 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3262 u128 128),(R Z6356 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,Z6857,(R u65 Z29 65)⟩,⟨(R u96 Z811 96),(R Z4449 u90 90),Z7474,(R u96 Z811 96)⟩,⟨Z1755,(R Z5070 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z5521 u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z3761,(R Z6978 u88 88),Z192⟩,⟨Z1025,(R Z4751 u78 78),(R Z7654 u88 88),Z1025⟩,⟨Z1959,(R (R Z5167 u78 78) u102 102),Z1959,Z1959⟩,⟨Z2731,Z5677,Z2731,Z2731⟩⟩,⟨⟨Z353,Z4048,(R Z7181 u16 16),Z353⟩,⟨Z1191,Z4840,Z1191,Z1191⟩,⟨Z2204,(R Z5291 u102 102),Z2204,Z2204⟩,⟨(R u107 Z3031 107),Z6050,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4254 u86 86),(R Z7329 u16 16),(R u43 Z531 43)⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z4957 u86 86),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2320 109),(R (R Z5418 u86 86) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z6463 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,Z6908,(R u65 Z63 65)⟩,⟨Z894,Z4502,Z7517,Z894⟩,⟨(R u107 Z1818 107),(R (R (R Z5091 u78 78) u86 86) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z5567,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,Z7018,(R u65 Z239 65)⟩,⟨(R Z1091 u86 86),(R Z4771 u90 90),Z7700,(R Z1091 u86 86)⟩,⟨Z2020,Z5196,Z2020,Z2020⟩,⟨(R u120 Z2817 120),(R (R Z5727 u93 93) u102 102),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z380,Z4076,Z7216,Z380⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z4877 u102 102),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u107 Z2230 107),(R Z5321 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3099 u128 128),Z6203,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4326 u86 86) u93 93),(R Z7366 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1477,(R (R Z4980 u90 90) u93 93),Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R (R Z5438 u86 86) u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3403,(R Z6736 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R Z6928 u16 16),(R u1 Z104 1)⟩,⟨Z945,Z4600,(R Z7571 u88 88),Z945⟩,⟨Z1858,(R Z5112 u78 78),Z1858,Z1858⟩,⟨Z2628,(R (R Z5599 u90 90) u93 93),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3863,(R Z7065 u16 16),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1109,Z4798,Z1109,Z1109⟩,⟨Z2060,(R Z5217 u86 86),Z2060,Z2060⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z5806,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z429,(R (R Z4132 u78 78) u86 86),Z7260,Z429⟩,⟨Z1312,(R Z4907 u78 78),Z1312,Z1312⟩,⟨(R u43 Z2248 43),(R Z5343 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6296,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4360 u86 86),Z7406,(R u45 Z631 45)⟩,⟨Z1587,(R Z5005 u93 93),Z1587,Z1587⟩,⟨(R Z2484 u128 128),(R (R Z5461 u86 86) u93 93),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3460,(R Z6773 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z6821 u88 88),(R u1 Z12 1)⟩,⟨Z755,(R (R Z4426 u90 90) u93 93),Z7435,Z755⟩,⟨(R u96 (R u92 Z1663 92) 96),Z5050,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2516 113),(R Z5500 u86 86),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,Z3721,Z6962,Z177⟩,⟨Z995,(R Z4733 u78 78),Z7609,Z995⟩,⟨Z1889,(R (R Z5142 u78 78) u93 93),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R Z5637 u90 90),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z336,(R Z3992 u86 86),Z7141,Z336⟩,⟨Z1161,Z4823,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5255,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2973 126),Z5978,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z489,(R Z4202 u90 90),(R Z7311 u16 16),Z489⟩,⟨(R Z1385 u28 28),Z4938,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),Z5384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),Z6406,(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z6870,(R u65 Z34 65)⟩,⟨(R u96 Z822 96),(R Z4458 u90 90),Z7490,(R u96 Z822 96)⟩,⟨Z1777,(R (R Z5075 u78 78) u90 90),Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z5531,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,Z6984,(R u1 Z200 1)⟩,⟨(R u92 Z1035 92),(R (R Z4755 u78 78) u90 90),(R Z7658 u88 88),(R u92 Z1035 92)⟩,⟨Z1965,(R Z5173 u78 78),Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R Z5686 u102 102),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z359,(R Z4052 u78 78),(R Z7186 u16 16),Z359⟩,⟨(R Z1195 u88 88),Z4846,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u43 Z2212 43),Z5300,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z6068,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4270 u93 93),(R (R Z7335 u16 16) u88 88),(R u107 Z547 107)⟩,⟨(R u92 Z1448 92),(R Z4961 u86 86),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2324 109),(R (R Z5423 u86 86) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z6588,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,Z6913,(R u65 Z67 65)⟩,⟨Z905,(R Z4520 u93 93),Z7531,Z905⟩,⟨Z1833,(R (R Z5096 u78 78) u86 86),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z5576,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3823,Z7042,Z256⟩,⟨Z1097,Z4781,Z7770,Z1097⟩,⟨Z2043,Z5202,Z2043,Z2043⟩,⟨(R u120 Z2821 120),(R Z5738 u93 93),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z386,(R Z4092 u102 102),Z7222,Z386⟩,⟨Z1261,Z4883,Z1261,Z1261⟩,⟨(R u107 Z2235 107),(R Z5327 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6244 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4338 u86 86) u102 102),(R Z7373 u16 16),(R u92 Z599 92)⟩,⟨Z1490,(R Z4985 u90 90),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5445 u86 86),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,Z6749,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,Z6933,(R u65 Z126 65)⟩,⟨Z958,(R Z4624 u102 102),(R Z7575 u88 88),Z958⟩,⟨Z1866,(R (R Z5118 u78 78) u90 90),Z1866,Z1866⟩,⟨(R Z2651 u56 56),(R (R Z5603 u90 90) u93 93),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z307,Z3875,Z7086,Z307⟩,⟨Z1113,(R (R Z4802 u86 86) u93 93),Z1113,Z1113⟩,⟨Z2080,Z5223,Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R Z5823 u102 102),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4140 u78 78) u90 90),Z7267,(R u65 Z449 65)⟩,⟨Z1316,(R Z4912 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2252 43),(R Z5347 u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6304 u88 88),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4372 u90 90),Z7415,(R u109 Z659 109)⟩,⟨Z1591,(R Z5011 u93 93),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z5475 u86 86),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,Z6784,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z6833,(R u65 Z21 65)⟩,⟨Z772,(R (R Z4438 u90 90) u102 102),Z7442,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5059 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z5510 u90 90) u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z182,Z3735,Z6967,Z182⟩,⟨Z1002,Z4737,Z7628,Z1002⟩,⟨(R u45 Z1905 45),(R (R Z5157 u78 78) u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2708 113),(R Z5644 u90 90),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z4004,Z7152,Z344⟩,⟨Z1168,(R Z4829 u90 90),Z1168,Z1168⟩,⟨Z2176,(R Z5263 u93 93),Z2176,Z2176⟩,⟨(R u126 Z2989 126),Z6008,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4212 u93 93),(R (R Z7320 u16 16) u88 88),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1390 92),Z4946,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2311 45),(R Z5392 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,Z6430,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R Z6889 u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4470 u93 93),(R Z7503 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R Z5081 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z5537 u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,Z7003,(R u65 Z221 65)⟩,⟨Z1045,(R (R Z4760 u78 78) u102 102),(R Z7664 u88 88),Z1045⟩,⟨Z1997,(R Z5180 u78 78),Z1997,Z1997⟩,⟨Z2787,Z5697,Z2787,Z2787⟩⟩,⟨⟨Z366,(R Z4064 u86 86),Z7193,Z366⟩,⟨(R Z1199 u88 88),(R Z4852 u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2218 43),Z5311,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3047,(R Z6108 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z557 107),Z4292,(R (R Z7339 u16 16) u88 88),(R u107 Z557 107)⟩,⟨(R u92 Z1459 92),Z4967,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2328 109),(R Z5428 u86 86),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,Z6717,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z6919 u16 16),(R u65 Z71 65)⟩,⟨Z925,(R Z4534 u93 93),Z7535,Z925⟩,⟨Z1841,(R (R Z5102 u78 78) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2604 113),(R (R Z5587 u90 90) u93 93),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z3847,(R Z7055 u16 16),Z266⟩,⟨Z1101,(R Z4786 u90 90),Z7778,Z1101⟩,⟨Z2048,(R Z5208 u86 86),Z2048,Z2048⟩,⟨Z2833,(R Z5746 u93 93),Z2833,Z2833⟩⟩,⟨⟨Z394,Z4109,(R Z7230 u88 88),Z394⟩,⟨Z1278,Z4891,Z1278,Z1278⟩,⟨(R u107 Z2240 107),(R Z5332 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3189 126),(R (R Z6248 u16 16) u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4344 u86 86),(R Z7386 u16 16),(R u92 Z607 92)⟩,⟨Z1527,(R Z4991 u93 93),Z1527,Z1527⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5449 u86 86),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,Z6758,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z6938,Z139⟩,⟨Z969,(R Z4640 u102 102),Z7583,Z969⟩,⟨Z1875,(R (R Z5122 u78 78) u90 90),Z1875,Z1875⟩,⟨(R u120 Z2659 120),(R Z5618 u90 90),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z314,Z3883,Z7098,Z314⟩,⟨Z1149,(R Z4807 u86 86),Z1149,Z1149⟩,⟨Z2084,(R (R Z5236 u90 90) u93 93),Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R Z5836 u102 102),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z463,(R (R Z4148 u78 78) u93 93),(R Z7294 u16 16),Z463⟩,⟨Z1326,(R Z4916 u78 78),Z1326,Z1326⟩,⟨(R u107 Z2272 107),Z5354,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3220 64),Z6316,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4380 u93 93),Z7419,(R Z693 u16 16)⟩,⟨(R u96 Z1605 96),(R Z5030 u102 102),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2499 49),(R (R Z5481 u86 86) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3491,Z6793,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,Z6851,(R u65 Z25 65)⟩,⟨Z776,(R Z4445 u90 90),Z7456,Z776⟩,⟨Z1742,(R Z5064 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z5515 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z3756,(R Z6974 u88 88),Z188⟩,⟨Z1018,Z4744,(R Z7640 u88 88),Z1018⟩,⟨Z1949,(R Z5162 u78 78),Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R Z5657 u93 93),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z349,(R Z4020 u102 102),(R (R Z7176 u16 16) u88 88),Z349⟩,⟨Z1187,(R Z4833 u90 90),Z1187,Z1187⟩,⟨Z2199,Z5282,Z2199,Z2199⟩,⟨(R u43 Z3009 43),(R Z6038 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z512,Z4232,(R Z7325 u16 16),Z512⟩,⟨Z1397,(R Z4952 u86 86),Z1397,Z1397⟩,⟨(R u109 Z2315 109),Z5403,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,(R Z6458 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z6901 u16 16),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4488,(R Z7508 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5087 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z5560 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3810,Z7007,(R u65 Z231 65)⟩,⟨Z1065,(R Z4765 u78 78),(R Z7673 u88 88),Z1065⟩,⟨Z2008,(R Z5191 u78 78),Z2008,Z2008⟩,⟨(R Z2810 u56 56),(R Z5719 u93 93),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z376,(R Z4070 u90 90),Z7204,Z376⟩,⟨Z1213,(R Z4868 u102 102),Z1213,Z1213⟩,⟨(R u107 Z2226 107),(R (R Z5316 u86 86) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3076 u28 28),(R Z6171 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4318 u86 86) u90 90),(R Z7345 u16 16),(R (R Z586 u16 16) u28 28)⟩,⟨Z1470,Z4974,Z1470,Z1470⟩,⟨(R u45 Z2333 45),(R (R Z5434 u86 86) u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3394,Z6723,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R Z6924 u16 16),(R u1 Z91 1)⟩,⟨(R Z933 u90 90),(R Z4550 u93 93),Z7552,(R Z933 u90 90)⟩,⟨Z1849,(R (R Z5107 u78 78) u102 102),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z5592 u90 90),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3858,(R Z7061 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨Z1105,(R Z4791 u102 102),Z7810,Z1105⟩,⟨Z2053,(R Z5213 u86 86),Z2053,Z2053⟩,⟨(R u120 Z2872 120),Z5796,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z403 u88 88),Z4120,Z7239,(R Z403 u88 88)⟩,⟨(R (R Z1302 u90 90) u93 93),Z4902,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),Z5337,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3202 126),(R Z6265 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z613,(R Z4352 u86 86),Z7400,Z613⟩,⟨Z1583,Z4999,Z1583,Z1583⟩,⟨(R Z2457 u16 16),(R (R (R Z5456 u86 86) u93 93) u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3454,(R (R Z6767 u16 16) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3708,Z6944,Z158⟩,⟨Z984,Z4664,Z7598,Z984⟩,⟨Z1880,(R Z5129 u78 78),Z1880,Z1880⟩,⟨(R u120 Z2665 120),(R Z5624 u90 90),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z328,Z3887,(R Z7110 u88 88),Z328⟩,⟨Z1153,(R Z4813 u90 90),Z1153,Z1153⟩,⟨(R u120 Z2094 120),(R Z5241 u90 90),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2956,Z5851,Z2956,Z2956⟩⟩,⟨⟨Z471,(R Z4164 u78 78),(R Z7299 u16 16),Z471⟩,⟨(R Z1330 u28 28),(R Z4924 u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2276 107),(R Z5364 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3255,Z6342,Z3255,Z3255⟩⟩,⟨⟨(R Z697 u16 16),Z4402,(R Z7425 u88 88),(R Z697 u16 16)⟩,⟨Z1615,Z5036,Z1615,Z1615⟩,⟨(R u113 Z2507 113),(R (R Z5487 u86 86) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z6800,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,Z6812,(R u1 Z5 1)⟩,⟨(R Z749 u16 16),Z4420,(R Z7430 u88 88),(R Z749 u16 16)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z5044,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u113 Z2513 113),(R Z5494 u86 86),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3716,Z6954,Z165⟩,⟨Z990,Z4700,Z7603,Z990⟩,⟨Z1886,(R Z5135 u78 78),Z1886,Z1886⟩,⟨(R u120 Z2672 120),(R Z5632 u90 90),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z333,Z3984,Z7138,Z333⟩,⟨Z1158,Z4819,Z1158,Z1158⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5249,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2968 u62 62),(R Z5965 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z479,(R Z4188 u78 78),(R Z7307 u16 16),Z479⟩,⟨(R Z1382 u28 28),Z4934,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),(R Z5372 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,Z6384,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z6860,(R u65 Z30 65)⟩,⟨Z812,(R Z4450 u90 90),Z7477,Z812⟩,⟨Z1756,(R Z5072 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z5526,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z193,Z3762,(R Z6979 u88 88),Z193⟩,⟨(R u92 Z1029 92),(R Z4752 u78 78),(R Z7655 u88 88),(R u92 Z1029 92)⟩,⟨Z1961,(R (R Z5169 u78 78) u102 102),Z1961,Z1961⟩,⟨Z2734,Z5679,Z2734,Z2734⟩⟩,⟨⟨Z354,(R Z4049 u78 78),(R Z7183 u16 16),Z354⟩,⟨Z1192,(R Z4841 u102 102),Z1192,Z1192⟩,⟨Z2205,Z5292,Z2205,Z2205⟩,⟨(R u107 Z3033 107),(R Z6056 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4256 u86 86),(R Z7330 u16 16),(R u43 Z532 43)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R Z4958 u86 86) u102 102),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 Z2321 109),(R Z5419 u86 86),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R Z6476 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z6909,(R u65 Z64 65)⟩,⟨Z897,Z4504,Z7518,Z897⟩,⟨(R u107 Z1819 107),(R (R Z5093 u78 78) u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),Z5569,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3818,Z7024,Z247⟩,⟨(R (R Z1093 u86 86) u93 93),Z4772,Z7703,(R (R Z1093 u86 86) u93 93)⟩,⟨Z2021,(R Z5197 u93 93),Z2021,Z2021⟩,⟨(R u120 Z2818 120),(R (R Z5729 u93 93) u102 102),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z381,(R Z4078 u93 93),Z7218,Z381⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z4878 u102 102),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u107 Z2232 107),(R Z5322 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R Z6234 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4328 u86 86) u93 93),(R Z7368 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1484,(R Z4982 u90 90),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5440 u86 86) u90 90),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3412,Z6739,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z6929 u16 16),(R u65 Z115 65)⟩,⟨Z953,Z4604,(R Z7572 u88 88),Z953⟩,⟨Z1859,(R Z5114 u78 78),Z1859,Z1859⟩,⟨Z2648,(R (R (R Z5600 u90 90) u93 93) u102 102),Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3864,Z7069,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1110,(R Z4799 u86 86),Z1110,Z1110⟩,⟨Z2062,(R Z5219 u86 86),Z2062,Z2062⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z5815,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4136 u78 78),Z7261,(R u65 Z437 65)⟩,⟨Z1313,(R (R Z4908 u78 78) u90 90),Z1313,Z1313⟩,⟨(R u43 Z2249 43),(R (R Z5344 u90 90) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6298,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4366 u86 86),(R Z7411 u88 88),(R u45 Z633 45)⟩,⟨Z1588,(R Z5006 u93 93),Z1588,Z1588⟩,⟨(R Z2485 u128 128),(R (R Z5463 u86 86) u93 93),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3462,Z6779,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z6823 u88 88),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4428 u90 90) u93 93),Z7436,Z758⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),Z5055,(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u113 Z2517 113),(R Z5502 u86 86),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z3722,Z6963,Z178⟩,⟨Z996,Z4734,Z7610,Z996⟩,⟨Z1890,(R (R Z5143 u78 78) u93 93),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z5638 u90 90),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z3996,Z7142,Z340⟩,⟨Z1164,Z4825,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5257,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2978 126),(R Z5984 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z500,(R Z4204 u90 90),(R Z7312 u16 16),Z500⟩,⟨(R u92 Z1387 92),(R Z4939 u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2307 45),Z5385,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),Z6414,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z6871,Z35⟩,⟨(R u96 Z823 96),(R Z4460 u90 90),Z7492,(R u96 Z823 96)⟩,⟨(R Z1778 u102 102),(R (R Z5077 u78 78) u93 93),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),(R Z5533 u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,Z6988,(R u1 Z201 1)⟩,⟨(R Z1038 u88 88),(R Z4756 u78 78),(R Z7660 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R Z5175 u78 78),Z1967,Z1967⟩,⟨(R Z2759 u62 62),Z5687,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z360,Z4056,Z7189,Z360⟩,⟨(R Z1196 u88 88),Z4848,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2213 43),Z5302,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),Z6069,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4272 u93 93),(R (R Z7336 u16 16) u88 88),(R u107 Z548 107)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R Z4963 u86 86),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u109 Z2325 109),(R Z5424 u86 86),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,Z6713,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z6915,(R u65 Z68 65)⟩,⟨Z906,(R (R Z4524 u93 93) u102 102),Z7532,Z906⟩,⟨Z1837,(R (R Z5097 u78 78) u86 86),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z5578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3825,Z7045,Z261⟩,⟨Z1098,Z4783,Z7772,Z1098⟩,⟨Z2044,Z5203,Z2044,Z2044⟩,⟨(R u120 Z2822 120),(R Z5740 u93 93),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z388,Z4096,Z7223,Z388⟩,⟨Z1266,Z4886,Z1266,Z1266⟩,⟨(R u107 Z2237 107),Z5328,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z6245 u16 16) u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z602,(R (R Z4339 u86 86) u102 102),(R Z7374 u16 16),Z602⟩,⟨Z1519,(R Z4986 u90 90),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5446 u86 86) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,(R Z6752 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z6934 u88 88),(R u65 Z127 65)⟩,⟨Z959,(R Z4626 u102 102),(R Z7576 u88 88),Z959⟩,⟨Z1869,(R (R (R Z5119 u78 78) u90 90) u102 102),Z1869,Z1869⟩,⟨Z2652,(R (R Z5605 u90 90) u93 93),Z2652,Z2652⟩⟩,⟨⟨Z308,Z3880,Z7092,Z308⟩,⟨Z1114,(R Z4804 u86 86),Z1114,Z1114⟩,⟨(R u120 Z2081 120),(R Z5224 u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2921 113),(R Z5825 u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R Z4142 u78 78),Z7268,Z455⟩,⟨Z1317,(R (R Z4913 u78 78) u102 102),Z1317,Z1317⟩,⟨(R u107 Z2269 107),(R Z5349 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,Z6306,Z3211,Z3211⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4374,Z7416,(R (R Z665 u78 78) u93 93)⟩,⟨Z1592,Z5023,Z1592,Z1592⟩,⟨(R u49 Z2492 49),(R Z5476 u86 86),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,Z6787,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z6848,(R u65 Z22 65)⟩,⟨Z773,(R (R Z4440 u90 90) u102 102),Z7453,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5060 u78 78) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5512 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3737,Z6969,Z183⟩,⟨Z1005,(R Z4738 u90 90),(R Z7634 u88 88),Z1005⟩,⟨(R u109 Z1930 109),(R Z5158 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z5646 u90 90),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z346,(R Z4006 u93 93),(R Z7173 u16 16),Z346⟩,⟨Z1174,(R (R Z4830 u90 90) u102 102),Z1174,Z1174⟩,⟨Z2177,(R Z5265 u93 93),Z2177,Z2177⟩,⟨(R Z2996 u90 90),Z6012,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z509 u90 90),Z4220,(R Z7321 u16 16),(R Z509 u90 90)⟩,⟨(R u92 Z1391 92),Z4947,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2312 45),(R Z5396 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z6434,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z6892,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4472 u93 93),(R Z7504 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1782 u102 102),(R Z5082 u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),(R Z5539 u93 93),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3795,Z7004,(R u65 Z225 65)⟩,⟨Z1056,(R Z4761 u78 78),(R Z7665 u88 88),Z1056⟩,⟨Z2000,(R Z5182 u78 78),Z2000,Z2000⟩,⟨Z2801,Z5699,Z2801,Z2801⟩⟩,⟨⟨Z369,Z4066,Z7194,Z369⟩,⟨Z1202,(R Z4853 u93 93),Z1202,Z1202⟩,⟨(R u43 Z2223 43),(R Z5313 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,Z6133,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z558 107),Z4312,(R (R Z7340 u16 16) u88 88),(R u107 Z558 107)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R Z4968 u93 93),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨Z2329,(R Z5430 u86 86),Z2329,Z2329⟩,⟨Z3384,Z6718,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R (R Z6920 u16 16) u88 88),Z87⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4536 u93 93),Z7536,(R (R Z930 u86 86) u90 90)⟩,⟨Z1843,(R Z5103 u78 78),Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z5589 u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3848,(R (R Z7056 u16 16) u88 88),Z267⟩,⟨Z1102,Z4787,Z7785,Z1102⟩,⟨Z2049,(R (R Z5209 u86 86) u90 90),Z2049,Z2049⟩,⟨Z2839,(R Z5751 u93 93),Z2839,Z2839⟩⟩,⟨⟨Z397,Z4110,(R Z7232 u88 88),Z397⟩,⟨Z1279,Z4893,Z1279,Z1279⟩,⟨(R u107 Z2241 107),Z5333,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3191 126),(R Z6261 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4346 u86 86),(R Z7389 u16 16),(R u92 Z608 92)⟩,⟨Z1536,(R Z4994 u102 102),Z1536,Z1536⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5451 u86 86),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,Z6762,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z6941,Z141⟩,⟨Z980,(R Z4648 u102 102),Z7584,Z980⟩,⟨Z1876,(R (R Z5124 u78 78) u90 90),Z1876,Z1876⟩,⟨(R u120 Z2660 120),(R Z5619 u90 90),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z317,Z3884,Z7099,Z317⟩,⟨Z1150,(R Z4808 u86 86),Z1150,Z1150⟩,⟨(R u120 Z2085 120),(R Z5238 u90 90),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2937 113),Z5838,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z466,(R Z4156 u78 78),(R (R Z7295 u16 16) u88 88),Z466⟩,⟨Z1327,(R Z4918 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2273 107),Z5356,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,Z6318,Z3237,Z3237⟩⟩,⟨⟨(R Z694 u16 16),Z4388,Z7420,(R Z694 u16 16)⟩,⟨(R u96 Z1606 96),(R Z5031 u102 102),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2503 49),(R (R Z5482 u86 86) u102 102),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3493,(R Z6794 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,Z6852,(R u65 Z26 65)⟩,⟨Z808,(R Z4446 u90 90),Z7457,Z808⟩,⟨Z1743,(R (R Z5065 u78 78) u102 102),Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z5516 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3758,(R Z6975 u88 88),Z189⟩,⟨Z1019,Z4745,(R Z7641 u88 88),Z1019⟩,⟨Z1950,(R Z5164 u78 78),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z5658 u93 93),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z350,Z4030,(R Z7177 u16 16),Z350⟩,⟨Z1188,(R Z4835 u90 90),Z1188,Z1188⟩,⟨Z2201,(R Z5286 u102 102),Z2201,Z2201⟩,⟨(R u43 Z3015 43),(R Z6040 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4236,(R Z7326 u16 16),(R u43 Z519 43)⟩,⟨Z1398,(R (R Z4953 u86 86) u90 90),Z1398,Z1398⟩,⟨(R u109 Z2316 109),Z5405,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R Z6460 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z6902,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R Z7509 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1802 43),(R (R Z5088 u78 78) u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R Z5561 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,Z7009,(R u65 Z232 65)⟩,⟨Z1068,(R Z4767 u78 78),(R Z7676 u88 88),Z1068⟩,⟨Z2015,(R Z5193 u86 86),Z2015,Z2015⟩,⟨(R Z2811 u56 56),(R Z5722 u93 93),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4071 u90 90),Z7206,(R Z377 u16 16)⟩,⟨(R (R Z1223 u32 32) u56 56),Z4870,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u107 Z2227 107),(R Z5318 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u92 Z3087 92),Z6174,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4320 u86 86) u90 90),(R Z7349 u16 16),(R Z587 u16 16)⟩,⟨Z1471,Z4976,Z1471,Z1471⟩,⟨(R u45 Z2334 45),(R (R (R Z5435 u86 86) u90 90) u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,Z6725,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R Z6925 u16 16),(R u1 Z92 1)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4552 u93 93),(R Z7567 u88 88),(R (R Z934 u86 86) u90 90)⟩,⟨Z1850,(R Z5108 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z5593 u90 90),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3859,(R Z7062 u16 16),(R (R Z295 u78 78) u102 102)⟩,⟨Z1106,Z4793,Z7818,Z1106⟩,⟨Z2054,(R (R Z5214 u86 86) u102 102),Z2054,Z2054⟩,⟨(R u120 Z2878 120),Z5799,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4124 u78 78),Z7240,(R Z404 u88 88)⟩,⟨(R Z1304 u90 90),(R Z4904 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),Z5339,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3203 126),(R Z6267 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z618,(R Z4357 u86 86),Z7402,Z618⟩,⟨Z1584,Z5001,Z1584,Z1584⟩,⟨Z2476,(R (R Z5457 u86 86) u93 93),Z2476,Z2476⟩,⟨Z3455,(R Z6770 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z159,Z3710,Z6946,Z159⟩,⟨Z985,Z4672,Z7599,Z985⟩,⟨Z1882,(R (R Z5130 u78 78) u102 102),Z1882,Z1882⟩,⟨(R u120 Z2666 120),(R (R Z5626 u90 90) u102 102),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z329,Z3889,(R Z7112 u88 88),Z329⟩,⟨Z1154,Z4814,Z1154,Z1154⟩,⟨(R u120 Z2095 120),(R Z5242 u90 90),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2960,Z5854,Z2960,Z2960⟩⟩,⟨⟨Z472,(R Z4166 u78 78),(R Z7300 u16 16),Z472⟩,⟨(R Z1333 u28 28),Z4925,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2277 107),(R (R Z5365 u93 93) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3258 u128 128),Z6344,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,Z4404,(R Z7426 u88 88),Z724⟩,⟨Z1616,Z5037,Z1616,Z1616⟩,⟨(R u113 Z2508 113),(R Z5488 u86 86),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z6801,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6814,(R u1 Z8 1)⟩,⟨Z750,(R Z4422 u90 90),(R Z7431 u88 88),Z750⟩,⟨(R u96 Z1654 96),Z5046,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2514 113),(R Z5496 u86 86),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3718,(R Z6959 u88 88),Z172⟩,⟨Z992,Z4708,Z7606,Z992⟩,⟨Z1887,(R Z5137 u78 78),Z1887,Z1887⟩,⟨(R u120 Z2673 120),(R Z5633 u90 90),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z334,Z3988,Z7139,Z334⟩,⟨Z1159,Z4820,Z1159,Z1159⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5252,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2970,(R Z5967 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z483,(R Z4194 u86 86),(R (R Z7308 u16 16) u88 88),Z483⟩,⟨(R Z1383 u28 28),Z4936,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R Z5382 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3270 64),(R Z6402 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z6863,(R u65 Z31 65)⟩,⟨(R u96 Z813 96),(R Z4451 u90 90),Z7484,(R u96 Z813 96)⟩,⟨Z1771,(R (R Z5073 u78 78) u86 86),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z5527,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3763,(R Z6980 u88 88),Z194⟩,⟨(R u92 Z1030 92),(R (R Z4753 u78 78) u86 86),(R Z7656 u88 88),(R u92 Z1030 92)⟩,⟨Z1962,(R (R Z5171 u78 78) u102 102),Z1962,Z1962⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z5681 u102 102),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z356,(R Z4050 u78 78),(R Z7184 u16 16),Z356⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨Z2206,Z5295,Z2206,Z2206⟩,⟨(R u107 Z3035 107),Z6065,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4258,(R (R Z7332 u16 16) u88 88),(R u107 Z542 107)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R Z4959 u86 86),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u109 Z2322 109),(R (R Z5420 u86 86) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z6569,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z6910,(R u65 Z65 65)⟩,⟨Z898,Z4510,Z7519,Z898⟩,⟨(R u107 Z1827 107),(R (R (R Z5094 u78 78) u86 86) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z5572,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z3820,Z7025,Z249⟩,⟨(R Z1094 u93 93),(R Z4773 u93 93),Z7707,(R Z1094 u93 93)⟩,⟨Z2032,Z5199,Z2032,Z2032⟩,⟨(R u120 Z2819 120),(R (R Z5731 u93 93) u102 102),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z383,(R Z4080 u93 93),Z7219,Z383⟩,⟨Z1254,(R Z4880 u102 102),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z5324 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),(R Z6236 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4336 u86 86),(R Z7371 u16 16),(R u92 Z594 92)⟩,⟨Z1487,(R (R Z4983 u90 90) u102 102),Z1487,Z1487⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5442 u86 86) u90 90),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3413,Z6742,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R Z6930 u16 16),(R u65 Z116 65)⟩,⟨Z954,Z4612,(R Z7573 u88 88),Z954⟩,⟨Z1862,(R (R Z5115 u78 78) u90 90),Z1862,Z1862⟩,⟨(R Z2649 u56 56),(R (R Z5601 u90 90) u93 93),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z300,Z3866,(R Z7070 u88 88),Z300⟩,⟨Z1111,(R (R Z4800 u86 86) u90 90),Z1111,Z1111⟩,⟨Z2064,(R Z5221 u86 86),Z2064,Z2064⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z5817 u102 102),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4138 u78 78) u90 90),Z7263,(R u65 Z440 65)⟩,⟨Z1314,(R Z4909 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2250 43),(R Z5345 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6300,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4368 u86 86),Z7412,(R u45 Z634 45)⟩,⟨Z1589,(R Z5007 u93 93),Z1589,Z1589⟩,⟨(R Z2486 u128 128),(R (R Z5473 u86 86) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3463,Z6780,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z6824 u88 88),(R u65 Z19 65)⟩,⟨Z764,(R Z4434 u90 90),Z7437,Z764⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5507 u86 86),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z3724,Z6964,Z179⟩,⟨Z999,Z4735,Z7614,Z999⟩,⟨(R u45 Z1892 45),(R (R Z5145 u78 78) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),(R Z5640 u90 90),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z341,(R Z3998 u90 90),Z7146,Z341⟩,⟨Z1166,(R Z4826 u90 90),Z1166,Z1166⟩,⟨Z2155,(R (R Z5260 u93 93) u102 102),Z2155,Z2155⟩,⟨(R u126 Z2983 126),Z5997,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4206,(R Z7315 u16 16),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1388 92),Z4943,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2308 45),Z5389,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3317,Z6416,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6872,(R u1 Z36 1)⟩,⟨(R Z825 u78 78),(R Z4466 u90 90),Z7497,(R Z825 u78 78)⟩,⟨(R Z1779 u102 102),(R Z5079 u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z5534 u93 93) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,Z7001,(R u1 Z206 1)⟩,⟨Z1042,(R (R Z4757 u78 78) u93 93),(R Z7661 u88 88),Z1042⟩,⟨Z1969,(R Z5177 u78 78),Z1969,Z1969⟩,⟨(R u126 (R u120 Z2762 120) 126),Z5693,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z363,Z4060,(R Z7190 u88 88),Z363⟩,⟨(R Z1197 u88 88),(R Z4850 u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2214 43),Z5304,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),Z6088,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R (R Z7337 u16 16) u88 88),(R u107 Z551 107)⟩,⟨(R u96 (R u92 Z1457 92) 96),(R Z4965 u86 86),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u109 Z2326 109),(R Z5425 u86 86),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3366,Z6714,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z6917 u16 16),(R u65 Z69 65)⟩,⟨Z907,(R Z4528 u93 93),Z7533,Z907⟩,⟨Z1838,(R (R Z5099 u78 78) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z5580,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3830,(R Z7053 u16 16),Z262⟩,⟨Z1099,(R Z4784 u86 86),Z7776,Z1099⟩,⟨Z2046,Z5205,Z2046,Z2046⟩,⟨(R u120 Z2823 120),(R Z5742 u93 93),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z390,Z4100,(R Z7227 u88 88),Z390⟩,⟨Z1270,Z4888,Z1270,Z1270⟩,⟨(R u107 Z2238 107),(R Z5329 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R (R Z6246 u16 16) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4340 u86 86) u102 102),(R Z7377 u16 16),(R u92 Z603 92)⟩,⟨Z1524,(R Z4988 u90 90),Z1524,Z1524⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5447 u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,Z6755,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z6935,(R u65 Z128 65)⟩,⟨Z960,(R Z4628 u102 102),Z7579,Z960⟩,⟨Z1873,(R (R Z5120 u78 78) u90 90),Z1873,Z1873⟩,⟨(R Z2653 u56 56),(R (R Z5607 u90 90) u93 93),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z309,Z3881,(R Z7095 u88 88),Z309⟩,⟨Z1115,(R (R Z4805 u86 86) u102 102),Z1115,Z1115⟩,⟨Z2082,Z5234,Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R Z5827 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4144 u78 78),Z7269,Z459⟩,⟨Z1324,(R Z4914 u78 78),Z1324,Z1324⟩,⟨(R u107 Z2270 107),(R Z5351 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3213 64),Z6308,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z688,Z4376,Z7417,Z688⟩,⟨(R u96 Z1603 96),Z5024,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2493 49),(R Z5478 u86 86),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,Z6788,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,Z6849,(R u65 Z23 65)⟩,⟨Z774,(R Z4442 u90 90),Z7454,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R Z5513 u90 90) u102 102),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3739,(R Z6971 u88 88),Z185⟩,⟨Z1008,Z4739,(R Z7635 u88 88),Z1008⟩,⟨(R u109 Z1931 109),(R Z5159 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z5651 u90 90),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,(R Z4008 u93 93),(R Z7174 u16 16),Z347⟩,⟨Z1185,(R Z4831 u90 90),Z1185,Z1185⟩,⟨Z2178,(R Z5267 u93 93),Z2178,Z2178⟩,⟨Z2999,Z6033,Z2999,Z2999⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4224 u102 102),(R Z7323 u16 16),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1394 92),Z4949,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2313 109),Z5400,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3322,Z6442,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z6893,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4480,(R Z7506 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z5083 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z5541 u93 93),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7005,(R u65 Z226 65)⟩,⟨Z1063,(R Z4762 u78 78),(R Z7667 u88 88),Z1063⟩,⟨Z2003,(R Z5184 u78 78),Z2003,Z2003⟩,⟨Z2807,Z5701,Z2807,Z2807⟩⟩,⟨⟨Z372,Z4068,Z7198,Z372⟩,⟨Z1204,(R Z4856 u93 93),Z1204,Z1204⟩,⟨(R u43 Z2224 43),(R (R Z5314 u86 86) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3057 64),Z6137,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z559,(R Z4314 u86 86),(R (R Z7341 u16 16) u88 88),Z559⟩,⟨Z1467,Z4970,Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R (R Z5431 u86 86) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3388,(R Z6719 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z6921 u16 16),Z88⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4542 u93 93),Z7543,(R (R Z931 u86 86) u90 90)⟩,⟨Z1844,(R (R Z5104 u78 78) u93 93),Z1844,Z1844⟩,⟨(R u113 Z2612 113),(R (R Z5590 u90 90) u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3849,(R Z7059 u16 16),Z270⟩,⟨Z1103,(R Z4788 u93 93),Z7787,Z1103⟩,⟨Z2050,(R Z5210 u86 86),Z2050,Z2050⟩,⟨(R u120 Z2867 120),(R Z5790 u102 102),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4111,(R Z7233 u88 88),(R Z400 u88 88)⟩,⟨Z1296,Z4895,Z1296,Z1296⟩,⟨Z2242,Z5334,Z2242,Z2242⟩,⟨(R u126 Z3193 126),(R Z6263 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4348 u86 86),Z7398,(R u92 Z610 92)⟩,⟨(R (R Z1541 u32 32) u62 62),Z4996,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5453 u86 86),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3451,(R Z6764 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3688,Z6942,Z146⟩,⟨Z981,Z4652,Z7586,Z981⟩,⟨Z1877,(R (R Z5126 u78 78) u90 90),Z1877,Z1877⟩,⟨(R u120 Z2661 120),(R Z5620 u90 90),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z320,Z3885,Z7104,Z320⟩,⟨Z1151,(R Z4810 u86 86),Z1151,Z1151⟩,⟨(R u120 Z2092 120),(R (R Z5239 u90 90) u102 102),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2942,Z5840,Z2942,Z2942⟩⟩,⟨⟨Z469,(R (R Z4160 u78 78) u102 102),(R Z7296 u16 16),Z469⟩,⟨(R Z1328 u28 28),(R Z4920 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2274 107),Z5357,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3250,Z6332,Z3250,Z3250⟩⟩,⟨⟨(R Z695 u16 16),(R Z4392 u102 102),Z7421,(R Z695 u16 16)⟩,⟨(R u96 Z1607 96),(R Z5033 u102 102),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2505 49),(R (R Z5483 u86 86) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z6797,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,Z6853,(R u65 Z27 65)⟩,⟨(R u96 Z809 96),(R Z4447 u90 90),Z7459,(R u96 Z809 96)⟩,⟨Z1746,(R Z5067 u78 78),Z1746,Z1746⟩,⟨(R u49 Z2526 49),(R Z5518 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,Z3759,(R Z6976 u88 88),Z190⟩,⟨(R u92 Z1023 92),Z4748,(R Z7652 u88 88),(R u92 Z1023 92)⟩,⟨Z1955,(R (R Z5165 u78 78) u102 102),Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R Z5660 u93 93),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z351,Z4032,(R Z7179 u16 16),Z351⟩,⟨Z1189,(R Z4837 u90 90),Z1189,Z1189⟩,⟨Z2202,(R Z5287 u102 102),Z2202,Z2202⟩,⟨(R u43 Z3018 43),Z6042,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4244,(R Z7327 u16 16),(R u43 Z522 43)⟩,⟨Z1399,(R Z4954 u86 86),Z1399,Z1399⟩,⟨(R u109 Z2317 109),Z5409,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R Z6461 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,Z6904,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4494,Z7513,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R Z5563 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,Z7010,(R u65 Z233 65)⟩,⟨(R (R Z1089 u86 86) u93 93),Z4768,(R Z7683 u88 88),(R (R Z1089 u86 86) u93 93)⟩,⟨Z2017,Z5194,Z2017,Z2017⟩,⟨(R Z2812 u56 56),(R Z5724 u93 93),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4072 u90 90),Z7209,(R Z378 u16 16)⟩,⟨(R Z1224 u56 56),Z4873,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u107 Z2228 107),(R (R Z5319 u86 86) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u92 Z3093 92),Z6176,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4322 u86 86),(R Z7351 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨Z1472,Z4978,Z1472,Z1472⟩,⟨(R u45 Z2336 45),(R (R Z5436 u86 86) u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3397,Z6726,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R Z6926 u16 16),(R u1 Z100 1)⟩,⟨Z936,(R Z4592 u102 102),(R Z7569 u88 88),Z936⟩,⟨Z1853,(R Z5109 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z5595 u90 90),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3860,(R Z7063 u16 16),(R (R Z296 u86 86) u102 102)⟩,⟨Z1107,Z4794,Z1107,Z1107⟩,⟨Z2056,(R Z5215 u86 86),Z2056,Z2056⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z5802,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4128 u78 78),Z7246,(R Z405 u88 88)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4905 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z5340 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3204 126),(R Z6280 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4358 u86 86),Z7403,(R u45 Z622 45)⟩,⟨Z1585,(R Z5003 u93 93),Z1585,Z1585⟩,⟨Z2479,(R (R Z5458 u86 86) u93 93),Z2479,Z2479⟩,⟨Z3456,(R Z6771 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3712,(R Z6947 u88 88),Z160⟩,⟨Z986,Z4676,Z7600,Z986⟩,⟨Z1883,(R Z5131 u78 78),Z1883,Z1883⟩,⟨(R u120 Z2667 120),(R (R Z5627 u90 90) u102 102),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z330,Z3890,(R Z7115 u88 88),Z330⟩,⟨Z1155,(R Z4815 u93 93),Z1155,Z1155⟩,⟨(R Z2097 u102 102),(R Z5244 u90 90),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2962,Z5856,Z2962,Z2962⟩⟩,⟨⟨Z474,(R Z4168 u78 78),(R Z7301 u16 16),Z474⟩,⟨Z1360,(R Z4926 u93 93),Z1360,Z1360⟩,⟨Z2294,(R Z5367 u93 93),Z2294,Z2294⟩,⟨(R Z3260 u128 128),Z6350,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4410,(R Z7427 u88 88),(R Z746 u16 16)⟩,⟨Z1617,Z5039,Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R Z5489 u86 86),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z6806 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39312 ok39312)
