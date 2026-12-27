import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s40772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001663) (lf 9445525690541763067942) (lf 57349)) (node (lf 88253503491431971867082756) (lf 107215269232704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101717107957911) (lf 86869472280606) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 950363986388828202) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 92918464454791) (lf 3162411) (lf 8560090987698906873904) (lf 92918464454791)) (node (lf 128104447402121) (lf 7084333429808762830864) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911211163) (lf 954857684640104492) (lf 105015911211163) (lf 105015911211163)) (node (lf 778333) (lf 8707628889501600137224) (lf 778333) (lf 778333))) (node (node (lf 113810124955783) (lf 3375445) (lf 7674701319752812838968) (lf 113810124955783)) (node (lf 26941189316623) (lf 7084306412609045069848) (lf 26941189316623) (lf 26941189316623)) (node (lf 8657575997) (lf 1008901982096457774) (lf 8657575997) (lf 8657575997)) (node (lf 15369543845) (lf 1062927584633257998) (lf 15369543845) (lf 15369543845))) (node (node (lf 12282159239) (lf 107212584681496) (lf 12282159239) (lf 12282159239)) (node (lf 97318390276241) (lf 6420223629252828135454) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107668906121) (lf 954865383637680186) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976881) (lf 7010528450110397169700) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1597575) (lf 17248821441) (lf 8560145025396877279270) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 123158389522528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9076653869361651826838) (lf 783718697629237288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1153037515432656952) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 1153018270220517424) (lf 7379454313395251101828)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297))) (node (node (lf 5435957257) (lf 3195235) (lf 936853181466918972) (lf 5435957257)) (node (lf 105015240155307) (lf 774702706844860440) (lf 105015240155307) (lf 105015240155307)) (node (lf 1613893) (lf 105561169854516) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9002749779680795328532) (lf 1908841) (lf 1908841))) (node (node (lf 7969822186296669536392) (lf 878301993499017246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 92487031319405306755432466) (lf 774706002426953758) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344827939109294114947140) (lf 1008911877701107776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8657707057) (lf 6789203550022498926628) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 1220741) (lf 3293449) (lf 828755793951522858) (lf 1220741)) (node (lf 1035927981128999046) (lf 6346391609265000529936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 31339638497305) (lf 7379535391378320605224) (lf 31339638497305) (lf 31339638497305)) (node (lf 581655) (lf 7674485120582419595272) (lf 581655) (lf 581655))) (node (node (lf 11611021451) (lf 3162431) (lf 9003056039848619868208) (lf 11611021451)) (node (lf 1053937981860438154) (lf 864770301345923088) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 106115691405487) (lf 954857687056285740) (lf 106115691405487) (lf 106115691405487)) (node (lf 942187) (lf 9445615746041636225032) (lf 942187) (lf 942187))) (node (node (lf 3422724115) (lf 3506545) (lf 1071984262045827132) (lf 3422724115)) (node (lf 131404458746023) (lf 7379517368183718068248) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 837769594302578742) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 8707655917696434176020) (lf 1925227) (lf 1925227))) (node (node (lf 1302559) (lf 107213658980392) (lf 1302559) (lf 1302559)) (node (lf 33538661834773) (lf 900806791724957726) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967695) (lf 954876378753957966) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528305913909) (lf 1044925280483246116) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 31338833158153) (lf 7084306408210998558736) (lf 31338833158153) (lf 31338833158153)) (node (lf 864792845495894168) (lf 927833890268758056) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 8707601867903835865096) (lf 5973385289) (lf 5973385289))) (node (node (lf 81605370723245044590043146) (lf 3293509) (lf 1071954575231516722) (lf 81605370723245044590043146)) (node (lf 11879686315) (lf 6420178589958019465240) (lf 11879686315) (lf 11879686315)) (node (lf 12819292335) (lf 7084387489496965791790) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 6494019603950962294798) (lf 7047258181) (lf 7047258181))) (node (node (lf 14295441557) (lf 3383707) (lf 9445669822222513602628) (lf 14295441557)) (node (lf 3288719377) (lf 864774699392434200) (lf 3288719377) (lf 3288719377)) (node (lf 99135754527527676485877768) (lf 1008906380142968886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 1071938082557100052) (lf 1957999) (lf 1957999))) (node (node (lf 6510092319) (lf 109964249595956) (lf 6510092319) (lf 6510092319)) (node (lf 93091568025198314593337364) (lf 7822257243650597011486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 950357387842568212) (lf 5436465225) (lf 5436465225)) (node (lf 70926621122617) (lf 8781695104366632828964) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 155655) (lf 17181884606) (lf 828753594928267302) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 135802505339063) (lf 1008893186003435550) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329751184) (lf 1062965521945559082) (lf 123159329751184) (lf 123159329751184))) (node (node (lf 110512261111943) (lf 3309867) (lf 7231952435987167510576) (lf 110512261111943)) (node (lf 128105521160357) (lf 8264925050528321617936) (lf 128105521160357) (lf 128105521160357)) (node (lf 104466155389082) (lf 7084369473998944649260) (lf 104466155389082) (lf 104466155389082)) (node (lf 1007691) (lf 7231916385199915925512) (lf 1007691) (lf 1007691))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 7674728341350577111096) (lf 7600770206283894702214)) (node (lf 34637770743847) (lf 8264898033328603856920) (lf 34637770743847) (lf 34637770743847)) (node (lf 96718788228421268288241712) (lf 100060658843700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 8560226076996030562318) (lf 7047274567) (lf 7047274567))) (node (node (lf 3825410069) (lf 900803493190197272) (lf 3825410069) (lf 3825410069)) (node (lf 797232803100295312) (lf 7379454321087469649950) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8657952849) (lf 8707628904894762926116) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 873778601320824964) (lf 3219847) (lf 792726996932493354) (lf 873778601320824964)) (node (lf 100617059377319) (lf 6420151563962208682000) (lf 100617059377319) (lf 100617059377319)) (node (lf 31339772813353) (lf 783718702192640040) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 127557509644348) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1138699) (lf 3424567) (lf 8707718983484380266544) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8264961079325340647440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356211759) (lf 7600959372857044434988) (lf 35738356211759) (lf 35738356211759)) (node (lf 106390194929471084095537232) (lf 936823494652952584) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9731956873) (lf 3178857) (lf 936856480001851452) (lf 9731956873)) (node (lf 97318524477583) (lf 783709903146827800) (lf 97318524477583) (lf 97318524477583)) (node (lf 97926681079912863791333380) (lf 116553870311476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032745) (lf 747678906030800916) (lf 8121032745) (lf 8121032745))) (node (node (lf 3959676955) (lf 107212987531294) (lf 3959676955) (lf 3959676955)) (node (lf 133602945163411) (lf 774706005379743774) (lf 133602945163411) (lf 133602945163411)) (node (lf 12249124504285601153092) (lf 109959216463944) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380159482921353264) (lf 9445534696641506197540) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 8707691958588081111082) (lf 13221666949)) (node (lf 31338833174565) (lf 6862900443329807499280) (lf 31338833174565) (lf 31338833174565)) (node (lf 66524816023593) (lf 837761897721184296) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 666607515668217864) (lf 1777863) (lf 1777863))) (node (node (lf 1417361) (lf 3350935) (lf 9445795912016963928112) (lf 1417361)) (node (lf 26941055131685) (lf 8265042144118633463824) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691372703) (lf 864786790262145070) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885))) (node (node (lf 12013756563) (lf 3309941) (lf 1099008059235991612) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 819738703118647320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15503777927) (lf 7822284278442500816950) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 7231925398996240449556) (lf 16040960235) (lf 16040960235))) (node (node (lf 105014032031887) (lf 1008913530458210348) (lf 105014032031887) (lf 105014032031887)) (node (lf 64324987412501) (lf 1008893184392462366) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532684431) (lf 950352988990685192) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662549) (lf 1153011673150750756) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1122313) (lf 3178789) (lf 8781587021274110623786) (lf 1122313)) (node (lf 57728186064937) (lf 756683910288834576) (lf 57728186064937) (lf 57728186064937)) (node (lf 864792845495894168) (lf 783720896652492844) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120967257) (lf 6494001586253917896712) (lf 8120967257) (lf 8120967257))) (node (node (lf 96216999387275) (lf 3424585) (lf 8560172053591711318066) (lf 96216999387275)) (node (lf 15906218155) (lf 7084261376612771282968) (lf 15906218155) (lf 15906218155)) (node (lf 1581121) (lf 7600923345159537033262) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9445498655749859262478) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 878294295977984016) (lf 8707908152260916215888) (lf 1237015)) (node (lf 3288702993) (lf 8265042148516679974936) (lf 3288702993) (lf 3288702993)) (node (lf 110514274869385) (lf 7822284280641524072506) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 9445777882225291624468) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6510092305) (lf 123158389325876) (lf 6510092305) (lf 6510092305)) (node (lf 34638441930803) (lf 864777994974527518) (lf 34638441930803) (lf 34638441930803)) (node (lf 5436465169) (lf 950356289404665892) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943288) (lf 6494019617145101828134) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 548883) (lf 2105473) (lf 855775192826740774) (lf 548883)) (node (lf 125355869667493) (lf 954873085252239432) (lf 125355869667493) (lf 125355869667493)) (node (lf 100617327796375) (lf 6862963506918730334248) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 116010288382000) (lf 696403) (lf 696403))) (node (node (lf 110511187370117) (lf 3522863) (lf 8781478938181588418608) (lf 110511187370117)) (node (lf 128104984289417) (lf 864770297587728400) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738222026797) (lf 819749698234925100) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 9002803816279254106120) (lf 1663131) (lf 1663131))) (node (node (lf 1187857) (lf 3318163) (lf 9002947957855609290808) (lf 1187857)) (node (lf 61027123585067) (lf 6715389545532692463640) (lf 61027123585067) (lf 61027123585067)) (node (lf 141300197695665) (lf 864793387331960884) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 6272631656766815633428) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462613) (lf 1008889885857439768) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 5302231115) (lf 954868679756578880) (lf 5302231115) (lf 5302231115)) (node (lf 7315726417) (lf 792723698397610020) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8560081977201117233194) (lf 4630585349)) (node (lf 127005875314855) (lf 7084234350616960499728) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953558553) (lf 900812289283096616) (lf 35737953558553) (lf 35737953558553)) (node (lf 972894631594852500) (lf 140751649374268) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 1400971) (lf 3211577) (lf 8560172052492199690288) (lf 1400971)) (node (lf 96218878664843) (lf 7822257235954015617040) (lf 96218878664843) (lf 96218878664843)) (node (lf 34638576148511) (lf 927836086473424940) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181712592) (lf 1098953083654209544) (lf 17181712592) (lf 17181712592))) (node (node (lf 114908697059465) (lf 3342697) (lf 1098986069003108412) (lf 114908697059465)) (node (lf 131403519221903) (lf 864774695634239512) (lf 131403519221903) (lf 131403519221903)) (node (lf 117111478853765) (lf 113257751363636) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 7231889370199221420052) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1532059) (lf 1008893184392585246) (lf 1532059) (lf 1532059)) (node (lf 133053122240658) (lf 7084333437505344225310) (lf 133053122240658) (lf 133053122240658)) (node (lf 61028197523471) (lf 954873080219074632) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679219) (lf 8560118002699601379364) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 936842186350624810) (lf 2617319431)) (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 94300641436780481776877608) (lf 7822284270745919422504) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 43431850270731) (lf 3473729) (lf 7674674294856513683506) (lf 43431850270731)) (node (lf 59926403964965) (lf 1008885487811264528) (lf 59926403964965) (lf 59926403964965)) (node (lf 12953575583) (lf 954858784151732270) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 666610814203101198) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3424633) (lf 1153055653616320572) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 7822257240352062128152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259986953) (lf 900819989085880374) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 828743699323617300) (lf 16040943787) (lf 16040943787))) (node (node (lf 104464276209806) (lf 878307492130979886) (lf 104464276209806) (lf 104464276209806)) (node (lf 31339638464533) (lf 7379517371482252951582) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416623758) (lf 950373879711924232) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147507) (lf 8560172045895129923620) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 9445777894319919530026) (lf 40134926082057)) (node (lf 101716168335525) (lf 6862963493724590800912) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638710399019) (lf 783720898263105580) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901657) (lf 7674593206973476683784) (lf 8120901657) (lf 8120901657))) (node (node (lf 113809185431687) (lf 3440973) (lf 855785088431390776) (lf 113809185431687)) (node (lf 15906218149) (lf 7822131139562495524888) (lf 15906218149) (lf 15906218149)) (node (lf 35738356228145) (lf 7600959373956556062766) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 8707655914397899292686) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893331) (lf 878307490117713936) (lf 9445795929609149972560) (lf 10268893331)) (node (lf 91880723694654925561987088) (lf 1008889885857775640) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311039013061) (lf 7822320309438543102010) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911055) (lf 747687702123823140) (lf 16040911055) (lf 16040911055))) (node (node (lf 303139) (lf 107214598144054) (lf 303139) (lf 303139)) (node (lf 65424767508519) (lf 864777997927317534) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 1044951123033391140) (lf 6510223437) (lf 6510223437)) (node (lf 113643749955257345633878072) (lf 6567833615037838524454) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 1062940778772791334) (lf 1204357)) (node (lf 1368103) (lf 123158389325900) (lf 1368103) (lf 1368103)) (node (lf 7010591510958326464662) (lf 7600833269868454576168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1098994319367241776) (lf 1728659) (lf 1728659))) (node (node (lf 110512261177481) (lf 3162419) (lf 1044931877553012784) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 954842291477315600) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11658630518499585720364) (lf 837764096744439852) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241820749) (lf 9002812823478508863496) (lf 6241820749) (lf 6241820749))) (node (node (lf 3288473615) (lf 3473761) (lf 9003074058645175894072) (lf 3288473615)) (node (lf 61026049777679) (lf 774702703892070424) (lf 61026049777679) (lf 61026049777679)) (node (lf 565315) (lf 105558217064500) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 738671706776043540) (lf 16040911015) (lf 16040911015))) (node (node (lf 119309428007049) (lf 878294296917508126) (lf 119309428007049) (lf 119309428007049)) (node (lf 63225878470707) (lf 6715389548831227346974) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 7315529777) (lf 8560081973902582349860) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1122437) (lf 3547567) (lf 6789203553321033809962) (lf 1122437)) (node (lf 127005875298439) (lf 7822104113566684741648) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524279136281) (lf 7379517376979811090472) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 6051171642093026263048) (lf 729159) (lf 729159))) (node (node (lf 13624270987) (lf 3178813) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 102816082649227) (lf 864770298393133072) (lf 102816082649227) (lf 102816082649227)) (node (lf 11732417495893935570990) (lf 7822347323339725979692) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 942181) (lf 7674728314962298044424) (lf 942181) (lf 942181))) (node (node (lf 14027202705) (lf 3408241) (lf 1071971067906097212) (lf 14027202705)) (node (lf 105015105904783) (lf 954846689523826712) (lf 105015105904783) (lf 105015105904783)) (node (lf 8412670170696942895236) (lf 7084387493895012302902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 9002776801278559600660) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12550627475) (lf 878307491728326696) (lf 12550627475) (lf 12550627475)) (node (lf 31339638579237) (lf 783713204634501150) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 1008922871206674508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1108019665060905138) (lf 9445561718239270469668) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 1098971775351881770) (lf 11208302727)) (node (lf 57727112241161) (lf 6420223621556246741008) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115288719529) (lf 8265042157312772997160) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023575) (lf 7010501413119470108680) (lf 2023575) (lf 2023575))) (node (node (lf 43433863553039) (lf 3178821) (lf 855781789896507442) (lf 43433863553039)) (node (lf 59927477755949) (lf 954842293893496848) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911243935) (lf 7084369475098456277038) (lf 105015911243935) (lf 105015911243935)) (node (lf 1089999768121016514) (lf 7674584203072756809742) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10268876947) (lf 3539321) (lf 9445777905315035807806) (lf 10268876947)) (node (lf 26941189333009) (lf 864774696439644184) (lf 26941189333009) (lf 26941189333009)) (node (lf 57729259970569) (lf 7822347328837284118582) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 882786895388966932) (lf 7315497005) (lf 7315497005))) (node (node (lf 4362330137) (lf 1008913530592428078) (lf 4362330137) (lf 4362330137)) (node (lf 64325524299813) (lf 819742001653530654) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412365) (lf 116008006680590) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655)))) (node (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 9445804915917683802154) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 774698308798349328) (lf 97318121824393) (lf 97318121824393)) (node (lf 94905178124558541550665770) (lf 783720901215895596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 765686707470549000) (lf 15101272265) (lf 15101272265))) (node (node (lf 96217938911371) (lf 3440975) (lf 1062950674377441336) (lf 96217938911371)) (node (lf 34637904994347) (lf 6420223625954293252120) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362575929) (lf 95665565302830) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 828740400788733966) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546515) (lf 107212048367632) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 8265096191712208519192) (lf 106114751783081) (lf 106114751783081)) (node (lf 128106595131529) (lf 1008908577555447866) (lf 128106595131529) (lf 128106595131529)) (node (lf 1076488969238724782) (lf 8781397866791225835556) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 93696104730989123407855638) (lf 8265042151815214858270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 950356289807319082) (lf 5436416017) (lf 5436416017)) (node (lf 2097388) (lf 7674638259462424887334) (lf 2097388) (lf 2097388)))))) (node (node (node (node (node (lf 90117) (lf 17248936127) (lf 6789203551122010554406) (lf 90117)) (node (lf 88255274414894044227608610) (lf 927847081589628992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 135802102669491) (lf 8265069173412979130398) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 950367284923760682) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110510650499207) (lf 3195179) (lf 9445534703238575964208) (lf 110510650499207)) (node (lf 101716705222821) (lf 7379481334988652527632) (lf 101716705222821) (lf 101716705222821)) (node (lf 102816351084699) (lf 1008900880973856812) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 6789194527430081380360) (lf 761931) (lf 761931))) (node (node (lf 113811198697607) (lf 3391829) (lf 8560145035292481929272) (lf 113811198697607)) (node (lf 61026184060967) (lf 7379454317788934766616) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362543153) (lf 837769590141796404) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041038983332) (lf 1071934784022216718) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6715326495144419672198) (lf 878304192119652376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 756691602306826270) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443769540) (lf 1008908579166224442) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8657952873) (lf 7231889378995314442276) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1204363) (lf 17248821441) (lf 8560226090190170095654) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 5829855753602429288464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076653868811560468630) (lf 6715398561528040243240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 116011227922492) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 7379454317793297612932) (lf 3522869) (lf 7231979457584931782704) (lf 7379454317793297612932)) (node (lf 32438747504683) (lf 7379517363785671557136) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244535) (lf 8265006130714777223212) (lf 35738356244535) (lf 35738356244535)) (node (lf 8657838173) (lf 8781478916191355863048) (lf 8657838173) (lf 8657838173))) (node (node (lf 44533509398537) (lf 3228003) (lf 1062953972912341052) (lf 44533509398537)) (node (lf 97318524510351) (lf 783709901536215064) (lf 97318524510351) (lf 97318524510351)) (node (lf 46734412161093) (lf 1008916274136809524) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032807) (lf 9445471637450629873684) (lf 8121032807) (lf 8121032807))) (node (node (lf 972878684850667656) (lf 878304192522305566) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 92487031319406406267060242) (lf 7600833264370896437278) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12249052440094493458500) (lf 927851479636213832) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13577380159482921549904) (lf 801730897652367396) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 1351813) (lf 3326217) (lf 7010591503803715354666) (lf 1351813)) (node (lf 1035927981531652230) (lf 6420178585559972954128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66524279119913) (lf 837761894768394280) (lf 66524279119913) (lf 66524279119913)) (node (lf 974871) (lf 8559928836122088685576) (lf 974871) (lf 974871))) (node (node (lf 1417355) (lf 3211583) (lf 9445777897618454413360) (lf 1417355)) (node (lf 1053944578930204810) (lf 900799095412162576) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 106115691405471) (lf 1008900882584829996) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3178869) (lf 1099005860212703292) (lf 10134659219)) (node (lf 131403384938639) (lf 819738700165857304) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 7379562420672666271798) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 6789203541226405904404) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563215) (lf 878307491996762156) (lf 2080563215) (lf 2080563215)) (node (lf 64325524299827) (lf 86866519293982) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717255) (lf 1008919574282502222) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 1062939679261163556) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 11208417415) (lf 3244321) (lf 8707746001783609655338) (lf 11208417415)) (node (lf 57728185999397) (lf 7379454313390888255504) (lf 57728185999397) (lf 57728185999397)) (node (lf 105565532897448) (lf 8265096200508301541416) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901717) (lf 8781388844198808289288) (lf 8120901717) (lf 8120901717))) (node (node (lf 81605370723245044590043142) (lf 3342661) (lf 1098976173398392882) (lf 81605370723245044590043142)) (node (lf 130304007577771) (lf 711652307498156056) (lf 130304007577771) (lf 130304007577771)) (node (lf 12819292319) (lf 7379535394676855488558) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 765690006005432334) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 3342721) (lf 8707908145663846449220) (lf 117108257235077)) (node (lf 35737416605737) (lf 900803493458673688) (lf 35737416605737) (lf 35737416605737)) (node (lf 99135754527527676485861384) (lf 7379562422871689527354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960527) (lf 1098959680723976212) (lf 7449960527) (lf 7449960527))) (node (node (lf 4362280977) (lf 13086851124) (lf 4362280977) (lf 4362280977)) (node (lf 93091568007182266614972436) (lf 8264979101420431556638) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 44535523123217) (lf 801722103908155412) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306077753) (lf 8781713118765142343716) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 548871) (lf 17181819070) (lf 7674674288259443916838) (lf 548871)) (node (lf 95119098552453) (lf 107215269593152) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107859607) (lf 6420241649148895789096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 1071972721200316458) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 84122371432581) (lf 3326251) (lf 7674674293757002055728) (lf 84122371432581)) (node (lf 128104447385737) (lf 783705508053106704) (lf 128104447385737) (lf 128104447385737)) (node (lf 102816283967642) (lf 819749695282135084) (lf 102816283967642) (lf 102816283967642)) (node (lf 1007643) (lf 7674638242969750470664) (lf 1007643) (lf 1007643))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 9445615772429915291704) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 756688308335345688) (lf 25841409253391) (lf 25841409253391)) (node (lf 106115691389105) (lf 954863182198259764) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 8707800029585975410702) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 31337759285257) (lf 31337759285257)) (node (lf 864788446912544912) (lf 756691603917439006) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8560262142083443769480) (lf 8265042170506912530496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657952817) (lf 9445498667844487168036) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7010555475006696325162) (lf 1089541)) (node (lf 96218610196615) (lf 684626311687372816) (lf 96218610196615) (lf 96218610196615)) (node (lf 31339772813337) (lf 819747494782468136) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 129756532932668) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 2885804043) (lf 3506487) (lf 8781505959779352690736) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 819734305072136208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356211743) (lf 7822320301741961707564) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 1044909887320457224) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11879456911) (lf 3211625) (lf 1044942872669356092) (lf 11879456911)) (node (lf 131403519221927) (lf 8264925054926368129048) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115941660810297348) (lf 123151745384500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 6494019607249497178132) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302683) (lf 927848736225869854) (lf 1302683) (lf 1302683)) (node (lf 133603213598867) (lf 783713200071098398) (lf 133603213598867) (lf 133603213598867)) (node (lf 12249124504285802504260) (lf 8265069196502723313736) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13577380159482652917808) (lf 828752495416639524) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 13221798021) (lf 3260687) (lf 9445561721537805353002) (lf 13221798021)) (node (lf 22542605918217) (lf 7084261372214724771856) (lf 22542605918217) (lf 22542605918217)) (node (lf 66524816023577) (lf 7379562412976084877352) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 7674512142180183867400) (lf 2023641) (lf 2023641))) (node (node (lf 1417349) (lf 3375425) (lf 9445804919216218685488) (lf 1417349)) (node (lf 33538393350187) (lf 900799098364952592) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953575607) (lf 900815587817979950) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9445669789237164769288) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 1153051255569743932) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 7084387477402337886232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 7674647256766074994708) (lf 15906726091) (lf 15906726091))) (node (node (lf 105014031999119) (lf 107213927415852) (lf 105014031999119) (lf 105014031999119)) (node (lf 33538930286629) (lf 86869472083998) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074416656582) (lf 950356287525617672) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443547861) (lf 8560145024297365651492) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 9002947950159027896362) (lf 22541666230281)) (node (lf 57727649128457) (lf 6420241635954756255760) (lf 57727649128457) (lf 57727649128457)) (node (lf 105565532782744) (lf 6715398563727063498796) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288921) (lf 6789149491433807593480) (lf 6510288921) (lf 6510288921))) (node (node (lf 113809185431691) (lf 3457353) (lf 9445669812326908952626) (lf 113809185431691)) (node (lf 11879686309) (lf 7379409281792660979736) (lf 11879686309) (lf 11879686309)) (node (lf 35738356260921) (lf 7822284274044454305838) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 792711603769704462) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080579607) (lf 878297594512916496) (lf 8781695128555888640080) (lf 2080579607)) (node (lf 4362477609) (lf 900803496411463704) (lf 4362477609) (lf 4362477609)) (node (lf 128107132035271) (lf 8265006138411358617658) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943823) (lf 6272640672762163413028) (lf 16040943823) (lf 16040943823))) (node (node (lf 1297071879068254224) (lf 13087211572) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 31339772796967) (lf 7600923336363444011038) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 113643749955258445950812216) (lf 765703200144965670) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034785) (lf 882796790993616934) (lf 77978150488493595035746308)) (node (lf 1026915284316102788) (lf 1008916280780783688) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 135801968418983) (lf 7084324435803647606824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 950363986791481392) (lf 1745107) (lf 1745107))) (node (node (lf 110512261111941) (lf 3178801) (lf 855780690384879664) (lf 110512261111941)) (node (lf 128105521160329) (lf 900799095143563280) (lf 128105521160329) (lf 128105521160329)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 14094516378) (lf 9445525674049088651272) (lf 14094516378) (lf 14094516378))) (node (node (lf 1140973577) (lf 3375457) (lf 9445669815625443835960) (lf 1140973577)) (node (lf 61026049810447) (lf 6862963498122637312024) (lf 61026049810447) (lf 61026049810447)) (node (lf 140750441922744) (lf 900822184887795764) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 6493992585651732906004) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715094462601) (lf 1008889885857701912) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439284441139) (lf 756691606870229022) (lf 32439284441139) (lf 32439284441139)) (node (lf 7181279307) (lf 1008911876090331200) (lf 7181279307) (lf 7181279307)) (node (lf 7315726385) (lf 7010555471708161441828) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8707655929791062081578) (lf 2483200005)) (node (lf 127004935774343) (lf 7379382255796850196496) (lf 127004935774343) (lf 127004935774343)) (node (lf 66524816023607) (lf 1008898681950601256) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070630109332) (lf 950373883335802942) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 1663115) (lf 3277113) (lf 8707746005082144538672) (lf 1663115)) (node (lf 129204361732267) (lf 8264979093723850162192) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638576082975) (lf 954857684640301100) (lf 34638576082975) (lf 34638576082975)) (node (lf 140752589619408) (lf 1152996279987961864) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 114910844559503) (lf 3162479) (lf 1153029265336860732) (lf 114910844559503)) (node (lf 105015105904807) (lf 900803493190074392) (lf 105015105904807) (lf 105015105904807)) (node (lf 1026937276696404162) (lf 1008922871206674484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 7674611227969055965204) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 10671579283) (lf 10671579283)) (node (lf 133053390676114) (lf 7379481342685233922078) (lf 133053390676114) (lf 133053390676114)) (node (lf 100949364644900102929465414) (lf 1008916275747618888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 8707691955289546227748) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 1044928579018129450) (lf 2617368583)) (node (lf 57727649128487) (lf 8264852992934283558928) (lf 57727649128487) (lf 57727649128487)) (node (lf 94300641405253634983526424) (lf 8265006128515753967656) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728663) (lf 6567779555349635563528) (lf 1728663) (lf 1728663))) (node (node (lf 17043571204103) (lf 3506497) (lf 8781478939281100046386) (lf 17043571204103)) (node (lf 59927477723179) (lf 79172890886160) (lf 59927477723179) (lf 59927477723179)) (node (lf 105015911309487) (lf 1008901980485484590) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990891) (lf 6272631653468280750094) (lf 1990891) (lf 1990891))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 8560226103384309628990) (lf 10182836929063844724740)) (node (lf 1450033) (lf 8264979098121896673304) (lf 1450033) (lf 1450033)) (node (lf 57729796874309) (lf 954863182198439990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187))) (node (node (lf 104464276177038) (lf 900827139535339566) (lf 104464276177038) (lf 104464276177038)) (node (lf 64325255864357) (lf 819741998700740638) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071970524325265550) (lf 936823495659749384) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147447) (lf 8707745998485074772004) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 8781713122063677227050) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 7084324422609508073488) (lf 92919941079177) (lf 92919941079177)) (node (lf 33539064487979) (lf 7600842279266732589100) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 8560036922513145774088) (lf 15101272277) (lf 15101272277))) (node (node (lf 96217938927759) (lf 3457357) (lf 882806686598266936) (lf 96217938927759)) (node (lf 1062946280693907620) (lf 8264852997332330070040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362592313) (lf 8265042160611307880494) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 9002803819577788989454) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671562903) (lf 900827137522073616) (lf 9445804936808404729936) (lf 10671562903)) (node (lf 97318524526761) (lf 83570937397272) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035269) (lf 8265042167208377647162) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911023) (lf 7010510435711887654948) (lf 16040911023) (lf 16040911023))) (node (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 34638307680295) (lf 900806791993557022) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395921) (lf 1062965521542905892) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248985325) (lf 6789194543922755797030) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1597573) (lf 1729453183464112192) (lf 1071947978161750054) (lf 1597573)) (node (lf 30239724216359) (lf 13087211596) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076653869361651925158) (lf 7822194198753371848744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 116010422599730) (lf 1744981) (lf 1744981))) (node (node (lf 110512261243017) (lf 3195187) (lf 1062946276330930224) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 1008885487811067920) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1423172670715281452) (lf 7379562415175108132908) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 794719) (lf 828737102253850632) (lf 794719) (lf 794719))) (node (node (lf 5435957263) (lf 3490145) (lf 9445795916415010439224) (lf 5435957263)) (node (lf 61027123585039) (lf 7600833261072361553944) (lf 61027123585039) (lf 61027123585039)) (node (lf 1614019) (lf 927847081589604404) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7010501419716539875348) (lf 16577781927) (lf 16577781927))) (node (node (lf 828746454143238280) (lf 878296495940796446) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 92484965266054652776169490) (lf 6862963501421172195358) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15772246155) (lf 927847084408291392) (lf 15772246155) (lf 15772246155)) (node (lf 8657903697) (lf 8707655926492527198244) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 801734196187250730) (lf 10000343173)) (node (lf 819750800968704134) (lf 8264825971336519286800) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35737953542185) (lf 7822239234749645635624) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 6272532570977943535624) (lf 974937) (lf 974937))) (node (node (lf 11476885643) (lf 3244349) (lf 9445669811227397324848) (lf 11476885643)) (node (lf 129205167055019) (lf 7600923328666862616592) (lf 129205167055019) (lf 129205167055019)) (node (lf 11732417495893935505438) (lf 8265069181109560524844) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 876647) (lf 8560172030501967134728) (lf 876647) (lf 876647))) (node (node (lf 114910844559497) (lf 3441009) (lf 1098992666072973372) (lf 114910844559497)) (node (lf 131404458746027) (lf 1008889885857579032) (lf 131404458746027) (lf 131404458746027)) (node (lf 1026937276495052932) (lf 7379535399074901999670) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1049465172316979368) (lf 9445498659048394145812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12550627467) (lf 900827139132686376) (lf 12550627467) (lf 12550627467)) (node (lf 31339638579221) (lf 819741997224329246) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858300615) (lf 116556286296140) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 855774093315112996) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1153014971685634090) (lf 13355786375)) (node (lf 31339370061861) (lf 756683905725431824) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115288719513) (lf 900812292504485928) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108004269683425430) (lf 7231862342004387381256) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 43433863667727) (lf 3195205) (lf 882803388063383602) (lf 43433863667727)) (node (lf 59927477723173) (lf 1008885489422041104) (lf 59927477723173) (lf 59927477723173)) (node (lf 12819325103) (lf 7379517380278345973806) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 8707601871202370748430) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3187075) (lf 9445804926912800079934) (lf 117108257235091)) (node (lf 3288719401) (lf 7600923333064909127704) (lf 3288719401) (lf 3288719401)) (node (lf 57729796874249) (lf 8265069186607118663734) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 936830091722719252) (lf 15906726061) (lf 15906726061))) (node (node (lf 6509813785) (lf 107214061633582) (lf 6509813785) (lf 6509813785)) (node (lf 64325524299797) (lf 7084387480700872769566) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465229) (lf 1098994317085540366) (lf 5436465229) (lf 5436465229)) (node (lf 2023607) (lf 9002947946860493013028) (lf 2023607) (lf 2023607)))) (node (node (node (lf 79791760605869320014209030) (lf 3260711) (lf 6789203556619568693296) (lf 79791760605869320014209030)) (node (lf 128104984289447) (lf 783705503489703952) (lf 128104984289447) (lf 128104984289447)) (node (lf 94905178124558541550600218) (lf 819749693805723692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 7231889363602151653384) (lf 15101272217) (lf 15101272217))) (node (node (lf 113810124955787) (lf 3457359) (lf 1071957873766400056) (lf 113810124955787)) (node (lf 26941189349391) (lf 756688303771942936) (lf 26941189349391) (lf 26941189349391)) (node (lf 70922862567481) (lf 8265069182209072152622) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676901) (lf 882783596854083598) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 12282159251) (lf 12282159251)) (node (lf 97318524493969) (lf 954846691940007960) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107668971721) (lf 102262635069498) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976937) (lf 6494019616045590200356) (lf 7449976937) (lf 7449976937))) (node (node (lf 29140078370853) (lf 1008913531397734458) (lf 29140078370853) (lf 29140078370853)) (node (lf 93696104730989123407757334) (lf 900806794946347038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223377) (lf 950357389318963242) (lf 6510223377) (lf 6510223377)) (node (lf 1999084) (lf 8560081975002093977638) (lf 1999084) (lf 1999084)))))) (node (node (node (node (node (lf 155653) (lf 16577847487) (lf 7674647266661679644710) (lf 155653)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015777091751) (lf 8265096195010743402526) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329751240) (lf 950373881993625642) (lf 123159329751240) (lf 123159329751240))) (node (node (lf 92919001325703) (lf 3244331) (lf 828759092486406192) (lf 92919001325703)) (node (lf 97318121808009) (lf 7600842263873569800208) (lf 97318121808009) (lf 97318121808009)) (node (lf 104466155454634) (lf 94566053478444) (lf 104466155454634) (lf 104466155454634)) (node (lf 1007709) (lf 792708305234821128) (lf 1007709) (lf 1007709))) (node (node (lf 113811198828687) (lf 3424597) (lf 8707718987882426777656) (lf 113811198828687)) (node (lf 34637904994319) (lf 756688305382555672) (lf 34637904994319) (lf 34637904994319)) (node (lf 8657575993) (lf 864791188308672564) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 1152999578522845198) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 106114751733905) (lf 6715371534432717832222) (lf 106114751733905) (lf 106114751733905)) (node (lf 7969930299079227113608) (lf 900825483691229248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944145) (lf 7674611236765148987428) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8781587019075087368230) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6198790635077291409424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1515577) (lf 7084333443002902364200) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 116011630624828) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 7379454317793767399558) (lf 3359031) (lf 7674701315354766327856) (lf 7379454317793767399558)) (node (lf 90067113590792198824411146) (lf 819734302119346192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356244527) (lf 864785694508711980) (lf 35738356244527) (lf 35738356244527)) (node (lf 8657838169) (lf 855758700152324104) (lf 8657838169) (lf 8657838169))) (node (node (lf 5436219409) (lf 3309923) (lf 1071961172301299772) (lf 5436219409)) (node (lf 131403519221931) (lf 7084333434206809341976) (lf 131403519221931) (lf 131403519221931)) (node (lf 55531042086981) (lf 109959216431156) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 6494001592850987663380) (lf 8121032805) (lf 8121032805))) (node (node (lf 972878684850651272) (lf 878307491057238046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 102816619585683) (lf 7822194193255813709854) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249124497688531386436) (lf 954873077803089992) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577380159482921549872) (lf 7674647265562168016932) (lf 13577380159482921549872) (lf 13577380159482921549872)))) (node (node (node (lf 1613957) (lf 3162383) (lf 7674674290458467172394) (lf 1613957)) (node (lf 1384489) (lf 711647909451644944) (lf 1384489) (lf 1384489)) (node (lf 66524279119897) (lf 7822257249148155150376) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038938879508502) (lf 9002650693891923230728) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1187973) (lf 3244351) (lf 8781713125362212110384) (lf 1187973)) (node (lf 1053944579064422538) (lf 7600959357463881646096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12953575611) (lf 819750793317351470) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3195253) (lf 1153049056546455612) (lf 12013707411)) (node (lf 131404458745999) (lf 7822239225953552613400) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 864791189114060854) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 801722101559345172) (lf 7449960491) (lf 7449960491))) (node (node (lf 4228112399) (lf 900827139401121836) (lf 4228112399) (lf 4228112399)) (node (lf 29140480991253) (lf 927828389891833886) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 1008922872817385556) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724904574675183108148) (lf 1071946878650122276) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13356032135) (lf 3277089) (lf 8560226092389193351210) (lf 13356032135)) (node (lf 57727112224777) (lf 756683907336044560) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565532897432) (lf 954855488033030184) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385241) (lf 9002749773083725561864) (lf 5973385241) (lf 5973385241))) (node (node (lf 81605370723245044522893318) (lf 3375433) (lf 1153019369732145202) (lf 81605370723245044522893318)) (node (lf 11611234469) (lf 6715326495137909162008) (lf 11611234469) (lf 11611234469)) (node (lf 12819226783) (lf 8264979110216524578862) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 7674611224670521081870) (lf 7315693637) (lf 7315693637))) (node (node (lf 14295408773) (lf 878285499884830736) (lf 9445777908613570691140) (lf 14295408773)) (node (lf 3288703017) (lf 7600959361861928157208) (lf 3288703017) (lf 3288703017)) (node (lf 114912455614661) (lf 864793388137316410) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960495) (lf 1153002877057728532) (lf 7449960495) (lf 7449960495))) (node (node (lf 6509764625) (lf 113262784528436) (lf 6509764625) (lf 6509764625)) (node (lf 93091568025198314593222676) (lf 837756400163045406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223439) (lf 116008409333780) (lf 6510223439) (lf 6510223439)) (node (lf 70926621024313) (lf 9003074047650059616292) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 155659) (lf 140753999085758) (lf 8560118003799113007142) (lf 155659)) (node (lf 125905692598437) (lf 109964249628744) (lf 125905692598437) (lf 125905692598437)) (node (lf 135802102669479) (lf 774711498374479912) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329702032) (lf 1098994318964588586) (lf 123159329702032) (lf 123159329702032))) (node (node (lf 92918464454789) (lf 3391789) (lf 8560118009296671146032) (lf 92918464454789)) (node (lf 101716705222793) (lf 819734300642934800) (lf 101716705222793) (lf 101716705222793)) (node (lf 855786745484361882) (lf 7822239236948668891180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574581174410) (lf 3424599) (lf 8560226100085774745656) (lf 7600842271574581174410)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 141300197744825) (lf 1008906378532012084) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 8781587005880947834894) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825410057) (lf 107212584878104) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912512144) (lf 7600815249972386922526) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8560262142083443753096) (lf 900825486644019264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449747505) (lf 6567833613938326896676) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7231916403891613597738) (lf 1409359877)) (node (lf 127005338443943) (lf 6715299469142098378768) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524279136309) (lf 837761893560385576) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470204565) (lf 130856044576828) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1171595) (lf 3522871) (lf 9445588746434104508464) (lf 1171595)) (node (lf 90068884532267569981440010) (lf 7084387473004291375120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356146207) (lf 8265042159511796252716) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101264080) (lf 1062924286098374664) (lf 15101264080) (lf 15101264080))) (node (node (lf 14026940559) (lf 3260777) (lf 1062957271447273532) (lf 14026940559)) (node (lf 105015240155279) (lf 819738698689445912) (lf 105015240155279) (lf 105015240155279)) (node (lf 97926681115943859833552900) (lf 8053686324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 6567806583544469602324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269907) (lf 954870333990141982) (lf 1269907) (lf 1269907)) (node (lf 102266796662930) (lf 6715398556030482104350) (lf 102266796662930) (lf 102266796662930)) (node (lf 1695823) (lf 927851482454802504) (lf 1695823) (lf 1695823)) (node (lf 13577380158383141290032) (lf 7010591500505180471332) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 1105927) (lf 3293455) (lf 855777391849996330) (lf 1105927)) (node (lf 57727112241189) (lf 7379409277394614468624) (lf 57727112241189) (lf 57727112241189)) (node (lf 66524279021593) (lf 864783492532666408) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 6125057697579801018376) (lf 1777815) (lf 1777815))) (node (node (lf 94567664795780) (lf 3408193) (lf 828760191998033970) (lf 94567664795780)) (node (lf 59926672416811) (lf 927820693310636048) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691307167) (lf 95662612316206) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3375481) (lf 1099009158747635772) (lf 1220629)) (node (lf 8781505959783715651726) (lf 7379535382582227583000) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729259987013) (lf 864791192066850870) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421510402190) (lf 107214061076526) (lf 87421510402190) (lf 87421510402190)) (node (lf 33538930286613) (lf 6863008537417445982238) (lf 33538930286613) (lf 33538930286613)) (node (lf 936862535504150670) (lf 116007604027400) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706416615636) (lf 8707718976887310499876) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 9445669807928862441514) (lf 40133852274697)) (node (lf 57728185999369) (lf 774698304234946576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1531963) (lf 6862972516317008347180) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 747672308961034248) (lf 8120901705) (lf 8120901705))) (node (node (lf 87420906365063) (lf 3375437) (lf 9445777898717966041138) (lf 87420906365063)) (node (lf 130304007577765) (lf 711652309108768792) (lf 130304007577765) (lf 130304007577765)) (node (lf 35738356260913) (lf 8265006131814288850990) (lf 35738356260913) (lf 35738356260913)) (node (lf 6778560549) (lf 7010555459613533536270) (lf 6778560549) (lf 6778560549))) (node (node (lf 3691192343) (lf 107212047810576) (lf 9445777915210640457808) (lf 3691192343)) (node (lf 3288670225) (lf 927825091357147160) (lf 3288670225) (lf 3288670225)) (node (lf 114912455614601) (lf 864793391090106426) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 6494001601647080685604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1297089471254298640) (lf 878307492667850806) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 34638441930791) (lf 7822284265248361283614) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448841) (lf 116009483075620) (lf 5436448841) (lf 5436448841)) (node (lf 113643491687329514818043960) (lf 8560054953404329705510) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1106053) (lf 8658034753) (lf 936839987327369254) (lf 1106053)) (node (lf 125355601207428) (lf 113262784528460) (lf 125355601207428) (lf 125355601207428)) (node (lf 105015642742935) (lf 7379472340983537303592) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 1044951123838697520) (lf 1728707) (lf 1728707))) (node (node (lf 92919001391241) (lf 3211569) (lf 882802288551755824) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 79169937899536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738221977645) (lf 7822257251347178405932) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321749) (lf 801715504489578504) (lf 6510321749) (lf 6510321749))) (node (node (lf 26939175854089) (lf 3408225) (lf 8707908139066776682552) (lf 26939175854089)) (node (lf 34637770711055) (lf 7084324427007554584600) (lf 34637770711055) (lf 34637770711055)) (node (lf 140750441922736) (lf 1008908577555300404) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257831) (lf 6567779561946705330196) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 63225610018867) (lf 6420241643651337650206) (lf 63225610018867) (lf 63225610018867)) (node (lf 5167996939) (lf 105561169952832) (lf 5167996939) (lf 5167996939)) (node (lf 8657936465) (lf 7231916400593078714404) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 9002803834970951778346) (lf 4630683653)) (node (lf 100617059360903) (lf 684626313297985552) (lf 100617059360903) (lf 100617059360903)) (node (lf 31339772715033) (lf 92367030222888) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 1062965524495695952) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 10403045515) (lf 3359035) (lf 8560226095687728234544) (lf 10403045515)) (node (lf 102815948431499) (lf 837748703581650960) (lf 102815948431499) (lf 102815948431499)) (node (lf 34638307647519) (lf 1008900880974053420) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 7674701293364533772296) (lf 843877) (lf 843877))) (node (node (lf 11879456905) (lf 3285391) (lf 1044949469739221052) (lf 11879456905)) (node (lf 96218744414351) (lf 83567984410648) (lf 96218744414351) (lf 96218744414351)) (node (lf 954873085387358340) (lf 116556286296116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108541542600) (lf 8707628896098669903892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671579275) (lf 107212987891742) (lf 10671579275) (lf 10671579275)) (node (lf 1089973376620322962) (lf 7822203200455068467230) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 100948774286038799349235726) (lf 954876376337989708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 8781478931584518651940) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 1062942977796046890) (lf 9597689991)) (node (lf 31338833174537) (lf 711647914015047696) (lf 31338833174537) (lf 31338833174537)) (node (lf 94300641436780481776779288) (lf 864783495485456424) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2023623) (lf 6789140484234552836104) (lf 2023623) (lf 2023623))) (node (node (lf 25840603766799) (lf 3522881) (lf 9002839868166017318962) (lf 25840603766799)) (node (lf 33538393350181) (lf 8265069165716397735952) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309471) (lf 95665565106222) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 6493992582353198022670) (lf 1925315) (lf 1925315))) (node (node (lf 10182981059645083369476) (lf 3473785) (lf 8707800055974254477374) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 837753101628162072) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535120437257) (lf 1008906378532192310) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 9445561709443177447444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 855771350710796430) (lf 107214061273134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 64325255864341) (lf 7822239229252087496734) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1044951121154342920) (lf 1712209) (lf 1712209)) (node (lf 2023667) (lf 8560226089090658467876) (lf 2023667) (lf 2023667)))) (node (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 9003074050948594499626) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 774698305845559312) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638576115755) (lf 7822203208151649861676) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 8781397851398063046664) (lf 14564368585) (lf 14564368585))) (node (node (lf 113810124972175) (lf 3359055) (lf 936849882932019256) (lf 113810124972175)) (node (lf 1433647) (lf 711652312061558808) (lf 1433647) (lf 1433647)) (node (lf 4362592305) (lf 954858784151928878) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 9445525677347623534606) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268893319) (lf 107212048007184) (lf 8781713156148537688168) (lf 10268893319)) (node (lf 106114751783085) (lf 7822347312344609701912) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912455598217) (lf 900822188109135930) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143362735) (lf 7674593222366639472676) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 93694038668630720082395158) (lf 7600959365160463040542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436448785) (lf 950352991003951142) (lf 5436448785) (lf 5436448785)) (node (lf 17181868268) (lf 792724797909237798) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 1138823) (lf 2105569) (lf 1098969576328626214) (lf 1138823)) (node (lf 30239724199943) (lf 1008919579315667022) (lf 30239724199943) (lf 30239724199943)) (node (lf 9076653869361651925142) (lf 8264916056523206393896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 950373882530496562) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 6198790635083801870468) (lf 3227955) (lf 1071953475719888944) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 79172890689552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1423171021246464044) (lf 864785691555921964) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 778319) (lf 7231952413996934955016) (lf 778319) (lf 778319))) (node (node (lf 44533509398543) (lf 3514795) (lf 9445804923614265196600) (lf 44533509398543)) (node (lf 91277957943850287122169870) (lf 7822194189957278826520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1630403) (lf 954868679756480564) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7674584206371291693076) (lf 15503777959) (lf 15503777959))) (node (node (lf 972861642219094152) (lf 878297595452440606) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 92487031319406406334308386) (lf 7084324430306089467934) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1053955576127045770) (lf 8265096213702441074752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8657903665) (lf 9002803831672416895012) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 7674647268860702900266) (lf 11074084997)) (node (lf 1035927981531660455) (lf 684626316250775568) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 35737953542169) (lf 8264961092519480180776) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 639585917903945736) (lf 729111) (lf 729111))) (node (node (lf 13624500363) (lf 3277117) (lf 8707908134668730171440) (lf 13624500363)) (node (lf 837765199746654346) (lf 7822284257551779889168) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 11732417495893667069982) (lf 927836089292013612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 942183) (lf 8707745983091911983112) (lf 942183) (lf 942183))) (node (node (lf 936845489248256136) (lf 3457393) (lf 1153035862406725692) (lf 936845489248256136)) (node (lf 131403384971407) (lf 83570937200664) (lf 131403384971407) (lf 131403384971407)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 6567833605142233874452) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1269909) (lf 107213658619944) (lf 1269909) (lf 1269909)) (node (lf 64325255864371) (lf 837756396002246686) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967755) (lf 123153356161100) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528306159669) (lf 882795691481989156) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 8707718980185845383210) (lf 10134610055)) (node (lf 26940786647049) (lf 6715371526736136437776) (lf 26940786647049) (lf 26940786647049)) (node (lf 101717107875993) (lf 1008898681950797864) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 7674584199774221926408) (lf 1777753) (lf 1777753))) (node (node (lf 81604190059559036492267526) (lf 3227973) (lf 936846584397135922) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 6198817661073102192664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12819325087) (lf 7822239238048180518958) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 747675607495917582) (lf 7315726437) (lf 7315726437))) (node (node (lf 14295408787) (lf 3219847) (lf 8560226106682844512324) (lf 14295408787)) (node (lf 35737416622097) (lf 7822284261949826400280) (lf 35737416622097) (lf 35737416622097)) (node (lf 99135754527527676485877828) (lf 8265096208204882935862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676909) (lf 1044916484390223892) (lf 15906676909) (lf 15906676909))) (node (node (lf 4362330129) (lf 107214597963828) (lf 4362330129) (lf 4362330129)) (node (lf 64324987297813) (lf 7379535385880762466334) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523155985) (lf 950349691261059092) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781943) (lf 9445669804630327558180) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 801737494722134064) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 6715398548333900709904) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911276715) (lf 837764092583641132) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 7674611221371986198536) (lf 14564270233) (lf 14564270233))) (node (node (lf 113811198697611) (lf 3490127) (lf 1098979471933276216) (lf 113811198697611)) (node (lf 61026184060971) (lf 6715371531134182948888) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362575921) (lf 8265096203806836424750) (lf 4362575921) (lf 4362575921)) (node (lf 16443547845) (lf 936826793187835918) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783057) (lf 1008889887468552216) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311039013001) (lf 8265069188806141919290) (lf 119311039013001) (lf 119311039013001)) (node (lf 8657952877) (lf 6789167521225479897124) (lf 8657952877) (lf 8657952877))) (node (node (lf 55528894308389) (lf 107214866939962) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015777091763) (lf 954849988058906654) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 950360687853895722) (lf 123709085573321) (lf 123709085573321)) (node (lf 17181868268) (lf 8781442903887011250214) (lf 17181868268) (lf 17181868268)))))) (node (node (node (node (node (lf 90119) (lf 17181884654) (lf 9445534697741017825318) (lf 90119)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015777091735) (lf 954849990474891294) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912791167120) (lf 1044951123436044330) (lf 114912791167120) (lf 114912791167120))) (node (node (lf 110511187370119) (lf 3260715) (lf 7010591507102250238000) (lf 110511187370119)) (node (lf 128104984289445) (lf 7822203192758487072784) (lf 128104984289445) (lf 128104984289445)) (node (lf 104466155454618) (lf 6863008545114027376684) (lf 104466155454618) (lf 104466155454618)) (node (lf 778315) (lf 7010555456314998652936) (lf 778315) (lf 778315))) (node (node (lf 6420178585566483398790) (lf 3473749) (lf 8781505964177399201848) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 7822176175558769311768) (lf 61026184060943) (lf 61026184060943)) (node (lf 8657575985) (lf 900819985864507444) (lf 8657575985) (lf 8657575985)) (node (lf 7449944167) (lf 7674728318260832927758) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677893641) (lf 900803493189935128) (lf 1677893641) (lf 1677893641)) (node (lf 864788446912544936) (lf 7084306415907579953182) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8560226109437932765320) (lf 7600959383852160712768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944113) (lf 8560054952304818077732) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1597587) (lf 3195139) (lf 6789194546121779052586) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 6346364587667236257808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35737953558581) (lf 8264925063722461151272) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 116012436029500) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379454317793767399556) (lf 3408183) (lf 8560145030894435418160) (lf 7379454317793767399556)) (node (lf 90068884532267570048622626) (lf 7822239221555506102288) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356244511) (lf 900814488574951468) (lf 35738356244511) (lf 35738356244511)) (node (lf 8657838161) (lf 882780298319200264) (lf 8657838161) (lf 8657838161))) (node (node (lf 10035389090457605750792) (lf 3342691) (lf 1098982770468175932) (lf 10035389090457605750792)) (node (lf 105015240155303) (lf 7379481339386699038744) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734412128261) (lf 113254932774964) (lf 46734412128261) (lf 46734412128261)) (node (lf 8121032777) (lf 6567788569145960087572) (lf 8121032777) (lf 8121032777))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 133603213631667) (lf 8264916051025648255006) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249124504285802504266) (lf 1008916274136842312) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13577299093589848621104) (lf 9002812838871671652388) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 8560118005998136262698) (lf 11074183301)) (node (lf 26940786663461) (lf 6715326490739862650896) (lf 26940786663461) (lf 26940786663461)) (node (lf 35737953443865) (lf 8264979106917989695528) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 9445372551661757775880) (lf 1777875) (lf 1777875))) (node (node (lf 11611021445) (lf 3277119) (lf 9003074054247129382960) (lf 11611021445)) (node (lf 1417261) (lf 7822320286348798918672) (lf 1417261) (lf 1417261)) (node (lf 106115691372719) (lf 837765192095268910) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925349) (lf 8781587002582412951560) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3277173) (lf 1071986461069115452) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 8264961083723387158552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165191) (lf 7600923349557583544374) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 7010564470111323176980) (lf 7181262891) (lf 7181262891))) (node (node (lf 86441664369572064459407374) (lf 954870334929666092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64324987412517) (lf 954849988058710046) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717199) (lf 950349690455752712) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087123332661300) (lf 1098968476816998436) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 7305658333200028598407) (lf 3293473) (lf 8707800044979138199594) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 8264898028930557345808) (lf 31339370061833) (lf 31339370061833)) (node (lf 101717040758936) (lf 1008898683561574440) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510288969) (lf 6272640657369000624136) (lf 6510288969) (lf 6510288969))) (node (node (lf 87420906365067) (lf 3408201) (lf 8707718984583891894322) (lf 87420906365067)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 7084410014100092207262) (lf 864786791067549742) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7315693605) (lf 8707628892800135020558) (lf 7315693605) (lf 7315693605))) (node (node (lf 954846693886673028) (lf 878288798419763216) (lf 9003074065242245660740) (lf 954846693886673028)) (node (lf 4362477613) (lf 7822320290746845429784) (lf 4362477613) (lf 4362477613)) (node (lf 128106595147973) (lf 7600923351756606799930) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 8560172037099036901396) (lf 7449731119) (lf 7449731119))) (node (node (lf 6510092313) (lf 116561319460916) (lf 6510092313) (lf 6510092313)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 53331750412305) (lf 950352990869733412) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950943320) (lf 9445795905419894161444) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 548875) (lf 16510730430) (lf 8781478932684030279718) (lf 548875)) (node (lf 94569275629700) (lf 927851487487967304) (lf 94569275629700) (lf 94569275629700)) (node (lf 105015642841255) (lf 6715389554328785485864) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 1153037514493132842) (lf 1728595) (lf 1728595))) (node (node (lf 92919001325701) (lf 3359023) (lf 8707691961886615994416) (lf 92919001325701)) (node (lf 128105521225897) (lf 837748699420852240) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738222026805) (lf 8264961094718503436332) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728667) (lf 8707655911099364409352) (lf 1728667) (lf 1728667))) (node (node (lf 7600842271574581174406) (lf 3490135) (lf 8707800052675719594040) (lf 7600842271574581174406)) (node (lf 34637770743823) (lf 774702702281457688) (lf 34637770743823) (lf 34637770743823)) (node (lf 141300197744817) (lf 100063611633716) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 9445777878926756741134) (lf 16040927463) (lf 16040927463))) (node (node (lf 84628054252196339615170568) (lf 927848735823216664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864788446778294416) (lf 7822176178857304195102) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1663051) (lf 927847081589702720) (lf 1663051) (lf 1663051)) (node (lf 8657936489) (lf 6789194542823244169252) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 7674638261661448142890) (lf 2483101701)) (node (lf 100616656707719) (lf 6862873421732043227152) (lf 100616656707719) (lf 100616656707719)) (node (lf 35737953558569) (lf 864783491727261736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109380) (lf 134154579509308) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 1269899) (lf 3178809) (lf 7674728336952530599984) (lf 1269899)) (node (lf 102816082665643) (lf 7379535378184181071888) (lf 102816082665643) (lf 102816082665643)) (node (lf 34638576148527) (lf 900814491527741484) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181712600) (lf 1071931485487333384) (lf 17181712600) (lf 17181712600))) (node (node (lf 97316511015049) (lf 3309929) (lf 1071964470836232252) (lf 97316511015049)) (node (lf 131404458762415) (lf 837753097467363352) (lf 131404458762415) (lf 131404458762415)) (node (lf 125908377215173) (lf 1008919572671742004) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 765693304540315668) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269899) (lf 1008893184392323102) (lf 1269899) (lf 1269899)) (node (lf 133053390700723) (lf 6862972508620426952734) (lf 133053390700723) (lf 133053390700723)) (node (lf 61028331806735) (lf 8265096218100487585864) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 7674674287159932289060) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 882798990016872490) (lf 1006706695)) (node (lf 31339370061863) (lf 711647911062257680) (lf 31339370061863) (lf 31339370061863)) (node (lf 94298575369917379513745432) (lf 7600923341861002149928) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728711) (lf 6272631650169745866760) (lf 1728711) (lf 1728711))) (node (node (lf 1171471) (lf 3440961) (lf 7010591508201761865778) (lf 1171471)) (node (lf 33538124898341) (lf 954842291477512208) (lf 33538124898341) (lf 33538124898341)) (node (lf 12953575599) (lf 927837185984856110) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 9445777875628221857800) (lf 1990887) (lf 1990887))) (node (node (lf 46732801122323) (lf 3408249) (lf 1153052355081388092) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 837753098675372056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 9445534687845413175316) (lf 16040943819) (lf 16040943819))) (node (node (lf 104464276209814) (lf 864786790463569966) (lf 104464276209814) (lf 104464276209814)) (node (lf 64325524332597) (lf 7084369466302363254814) (lf 64325524332597) (lf 64325524332597)) (node (lf 1071971074416656526) (lf 936823494854443016) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 8707908131370195288106) (lf 40134926016521)) (node (lf 97318121824421) (lf 6715389541134645952528) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638710399027) (lf 7379481350381815316524) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973286937) (lf 7010510420318724866056) (lf 5973286937) (lf 5973286937))) (node (node (lf 96216999387271) (lf 3391821) (lf 9445804920315730313266) (lf 96216999387271)) (node (lf 15906250925) (lf 7600770210677578252312) (lf 15906250925) (lf 15906250925)) (node (lf 4362592317) (lf 864786794020339758) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 8560081961807954444302) (lf 15906709733) (lf 15906709733))) (node (node (lf 3691241495) (lf 878304191582781456) (lf 8781713142954398154832) (lf 3691241495)) (node (lf 4362477585) (lf 954846689524023320) (lf 4362477585) (lf 4362477585)) (node (lf 128106595147913) (lf 900822185156345914) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411798191) (lf 6789149506826970382372) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1297089473536000016) (lf 900827140072210486) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 31339772698647) (lf 8265006123018195828766) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535388905489) (lf 950373881590972452) (lf 44535388905489) (lf 44535388905489)) (node (lf 113643749955258445145505848) (lf 9445498668943998795814) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1138821) (lf 70926620958785) (lf 1044926379994873894) (lf 1138821)) (node (lf 125355869642884) (lf 116561319460940) (lf 125355869642884) (lf 125355869642884)) (node (lf 135802505322663) (lf 774711499985092648) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 1062965522348212272) (lf 1990867) (lf 1990867))) (node (node (lf 110511187435657) (lf 3244337) (lf 936845484885508144) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 927820693310439440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11658630518499585720364) (lf 8264979109117012951084) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510321741) (lf 7674647250169005228040) (lf 6510321741) (lf 6510321741))) (node (node (lf 44531361898505) (lf 3440993) (lf 9445777902016500924472) (lf 44531361898505)) (node (lf 61027123585063) (lf 7379472332187444281368) (lf 61027123585063) (lf 61027123585063)) (node (lf 140750441873584) (lf 900825483422728244) (lf 140750441873584) (lf 140750441873584)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527))) (node (node (lf 119309428007061) (lf 107212585238552) (lf 119309428007061) (lf 119309428007061)) (node (lf 63225878454323) (lf 774706000816341022) (lf 63225878454323) (lf 63225878454323)) (node (lf 15772278987) (lf 7822347334334842257472) (lf 15772278987) (lf 15772278987)) (node (lf 8657936433) (lf 7674638258362913259556) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 9445525692740786323498) (lf 4630814725)) (node (lf 127005875364007) (lf 7600743184681767469072) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 778329) (lf 1099008065611399276) (lf 778329) (lf 778329))) (node (node (lf 11476787339) (lf 3391803) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 129205167038635) (lf 7379562399781945344016) (lf 129205167038635) (lf 129205167038635)) (node (lf 96111964126363120197550110) (lf 94566053675052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 876645) (lf 8560145008904202862600) (lf 876645) (lf 876645))) (node (node (lf 14026940553) (lf 3375473) (lf 1062963868517138492) (lf 14026940553)) (node (lf 131403384971431) (lf 927825091356950552) (lf 131403384971431) (lf 131403384971431)) (node (lf 1026930679425286276) (lf 123153356161076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542568) (lf 8781415872393642328084) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12550660251) (lf 878296496611885096) (lf 12550660251) (lf 12550660251)) (node (lf 33538930286643) (lf 8264925058224903012382) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929465358) (lf 1008919572671742028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 9002839860469435924516) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 1071950177185005610) (lf 10134560903)) (node (lf 57728185999399) (lf 6346436645261274316816) (lf 57728185999399) (lf 57728185999399)) (node (lf 94300641436780481642561560) (lf 900812289551695912) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1630359) (lf 738665109706276872) (lf 1630359) (lf 1630359))) (node (node (lf 43432789811215) (lf 3547567) (lf 9445561725935851864114) (lf 43432789811215)) (node (lf 59926672416805) (lf 8265096187314162008080) (lf 59926672416805) (lf 59926672416805)) (node (lf 12819325111) (lf 6863008546213539004462) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 738668408241160206) (lf 1990851) (lf 1990851))) (node (node (lf 10182981059645284720644) (lf 3506553) (lf 8781587032269226901566) (lf 10182981059645284720644)) (node (lf 3288719405) (lf 7379562404179991855128) (lf 3288719405) (lf 3288719405)) (node (lf 57730333745221) (lf 100063611813942) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 855765297222090772) (lf 1941613) (lf 1941613))) (node (node (lf 2080579601) (lf 954870335063883822) (lf 2080579601) (lf 2080579601)) (node (lf 33538661720085) (lf 8264961087021922041886) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523156041) (lf 950352989393338382) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 8707800041680603316260) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 9445795908718429044778) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 8264916043329066860560) (lf 101716705222823) (lf 101716705222823)) (node (lf 94902964506261946789871642) (lf 8264925065921484406828) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 6494019600652427411464) (lf 14564368537) (lf 14564368537))) (node (node (lf 113811198713999) (lf 3408207) (lf 1044936275599523896) (lf 113811198713999)) (node (lf 26941189349415) (lf 6346436649659320827928) (lf 26941189349415) (lf 26941189349415)) (node (lf 35738222010417) (lf 1008901980485681198) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 7674647253467540111374) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 12282175639) (lf 12282175639)) (node (lf 97318524526737) (lf 8265069170114444247064) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107668906181) (lf 954865381221695546) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040714415) (lf 8560036937906308562980) (lf 16040714415) (lf 16040714415))) (node (node (lf 417827) (lf 107214598504502) (lf 417827) (lf 417827)) (node (lf 93696104730989123407855654) (lf 7822320294045380313118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 116009617293350) (lf 6510223433) (lf 6510223433)) (node (lf 2097396) (lf 7010555472807673069606) (lf 2097396) (lf 2097396))))) (node (node (node (node (lf 1204359) (lf 2105537) (lf 1153012772662378534) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076626847213796245654) (lf 774711502937882664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 116010825252920) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7379382255801213173892) (lf 3277107) (lf 1098975073886765104) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 6863008529720864587792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1423172670715232300) (lf 7600923344060025405484) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 778271) (lf 7674674271766769500168) (lf 778271) (lf 778271))) (node (node (lf 3288473609) (lf 3162467) (lf 882809985133166652) (lf 3288473609)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663171) (lf 1008911876090232884) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8781388850795878055956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 972878684850667668) (lf 107212987334686) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 92487031301390908245950482) (lf 7379472335485979164702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162629) (lf 954868682172563520) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047094321) (lf 9445525689442251440164) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 1035923583082487942) (lf 6198817656675055681552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66524816023605) (lf 819747499211669544) (lf 66524816023605) (lf 66524816023605)) (node (lf 974919) (lf 7231763262812585050120) (lf 974919) (lf 974919))) (node (node (lf 1187979) (lf 3309885) (lf 8781695110963702595632) (lf 1187979)) (node (lf 1053944579064430763) (lf 8265006115321614434320) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115691405495) (lf 8265096202707324796972) (lf 106115691405495) (lf 106115691405495)) (node (lf 843843) (lf 8781532959386884407304) (lf 843843) (lf 843843))) (node (node (lf 1204243) (lf 3482023) (lf 1062977062656868412) (lf 1204243)) (node (lf 105015105872015) (lf 7084369463003828371480) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302198343) (lf 8264979114614571089974) (lf 5302198343) (lf 5302198343)) (node (lf 128108407095464) (lf 792714902304587796) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1261716) (lf 1008913530189774888) (lf 1261716) (lf 1261716)) (node (lf 33538661834789) (lf 864777994169122846) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300559) (lf 8265096221399022469198) (lf 114912858300559) (lf 114912858300559)) (node (lf 64329148440629) (lf 936838887815741476) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 7674728333653995716650) (lf 11208351879)) (node (lf 57727649128485) (lf 6862945479326081286160) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115288604825) (lf 92367030419496) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981))) (node (node (lf 81605370723237347941498886) (lf 3260741) (lf 1062947375842558002) (lf 81605370723237347941498886)) (node (lf 97318390292645) (lf 6346391613663047041048) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015642808479) (lf 8264961095818015064110) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 7674593210272011567118) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876933) (lf 3416479) (lf 8707800059272789360708) (lf 10268876933)) (node (lf 4362477615) (lf 8265006119719660945432) (lf 4362477615) (lf 4362477615)) (node (lf 99135164195684672269221896) (lf 954863184614424630) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307833233580) (lf 1062930883168141332) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6509813777) (lf 107215269134388) (lf 6509813777) (lf 6509813777)) (node (lf 93089501971846011145191444) (lf 837756397210255390) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 950352989795991572) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926621122665) (lf 8707908128071660404772) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 7674647272159237783600) (lf 84122371432583)) (node (lf 128105521160359) (lf 6862972500923845558288) (lf 128105521160359) (lf 128105521160359)) (node (lf 105015911276699) (lf 864785690750517292) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627771322520) (lf 8560054936911655288840) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 96217938911367) (lf 3539279) (lf 1153022668267028536) (lf 96217938911367)) (node (lf 34637904994343) (lf 6862945483724127797272) (lf 34637904994343) (lf 34637904994343)) (node (lf 70922862567473) (lf 954858786567913518) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547813) (lf 1044913185855340558) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282224791) (lf 878297595049787416) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766697) (lf 6346436652957855711262) (lf 106114751766697) (lf 106114751766697)) (node (lf 128107132035209) (lf 8265096210403906191418) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 765702100633337892) (lf 7449976913) (lf 7449976913))) (node (node (lf 29140078338053) (lf 900827140743299136) (lf 29140078338053) (lf 29140078338053)) (node (lf 101717107957927) (lf 1008893184392658974) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858284177) (lf 116009885728810) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249001711) (lf 9002803832771928522790) (lf 17249001711) (lf 17249001711)))))))
set_option maxRecDepth 524288 in
private def p40772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468c8fc821f0442152c30d862d0002002c35a92478a563ae290fc2c7243d490e73e92431d1549162a482a11c96051490c83ad1d920f9c91892271d3d490e8ed82f9081e3ad2918ce7d058e09141f792308a930a84725814505ce152490c87fa8a930b9c7628ea9041a0fbc745847d09060abc15a82b70a921ed476483cf1d3e0a24920c7931d8548fe43a895b112515261f78e8b1d523ad427687fb047345e475a8145008e37442a48239247b147c34942398db200a411c86d900521f7491dc181084115268bc8145008e0fbc7458dd104e21164200840308ba39c40b382ff0c56274432d86d90a9200a2150c2a11cfa0b9491cc4530dfe3b241ed8ea8990b3b14021922885430a841f38c85246a3b241ea8e9f246f0a2476183ef1d16480422952358dfe1ed410b8019076132161f78e8b190a3a7c14492339d860bc48ff48df9102209427fc8b909371fcc24d84ff1d950a86150824507de237c1638c851d3e48c613882891ce2476c761870b044221dc4148883243f0a9c90bc74305e23b12642c3cd1d51237e64288df1d3d3216150824507de3a2c13882891ce2476c761870b044221dc41488830086085c37d8ec50e860b3415343ef85d6485c74f8c851c960fbc46fc3d511bd481e43b8dcf92ba220a1f7c3ef04de373a75fc26f063e3afc10986c50d8e487a75fc015002e08fc36682c09ba70c7c15f4dcf85d6250e021820e921b0c244868e7c925b06c4243490d85ea0c5c18a920691bf3b2441ac6ff08a520b624b82a5245a22e23e3d18502a50fbe1f78ec90ed31bfc17584538086085a1f7ce7105d6114c1f78ec30aaf0a1c91743f189f22c521f7c2eb242e3a7c12b870b0fc61b7c6428e4b125a1cbc2a592310f8e250c412887505d6485c74f87e30dbe321472582570e1624b4397854b24621f1c4a3882d11be0fc41f787bb1ba6373c6e889331d72146401a85570a9a14b4322890d106a23e431a876919021d6476249338a36012c38085368ed324cc3858dd30df61d7c3a087490e9a3b1c73e8ebf10b61da42c885b4a463186c30e8eb9128b146c02587010a7124b617592171d3e1f8c36f8c851c9624ac41489450f8e187491948538e9a0b0a229ce71190a392c17592171d3e214c12282871d861b7c3f1870b2462186c30e8eb90a36012c38085390a961cbc496882d1166114a918d2311ce148ce75c91c38096470a918cc8510a60a1c76182eb242e3a7c3f186df048a114c4588829128a1f1a229c4531d3d214e6428e4b05d6485c74f92151d721ba430e92311d861f8c91987c6906320c4429523384ae1c2c0f98943128a209441488751162088422882f509d20e1a918c2eb245f1bd4108522d92b62202229d18508a532161758047190a48ae76292298df6085a912c87712ba226a642c04705d6485c74f82170dea1bfc7618ec9244a39f46429227879e3aa2642cec90fc63aa41698c84a44b0bac02382170dea3b0c8bf80b105820c94911c77b1d8d4886004839ea43f08fc00e82c0a43b007c2a281670cfa162a90dc6750c6523764a588dca4331ed41d9521780860a0c107521580961c04109448189021a4a909c94b10d948463a980bd0585483e37f87b50766006410b520d828a0eca905c82b12461b0a904c3010606481e7208ec7240b02dc901c7510581480637d91ff8f263b128fec3ad075e00643648216a3f719cc356485b83ea014c1858222821f258442d410d821a007408751f98f6a1f328fbce5d1d520f5c72551eda3ee17e42f691eca3ef47dc8f685db158947de2fa85e91b4547d6224843308962bf28f9cea91d9613ec74f51f1835a06c41d951ef953a2cf40368d24a3db2b342f08ac2a3d701443858222a3d3307c3958caea3cf28f451587c11471479614e82950dea1cd28f1c0bd0d25478605c8692a3bf25444a988ce8e7f1cfc5c4872917f5477649f88eaa3b739c474582f71cf9476633c86030d59475e5e091d58e4e2f2a8e9c0ed239d3afe8e9830d1d8e154c75f51d39cfa154c73d473f8e561c9c5c9473d8e7e1b1439e51d184a6091c72f51cf835607328e6c1f303e207d47b551cb866e472a2bbc5770ace196a8e5c7510ef1472623e83b50da60b1288ad1c90f3e1e6488a51c9a11a1e4484751a9a35207548e3c1b50051163638582248b0f16343248586a38b146c31686fd0a75470e3808216a3831d3c34951bf8cfa06828dec1ad035e00a28ddc67d034546e648a91b792be240a8dac5910b4523f62cc85d2906f20dc47e51b3855e12228d8c5410ba146be3ed880f067a12228d6c751058946ae15e82c1034b06c43a9869283370694326819aa35305e40d981d4a34f1dac3b6810aa34b0d0c12151a38de21cd28d0c6cd0d8a467e064875ea33b1d6c3ae86d8a33706dc0e7519987260fe28cbc16d02a2063a8cac09b0b11464e1c9848f07c1464628c85f70be214a28c7c67108721faa8c6c7850efe44fa8c3d187231630240ee8adaa31707840f48a54a30f2fc46d081df15811a063408bf11b42076c5b04681a30e30240ec8b7c8c6f184431b86810c4546260d581ce9a9b462c8c48d4d085634828c5cb611692109c59e5189887a10c4687518783ce078457a51859c96062474f51839d8e3b143c08e8a815f02bc8c0c0b30d2545fe363917d808e085a8bdc1f5062211c41535179828a0ec28bbc1f10409) (ReplayFast.packedGroup 6 0x1aec35a8e9f0a9248241f791db1cfa07d4939824500163a2c35e82a91d2e220444188251052224c45788d910ee087c000804d00a639049418eb509e249ac2278e4b030a05140b391e50052186c2a5851b248d4a0e2a4920907de476c9398949048a002c7458345198a140c1b88cc902221324083526b829a48241f791db1cfa07d44a4824524e61aec1548881104a22bc74f800b1d1613c4941522180864a1a2a4d2892442152474b926b0046005c90483ef23b639c473e81f5129209141448ec3042e1c2c364822125170f9c1d85289a4d6005c943c3ef12920a7437a8216a4573b1c1a28e40a44349ac054801724120fbc8ed8e7d03ea49cc9104549a4d602a400b920907de476c73e81f524e61524910c8771052220c15487432455152605486bd0a9248241f791db1ce239f40fa8949048a3a2c110885b07d60fcc7208e9f1d6a0a241a2882ba4a23b0a35ed20907de476c7388e7d03ea49cc4a4824500161aec35e870b05523b0c4418885051220a44158e9f10ee22741f59221043d4a064b0894ca4d702a490483ef23b639c473e81f524e62524122926b05e23b143a180ad0552390493fc88524b2216a935c949048a48241f791db1cfa07d493980a90d760aa4440882511263a2c7548e710e163b0c1448e9f09ee49ac1b845499d524a1c9408e9f24fe008c90483ef23b639f40fa9289243e11b4238854907594a26738894925023a7c1448ec30e16482473e8245110620a443b885b015a3902943d20907de476c73e800b1d2e3aa42398cc70376122a940d20907de476c7388e7d00163a2c9408e9707d63314754847309ee331c66484bf09094a163a28ec6a50348241f791db25023aa2941d185089d4a0601192091cfa002c1f78e8b09ee33249408cc7075a11c42658eb4a50306ec2628488a4ff48241f791db24e6002c634520985ca482493ec6f508a549e6939800b08da12647545209a4f248244a483ef1d163b0c14e927b866e494293cc2e507de02c4160874d0ea2460a938c2f524de014c75a9271044548261729208a4b721d44ad889306e1482693c875124b64822413c827002549e693c8948a4132524904927985123b0c1f78e8b24a31e1c763520992920a2476182711ce21c2c0f99273048a002c1f78e8b24a239040298301044621d441288b924120cec75a8ea909da1262928c751016e0cf4928520985ca482293bc94b11754826939800b07de3a2c9048c688397072c083527583e60bd4110822307e6014c75a83391c8149ce1f78e8b24da1bec76282d91d5149c6386833b1d8d49be17a81f307da088410f870d00a63b1c19e8e40a4db0b1c229526b815a480608c8e408a5b1464374861d0a592526021920090b311c424b4839907221623e2c7c502aa20c44a45261a4c21f12934c6f50429480610a86f52401499e1a08eb4a4cb220441288b9092d498e38a8736a4c3186c30e853b1d71497e28d853aa4bb1c3c39c5255926a251a929c05f047d493e4ae8894a46f02dc8d65227847608f400e86cd05890e5638a8ec2841b1bfc108400ba44e0e54913820d00161bfc46f8ec91cfa3aa423983cf1d2e494c74f5227841a002c2369227246e3a7c92a8e97241e3b241ea924ea4b711b492bc0b10585493e7258047028a085c36483b2a46f48dc913c20d00160b9473e92271d2e493c74f8ea924a711b42388eb507fa0ebc1d687b5028a3b241ed8e4aa49f489c74b820d001611b4921cea9079a0f3c72592419d9248e60a29218a44f0834172800b1cfa0ad62398ea88473256c43a420d87de3a2c0f981f503ee39c473e8e97248209c474f9227041a3aa41e683cf09ee392c764814524321ed415a82b7055e11f42418238a44f07cc738924104e23a7c91c8e4b008e085c37f9226a48307d473e88df85ca250a005c00b11be48c6163894291bf002c1f78e8b24621bec108821505ce00640238ea91cfa392c1ed83c11d923a5c3da83b12486237c90f523180160e5476283ef1d161bd4920492780961c0410a44ff8dfe0e56021821485431c3c39b400b85423a5c927925b05ca496c92b82891d8609c4738870b24a60a8474b82451cfa48c490f8395110620a443b8223001613fc76286dd124d13fe929925b1cfa487c440882505423a5c92b83ef1d163aa41e184ff1d91496e02182a11d2e085c37f8ec907863aa292cc82b10f1249e9228743111620ce3618833124d495e1639236a4033b0c1f792011d1549561dd83bd1c964934764525385423a5c1f7925323b609c4927d24f1d3d494e17a83ef1d16493c74f82711ce20c0c1808ec71c821d4405b925185ca0b02432c93510c9493e1db8ea8a49b011c8ffc6ff042d126e2e3869285430fbc74582a11c96011c24d82170dea1bec8ff8ec2a48b1d0c153454987fa3ad224dc2a11c960514023824507de3a2c2a48e7d248a126c74f8271051248c473891db1d860f9c90f870b22f2220c44286d70f5e1ed4414882b1d9221dc49186df0446002c02686c300521d140dd8ec709121e74924c8031d95126e1508e4b093645e43da9227a44e3b2224dc5491cfa0b1c1f79243243e220441288b924923aa41e7849b1d91492e3a5869289370fbc24d8e8aa493152473e83ef2486487c441882910ee220441288d907ce0a847258ea91d8a083412283ef1d160f3c764879323063b0c38782751ce2)) (q (ReplayFast.packedGroup 6 0x485e0559216890711b41ff86cf0486018c02f8e41238a39f423e84830a923ad40ea8305038a2eaa8e2c00b1cba07c417d82c901560a94442894b10da49828d2c4b907fe469493c86cf238a090a93dc779038216b4072527987fe0eba935c6cd0da6090c933c01f0769469625c83ff24ce47148d2526789720ffc36783aea34b3a2c25c83ff243e090413f926b1cfa331e754800b1cba0b241ff8cc710d2256c4409267015639048d2833f24e73b1c75a917b8e8a45ea935cec31d1649ec25c52678016397416a81f10552485c3a2847124ce3b1a90fc2f5243e499600e802304861b3c1da521f85ea4994121801f00be0ed472086d305f6487a932c2f50d9a1c641628ec705fa39f225cce8b1ce212e417a830123b60c0c17f8e411d8e3ad405b875108fa0b1225cce8b0972256c43492619d52331e0058e5d03e20b542e48ec90f6a331c76286e7040608148fb80371d721bf431687cc998f1ed4663800b1cba07c46e886f72412080410291f70dda1b8c8bc8eb91d86100c28d80490c5a15dc29c52098dee002c72e802b006e00cc75c8e4b0a3618b429d45c983e21bac1ec8202897339c474585c91182220443a800b1cba07c41f3920907fa087c35d870d1d6a001c0298ec71c8249241548e7d0ea20cf405b82c508da3aa427684b8a493002c9288e5c8b9339c4745800b1cba17241d683b10f6a3b24928800b1cba1bac23681f1249239f423e8eb51d5213b41ec9247040549264408875054e0a9435d8007044517264408e8b001639740f88019004e051472580330b9249241d786c90f5e1ed476486eb07ba081c4378935128e002c72e83dd0dd64982924c00b1cba4924928c2d51d514926236800b1cba392c01981f1054e39f423e8eb51d5247dc2769247040117260058e5d028a392c019888110ea39c474581f10d6e1aec1108223000e014c72085c908da485c73e847d1d6a3aa48fb82d509da081c923c86d2467252c910c8bb092d485e0f882c90549172635b8741001639740a28e4b0066051c0a480231d1607c41d786c90d9e1edc3da8ec907ba081c436894b1176172414c8c21185a485c73e87451d8e0d1475a84b1039e2e0a90fc2c51cf917260058e5d07ba1d046e8921f058a39f43a28ec70ef2172432d87350aee19d475c861d19a1487e0058e5d006607c435b820710da252c45d8741242e39f43a282c91d8e0a941a292471d69485e19c82c31d6a0b1c75484ed093d48260058e5d03e20f9c1ff8e71048e08828e2c01f0759331e200814707613216379846308d610042018197139b15dc32d87130e75252633a865a915f1c540058e5d03e2082410086db1053091439b482580ca09023cbc049238915260058e5d1d5247dc1df83d91d2e3b241ff83ef8f6a45e2005c3ef1d1625242a4800b04ea48ca242c7b5075d06ee93282aa8017482473e8c8500163aa20dcc1bb037200a2005c3ef1d1625242a482711d3e13dc9048e7d24e6002c63f88251d2e11cc63e8485097e13043cb8c68904b0fbc74589490a9209c474f84f7241239f40fa92730016209475a82f908e2499415348258a92482473e927300160fbc74588af081e1e5e17e82fb1d8e390435ec71900be46922a4c3ef1d163aa427e894907de1af41448ec31d161e4c76282f112921af41448ec307de091493992091cfa39c48ed870b0f2e479441288b90a92002c63f845924f247f23cbd2091cfa1d0c76286fb08a6482490b8e7c8a9339c474b8949048a482473e81f507de476c35e82891d861c2c3cb8883105221dc11083f31d6a216c7208e8b2442487c4a4820b24120fbc8ed8e7d03ea39c412286bd05123b0c3858e970f2e220c4148877044601342a4800b139a3aa40148473198e06e42455221a4120fbc8ed9273001631a47388949048a482473e81f507de476c35e82891d861c2c3cb8883105221dc11083f31d6a216c7208e8b243f0d1492847979ce2252435e82891d861c2c90483ef23b639f4939824500160ad43cb4c858e8632123cbc1f5054e0a943608007001a088c91283a08d7b48241f791db1ce239f40fa8949048a3a7c14e86f50d7a1e5c74b83eb044221dc414888308a6482473e81f5056a487a3cbc6bd1d3e48241f791db1ce239f40fa8949048a1e5c75a83ed044221dc41488832442487c923c4711d5122be4578c7e8f2f1e5c91051e583ea21d4440822311b3001c15448af98d2131c26091fc8f2f1e5c1f782f123051e5e4a486bd07de3a7c90491db1ce239f40fa9273048a1e5c1f3822110ee20a444188d91c8202ac45748d9a4120fbc8ed800b1d160d1428184cb19911e5e1f7920923b61e5c46c48afa42e0aa23cbc94907de1af474f85492412476c7388e7d24e609140058e8b1102220c4128829112621dc42d8e411d5213dc1b881110f2d1af61f78e9f2412476c7388e8b0e1a3b1c91086bd07ce0fac1f68e971d6a23644408825112622bc27b8ea891b3482473e81f5243e11b41d787b505e2200c3fe48af9d3e39c435e83ed1d6a0fac74b83e712921c34763854924120fbc8ed9273048a002c7458371022248043cbc34519921e5c00f84d1020d1e5e26283ac8d7b25249108e710e1a3b1c1f7920923b639f40fa82451d161af4003821f10ee0bc44148ea91d8a220c90f84710f2e1afe9248eb48d7b2524910820b1ce21c3476387050d7e) (q (ReplayFast.packedGroup 6 0x4a7609f81450f8d479638691e48f8f002c72e8e4b00663a7c1e587c6998f002c72e81f11d3e3aa437383cb0492080c434895b10ea220435f8eb510da252c45d82ab253202ac720812b198e47cc24c4cc78a1e0e3235fc3ed0d7d06ee2008e9f0016397475483cb05de3b1437387410d9a0b8473e82c703e2331c1048203000609149478eb509d611c40dd528f864e103c11e4cc79d521d04163800b1cba07c4434895b11024a3c155846d198d4a3e436894b1176100474f800b1cba3aa41e586cd058e02ac720805f065247de121840f1d6a13ac42c4cc78e82002c72e81f105560aa423882f51d6a103c93548af858e100474f800b1cba07c410482010dc6092476188af1ce118ae0f88249062e0882241c00b1cba0c7c1908e711d6a0924937440385c239f2200d28f07fa120c2008511080620222c6c0b7253914ee3a6875f093b1bdc3fb44019d524a3c1ff8e7107fa3ad429d83a7080610041f38483001639740f8862b1c9647dc0198cc71cfa163424e82c705b6243476280b10e9a0b0419283231d8e3904386875f00a61bbc1138ec310ea0934642c95b10d2081a24ec00b23ee3aa4236849d190916360058e5d1ba21bac371858c990b002c72e8e4b006647dc0f88dd11909331e0058e5d1c9600cc8fb8ea903e2374416792b312b621a4642c209198e1bac2c6cec30b1a3b22315c48325560bbc9558ea9001639743158eb9256a39f41678dd1090614ec955862b1d724ad473e928f07fe39c41fe8eb5121a3aa41f3846d001639740f892b312b621a49538cc71d860a3c64252a7801639740f88003054a220c4ae88c3254d4ad637c92798e9a1d7a315d2ab1d524a3c1ff8e7107fa3ad429d83a707ce002c72e81f10a421bb401b92791cfa0b3c315886912b64ace43a88810d7d18ae754800b1cba07c41048205198e0f641228ec31d921bbc31552b18016397416781f122f60a9476380ab0662390293cd28f07fe39c41fe8eb5121a4aac754853b07ce11b4241800b1cba07c43a6804101624a9c06682c1118a04ac192894b1c823b1c43c9278a5574aac76252af8d76089a315c7cd0e6e1cf431587130b094aae94783ff1ce214ec1fe840109063aa41f392ab05c24ab60d88488a5573ad448680410016397416d8eb508da07c495388c7126a221c9228e7d01620334095919b1c8213bc0e28b9ca54f010495480cd015a4a9a954c12b254f390427784b7838a12da2c6c6f10b194a5616d8ea8a3c34784014528fa51e4a5494f87faa54b04ac1c552a3a45a21a2947c53b03624a3a950c015020d4a7e3da83b091c32444470529d86460b02947c48305de4a3a94dc23910d14a660058e5d03e20bd41979285054d4a5e2858277064e0e1a949c6c925231b4c3af4cc78016397437181f1198d4a3e6e88693037e1d2c8bc86c90ebd331e10482050a92273224ec86d129622ec24e49cd849a39c22c6c28f139914ee9478483001639742c684e91d52331c761828f0a76100420192931d920f6494852938f6a48648f89292a523002c72e81f11ba21bac24f88bb129621b410480370e7a15dc75c453b9d52002c72e83af075a1ebc3da813f029205147648e4b23ee1bac019853b0f89331e241858d0a223b2c947800b25220ebc1d687b5028a3b2472591f70fbe331a948c00b1cba1b8c241858d1d52142c75a928f03e20f9c1ff8e710e16093494b886912b621d44409291044a1afc0298e7d016e390294bc00b1cba07c4101929704094a460058e5d03e221d444082210d7e0bd418b8e7d235a3b1a2c6d28f001639740f8929107ce0ff41ff8eb51ce2163494b92991d861b8c385824d040a21a44ad8875044a088402982f506120c5c7208e7d246e3b1a94cd291080610042418dd1051e4a6476487b524321bc40a289cd8f9a11ac33b89cd0c614a662c6800b1cba0f647545297801639740198e4b028a486475483d91d91163694883ff1ce20ff475a840308020f9c9478483001639740f88dd1252a0ecc90c86c90dae3b24375858d0412080c0158037049a3ae476185770a6d1636369800b1cba07c4434895b10ea4a5c761870b049a1634110805305ea0c247208e7d016e0b1294bc6cf0d920a3c39b529582924a4e0a281bea5234a3c0058e5d03e20ebc1d687b5027e05147648e4b0dd600cc1ee820910de24d44288153030a1192947c483251b002c72e92831cfa4a261678ea8a5073aa40058e5d05b64a0a943c2cf05b639f4941cec501621d348e252798e1a498602982268d7f0c2423882a7054a1aec00382268a77374435f853b1cf91afe17092110d2514ee30e8eb9001639740f886eb00660824436894b117614ec37986f91d863b1424e877b0f1e11c435f8ec68a77187475c861b004e006429d51c585c20b0a8d2c5450051331e3d7800b1cba07c43758033041221bc49a89470f8512e628c861d0a55120e745800b1cba120c1238e71048a0ffc12f8ec30e2a09040318065003e37441d886c90f6e196c233867d0e75120e74584b907fe4694236848305ea498473e91c5198e002c72e86cf0e321c547638ec30dc649e28e2c46d00be471472052619d1612e48d28483066e3b1c8c187871d8620ae377827f24c5120e1ff848324c208ec121827f0e3220aa93cc00b1cba07c416482fd0e8a0a9c442894b10da081401991791c9549861ff801f0761) (ReplayFast.packedGroup 6 0x88473e870d24de3b1c18dc751057d0c3e18d8eb5001a100474f800b1cba07c4643824904c61f1c7388ec31cfa13ec720830f01563aa427591f308e22c4c15284351106257446184b688271edc20992670481321e75a800d190e39f475491f308e23042643c00d0636100c2008afb230a05141d986d30f6e0afc192880e8637100c75a8ea923e60c6c6438e7d23ee1f1e00684011d3e002c72e824904c639c476187150f8d321e8f984011d3e13ac006800b1cba07c42388c110492098c7388ec309f6390418780ab054a220c4ae88c3190e0f9c25b4c879822321c21b8c988637479475491f308023a7c75a84eb030a100c006824506f21414434886b12b6257443a88811162113c18d83e707da39f4738847122f631b4763830f0e323904920c05f0485479675491f308023a7c75a84eb0806003464984711cfa479412291f78a0a21a4435895b12ba21d4458831aa3cb100474f84eb001a47cc64984711cfa002c72e8c1323ca092415f8e710d9a1f1a8f9c00b250e39728f2c4eb001639746098c93049211c4738831f1cf9331e377882d8e2a09ec39b47c7863e0af400e823e8d7f02c415e431b830a100c75a800d08023a7c24182bd057e007400b8023004a02dc3698751076a390476383e702ee0c6c22791a918da129c5ca44038802490c74f42a1881e1c5413d832704790036006840284631f843e140e58e8a4792006c401001a039473841bb8de20a82072c2c71d523a7c0058e5d07960924282886912b61afc0dd91e501c906ee0058e5d1d3e092435f874501cb3b1c1638ea91d3e002c72e83cb0a0a21b44a588bb100647cc24f400d88023a7c0058e5d1d520f2c16381f1001a03941318ec30e2a13ec9478e411d6a02ac187882c81cb100474f800b1cba0f2c0728185058e1414434886b12b6257444088b1046206ec193832b24e506ee0058e5d03e2331c11e801f00be1b3c38c83b51c823b1c23680ab0e8a0c4c156400d88023a7c0058e5d1d520f2c16381f1048a0dcc282886912b622040dd8719001a11fe7638e41072b1d1418980ab055106ee07281851d52091416384011d3e002c72e83cb0a0a21ac4ae88b1046221a44ad884511020dcc1bf8243009a017c72083951d6a11fc1898ec7100606ea23fc0ab001639740f882a5055211b43a0874509ce49ec76343958156128418792408463100474f800b1cba0f2c1f3840f089e13ac75a40e588fe39c4072805f06520e541708e7d058e100474f800b1cba3aa41e5850510da252c45d91f7001b017c663839508023a7c0058e5d07961414437893510a221a44ad88810d9e1b4411887191d8e1d1494e8401001639740f883b508da0aac054800d005201043e34cc7872a100474f800b1cba0f2c282886912b6220411f823b0e32103c93944fb86521c5413d9252872b100474f800b1cba09141318395047d039623f8e7105c239f472080e5061e0c4c75a8ec70e324a3c12288031d5206ee76582c708023a7c0058e5d07961414436894b117613ec24f40e585c239f4055847f1ce206ec16384011d3e002c72e81f11d520f2c6639241064e103c282886912b6220442282a9054a1d142368ec70e321de494782430b5a0dfc02680e50382139a282c00b1cba07c42825241858e002c72e81f11d6a11c41528885129621b410186e705de3b12663c4011d3e002c72e8ea9079611fc73882e11cfa0b1c0f8824504c63b0c38a928f1d6a20b62758471105911fe1708e7d058e100474f800b1cba092435f847f1c82126c457c053061607c445782230d6a1aec10192a3234d22be0f8887510ee256c4ae88691106080c35b91a68d7f002c72e8249058e07c475a83ed1d520f2c959895b10d2141610185c904021b9c76492091d8911fe2008e9f0016397412482e11cfa11fc2828ec710063b2c16384011d3e002c72e81f11d5247cc1e582ef1d8a1b9c101886b10da25744a588b11176126423686be8a0b100474f800b1cba092416381f10e8a0c3438691e50442256c43b886912ba220c1548003115e126e1e58ea888ff0cb4663847f0936200c763449b88023a7c1708e7d061a126c59284f91d51126e2008e9f085610c4664447f9d960cb466383e708fe100474f800b1cba09240dd82e11cfa0b1c282849b085646146e8846d1d524904955c3ef1d91490692385c8917b24d445e4dd1828a0eb224dce9f0a0a0cb40058e5d049208646e88b2516020c3414d8ec70e1e126c3bc447f88fe07242734cc788023a7c0058e5d0492143c1bf83831d520f2c57d84011d3e002c72e8ea9079609243588a5b08023a7c0058e5d0492079461946bf88023a7c228844f0fc249048c241bb858e100474f800b1cba0bbc7628ea9037639c412486bf07ce002c72e81f10dce100474f83cb040621b44a588bb198e11b49534cc78da6331a8d3c0ab06160aa2663c00b1cba07c437384011d3e0f2c101886b12ba22c427c844f241a461235fc2c705c239f43a081bb1ce2100474f800b1cba09240f882ef1d8a1b9c75483cb040621a44ad91e51d8e21d444086bf1d6a21b44a588bb0da6331c1bf838106e64a9c23683b509ce008c0a48147234e0732953c4011d3e13e40058e5d0796125a8d3c6d309ba499c8d351e5861a4792663c00b1cba07c42008e9f1d521b9c1e58249040621bc49a88510e821b4c663846d076a)))) (q (q (ReplayFast.packedGroup 6 0x89c00080531c820c8c73e82d1056a3aa2201c2f90ef63b1217cd20901ca3ad417a800d1d2e002c72e81f11d5211bc1df82b5059e39f4191831f1c8239c402983f3044e21d443c895b129621a446282c7040e4aa425b8245071d0ad60068e97001639741df80e51d6a11bc17a81f1041221a44ad887511020a9c24b8e7d1ce20c8c1f992611c810a861138007055903960058e5d01ca39f494482a081cb03940058e5d06420ccc74582471ce10a86072800b1cba07c415a894b110a0a8474582471ce20d0419f847e856b039412282f5001639740f88879056a0c9c196832f1ce23904763824900a61c3474f82270a160f9c23142b585f2227443680e500163974745825b048e3a7c73883412306003474b800b1cba07c42018ec9078e1ec410480050569100e0058e5d03e248242a4820885f32274072800d1d2e002c72e81f10d7207f417c8e4b02820ad615a83a085f3002c72e86eb1d921bb43cb8eb881cb003474b800b1cba07c40728e71064e0ccc1a0833f1d1639f47638e4105920e54442894b10da0be2072c0e51d5110060f8886d10f20814000821e81cb100473e800d1d2e002c72e83bf059e100473e800b1cba230c45788691c82256c1a280e51d8d10060068e9700163974190833b1d163b1c386927510ea256c4349251001a3a5c0058e5d05f3230c118c3bf1d5100360058e5d03e2100474f800d1d16096c208840310b2120c434895b10ea08c473882f90c563ad43e38e7d067249c472047c78c563ad417c82311ce210442018859090621a44ad84011d3e002c72e800d1d16096c07288af245518ae17c82f5046239c4208840310b2120c434895b110221d42008e9f001639740068e8b04b607c41f6926f0442087c73e86bb11b10be62008e9f001639740068e8b04b608c414a862b23b610442018c20846310442018859090621bc49a894710d2256c440800d1d16100474f800b1cba07c417c8eb5081e487c45d926b24ca1f1c1628e411cfa02ac1ca82a91d8e1adc36087190486007c1da88030f6a3b2c1188ec891770be475a841108062164241886912b622040058e5d03e20ccc1a0833f08fe39f23e3c05f09360a7c11d42f988023a7c0058e5d001a3a2c12d841105f20f9c90f84f110b2100c241886b12ba22541b887c718420a7c24d920090b300349248e8a8f8f0034745841105f20f9c90f84011d3e13c4201800b1cba096c241886910d6256c4ae8881112a0dc442c8e7d117639041a187c69177003408c8e8a90b3104400688ba85f3003420882f910b239f445dc337230622c63a680b105d20b0a42cc2f905ea100474f800d1d1613c420884030016397412d82c9090621a4435895b12ba220444a83710f8e0d0c90047c79d16002c72e82c91d8e45ec75442f9801a3a2c3158e7d05f2100474f84f100163974164825b0822100c241886b12ba22541b888b1089e21a44ad88c103ae12f2315c0b1082200348d682c50e9a460a23ed24f10d510462008e9f001639740068e8b08da104475a84f11d520f2c16a924708f914161f6870d0c55126e38a92408907100474f800b1cba0034745825b118511f62008e9f001639740068e8b04b60f2c282441188da11f42008e9f0016397475483cb001a3a2c73e82c909ee096c923850487e302ec34942ab864200ae3a682be801b0034946802b1d510a861979285001639740f882f5065a0aa40558e4080571004150800d08061414436894b11763a7c27c849e801b0a84015800d08023a7c0058e5d03e211b423e8e7d1d520f2c167850510d2256c440929908223b143a183f105551046015847d1cfa002c72e8ea9059e11b42008e9f07960a84282886912b6220494c800d03e2104415283f1815202ac1f88e40854300ac2008e9f0016397412482631ce20a847614411805611f473e800d08020bd4208801d015a3904189830b1d8e39c438c840f0485104617a800b1cba3aa416783f11c820c4c20887491d8d0fc674f812b019a00540208107098646140cd83f088230c4c763875f10061272015c00d00163974208802b05ea3aa416d82cf1d8a39f43a6830f81620b02015c30f082211b475a800d08023a7c0058e5d1d520b6c1678ec51cfa1d3405882c1063e120c0158e7110f20fb44a588c5255100ae208800d08023a7c0058e5d03e202c475480cd07960b6c01580451d8a3ae43a686ed05820c7c2418e7110ea0924642441188023a7c0058e5d0936104225bc4e9096d125e17a831f256239f2208c30f10b21f1c274846d1d6a00342008e9f001639740d88ea9092e22ec4a5886d118609241318e711d86104427d8e4103aa07145cb48598f8e0c3c486824510b1321e93b886c90b313a42368859118621b44a592211d5121662008e9f0016216472e490d801a24342008e9f0016397442c8c0c921b100474f800b1cba09241318e711d861c54120801f07621b2439b48c38a0a3aa242cc3d107a64aac72547c78016397475a800d08023a7c279849b18fd0c3e75a830f1d52100c12291f30a0a21b44a588bb08023a7c275800b0f8e0a6c006890d1d8a230c42c8e7c921b100c12291f30a0a21b44a588bb121a39f423892a6921b100400587c705363b0c0068dd30ea2488a461c74d1ba51f1e122827b1ce23aa4006890d08023a7c1f68403001639740f891f30a0a21a44ad88752566) (q (ReplayFast.packedGroup 6 0x1fbc4a6895512c224fc48588eb0c8a1574308860f0a42306c0b0863098173a5c6078c1f182610cc74f8c1d1816295c0f18eb915ed23ee49f88fa9d7305cc8e78c0f183e10cc60581ab037e057c75ac0ad0199302e0d58c1f181e1f4c8ec8c150cda302c8fd86ad1836193433d8611239e2bdc07a816d18321a7429f8645121625844a689469817307c33685d50c02306460b87270d3a14fc2c887ef129a258447a85b50b66033c3b381d109ca302a74fce97183e304c4db869b0cd2079c0f48af714ae05cc42f91cf019e039c07a8c191d3e19dc33e8c1b182a1a542ef853f0d52244c4b088f50b6a164460b4e9f8f8e118c0cf4e97983e20546094e8b8fa610b48cc4e71898a1452725c8230d5d374e26e919a990b20743574c218cda251e39387ee8c57245c315889890eb06ac43a49238cce17dc354482589a6121c24483a710491ce638a8738923702bc014490d80fe241605f87c691cf130c8cd486191ae2182454c953115123662688808918b13448c448c38626427245dc4dd101d18ce30986329173184c31748ad923a246a44fc7490739029e2a2865a814b029400a80a691371bbc39c4899829a058460d86110cbe188a443c39321c9220e3b687730db122061af90a090f30e4c86c4875899205fc0e7486d80fe022c8de485f82fa474a42cc1b501ce073242bc8d7115920b63a682c0905305840df482585761b623e3c15f02b200a2382c5410b151b062b186b992061ade4af88e68c57254c48244d589aa05fc8cd454982e6067a25bc70f100d120e48e885e88ff246c48e895688fb05cc8cd4205806e0812200c6750c610e86058833724050e6e03b82b590ea256c41d42a78e3a1c6c32d42a18fb620220fec71d1049052636981490765039602c823e800b002c72e82a11d1649441508e8b03fa08c420080e51d6a3aa4276839b1ce20ad417a800d1d2e002c72e81f108fa001424c88b912b6220415383a0800b07c435b86c1000911f61508e8b0462039475a8ea909da0ad4919889c880308c40728eb505423a2c75484ed056a491a1d0ce7d066a48021cfc91d10ad08c60068e97001608c472e41fd85423a2c0728eb509ea07f21cdc2a11d16002c72e8247001a3a5c0728eb507e60ad417a81f1118621a44ad88751132087c004839a83fb0ad41508e8b01ca3ad417a800d1d2e002c72e81f1073e39040fe8e7106860cd47638e7d0e8a0a9c441895d112a0dc4122825f08f907f61f9824706e2225c4a581fd08010e7e1508e8b01ca3ad417a800d1d2e002c72e81f1073e39c41f9824700a60dc491f821e873f0e8474f847f129615241cf447f856a0a8474582f5001639744428897242e0dc473e824504be0cdc23ecec32306104638a84038dde1cda1cfc2b505423a2c0068e97001639740f8886d113a230c12f8ec30e2a0e7c461824505f10e861508e8b05ea003474b800b1cba0ee412d837108fa230a1cfcec90dd61ec4002c209000a0e821cec6ef0ebd0ad60068e9701ca11fc75a42a181ca3ad417a800d1d2e002c72e81f1056a3b241e386eb0f620a8423684751cfa0c8c18f83251c8239c4763805307e61c34113887510ee256c4ae886911360e7c002928304110a860068e97056a3b243d8800b1cba1bac1e382f503e2104473e82a11ce20cac19484031d8e390405582ad110a252c436889d12460e84002801104121b0c16887071d8a331c76142a1882239f40068e97056a3b243d8800b1cba0f1c0728eb505ea07c41f9839d113e24d443d8887090639041988ec70e8a1c3415044838156014c95782ac8823003474b82b51d921ec40058e5d078e039475a82f503e20c8c18f83251c8239c476383f300a61c341ce9225044d0ad60058e5d08220ad436d86e71d8a120c24bc2e324f1120e20882b501ca3ad417a800d1d2e002c72e8e7d08ea125c72083291ce2120c1f98885129607f2241c0e51d6a003474b847505ea120a0fec6b90d6a07c443c889d044207f41ce449781ca125c0058e5d08220ad43718ec30dce3b140678cc706a1125e20882b50d6a039475a82f5001a3a5c0058e5d03e20c9419583311cfa39c4720847507e6014c0558227240e0ab2208c0e51d6a0bd40068e97001639740f886bb080639c41f984111d8e0c941988e7d1c8211d4029822710ee25744418483a5623aa2208c00d1d2e039475a847f05ea002c72e81f1080639c435d800d1d2e039475a83f30e8a39f41918e4100a6089c43b895d11361b04118839c88070c7c19592851cf90ad60728eb5001a3a5c15a870508060fcc1f48e711d3e0cac13b8ec70e0e0be476144038e0a039475a82f5001a3a5c0058e5d03e2100c763832506560cc473e8e711c8211d4385805301563b0c15686f1110a252c43c8829043d100e382870d0e0e39c4761827b05f31bc439b42b585f23b1420182b51d8d100e0728eb505ea003474b800b1cba07c4192832b066239f47388e4108060fcc029888524b2089a15ac2f91d8a039475a82f5001a3a5c0058e5d056a257443588831136100c73e841108ff11bc75444118016397494a800d1d2e039475a831f1ce20fcc0058e5d046207c41cd80050411100e0f8847505a2491215ac87701ca3ad40058e5d08063b0c37882b51d3e14144168e70856b1bc417c8ec501ca3ad417a800d1d2e002c72e81f1051e1cdc38a8e7107e6) (ReplayFast.packedGroup 6 0x498465086730c6218cc3e580c50a6d1ade2ae86b70b4149e6062812d017e49e2959c17900514a0e32691ce801b2c54006928319494a8e37e8536a507111463f527b9132187a006c00d243b2074358400d962a270c6518ca52546003493d8b9d0356217c90e866b0d2a31fc3e08623121220e4941818e801b4a8c58a8ca3138605340ed800d17394a8e65189c32546328493d924f17394ac63719176a55f06c40df52ab86f604f2951cca30d2a329458a866b254631fc3e08623236e2454954c8130d514a9e35491b90c454a8e0c38b14a4f7076c58a400d8356031442f80bf24f600a4006924582f2052a91dd261162948769248ca0a3d746dc31049479026251a8e8c0131241469e40e82a0a32f20744db51938de614da738c2290841258e117923a92bf257c3f349618f76463a4afc63f0ab9257639388130fe1256e2c885b292a71bcc2994951807600fc318405b80b6196a0bdc17b0051252e2d085b311ea23b20adc67702b524fe00a921c926b109c8c949318cca465a475c3db11d5249640f8e70840b1bb4102491d83e6469a46bc25123a11a7612c91ea874707d4922421f83e6087a0fbc1f70745088e0f98222844f07cc113422183e60882154c1f505510a960fa82a4855b07d415645298a3214a2295c5190a5518963088624840707c4101420983e208222dac69d0b69188e30886228c3f184430f46a98d361aa20e3c69f038d16e634e85b88b671a742d945b78d3a16da103c1f1040d08060f882009147235c4514645923a191241fc94b107d243e4ae890e904f257441348db92ba236a435c95d10d523ce49f88f2909f24fc427491f92a62542477c95f11dd22864af88a0911b257c44648b592c222d2447c961111d232646489629223232449848e39192238a433c91110cd2136488884c9083244442048c7926a231a459c9351165214649a88508d87256c36148c192b62302422c95b10891b0e48f86c292432494361490f92421b0a322c90f0c894a76385822583e60892491c69b12454a660d5922382e6073a8c7c7d3231d472e33e92228803184c20044138e36104a296c0350a590e560fa83949cbb1c648e545338a3614ca29cc51b0a711ee630b87b8829718640a546358c2618d2318c6130c61167628f859c8a6b146c29a45378a3614da005c00b1cb92dfe2658b7e9d7f0b7c75f5295818a02fc947c0290f8e05c40ce528d8cf21aba944c03f01394a1e0d5928582fe137c0ea528382d605b45ce91d319114a062a1865aa4f7217c05f812924f300a493bc179239d49d62a085ff0b1549ce2c885a0a4e300ec051801f02cd49be42c8028a4d703cc0db84d903a1499e01c809ca4cb1b3c39b526182a231fa317c6130f9618ba25bc7d9096d49463e08c7ea49f06ac42f9249837e05940ae9247817e00a2921c5410cb523ae1ea83dd1f55056e0cf81a302b623aa920c56f0cb548fe29f91b50abe1ade35b88eea4671ae42ae522b91321fb2073c0e701da00a2912d1df0a1123a64a988e8a41348242ae522382e6025c0ce52218bae32d244ec94b1139487e21b921b8fa61fba90bc4e30541482647a88e48c43184431052078e923b1a8b2c52322c9481629f8560a4071eb4900c95112a624ea417c5f11939004e0098911105d47de3dd87f0a3e705dc64451e58336476e0ce817708c546be32b819c983b30744aa4b178cf61aba47ac96111e901be035806f162d307e31e863b07f530763d5893d927e24f260dc24b1d0518be297862e982b1f6c60a88ba88fb137423e489191ae224260ac4d7036e305424491af2409306644c87ea982f1eec3fb4c1582fe304e0db81d4981b1ea43ab87fa883715b432d44198832196420d4b7f8fb6295a57bc16102ee19dc0cf4a57903e20224dbc4d70541240e2e0810c90db025c8dd460fa3b62dfc3078af703b630744368673183630640eb8a5723b230540ec8c13183e26dc411873d182e1c9c2919165008a14d2436d1db16fe183c57b81db183a0764481460f90da307433d860f1207392c609460f90da307433d86af10221ab4307817723b62dfc60f81dd14ae476460a8c170cda1c9c48181370339240e60f814d02c2303460d843f0f82184434c87f10c4622668db894e90db47cc33b8c1b0d2a19f460a91db16fe078460991e50c1e116c0ef8a570d3e26dc491891512be240c44c886d037d23ae045807f0051226634a8c1f11d622628f9d1db16fe0784609860f08b6077c52b8177136e067c48681a2a3cb183c40887db099620228edc60f23a706ac8cdc17f09c6073a8ccc7c10fd54616309921a916f257c45b51838c22148c30f517b80720332608cec907f122964b088a4981f1db4763462b815a00a2307c60f103e1fdc3fc86f70c563074725864b100e302e3a4875e8c57303c307881f18162dfc0b7869f0fee1eec60c8c1f0fa619a40ed8af70c5606c460884b1181a10b47458ecb8fd63b2694088a490db21b40cd462b983e19a460c81bf1052306c60b8c0d0d2a17c43e0862b0d51242e4b0890b0c893b1e3ea87d90db1306660c8c1d10221abc32588071d731fdc3fc8e9f8e923a5e37b875e9833204c60f4c0b918a134432c880891d71f0460648d591ae2352307ce97181e307c60984330fa6302c5bf869f02de07640ee81e115ee295c60e867b0d5a47642ea8601182a306433687270a7e))) (q (ReplayFast.packedGroup 6 0x40122d4cb7b26e207940e680f515b108766c18b7d1ac237146808dbd0cca05b41c986990c4624044838909114a23cc41c83f50b4e16a4498821d0242149c29180771036232442145c388be059c0d6850d0ff21fdc37b938b084a11640a69379004618640a18dd126d24e1c3e686d30d2616743d99381003e1b3c12187bb0a16128440985c31b7235e45b88d550cc605b474588ab114a0e7c4a68931263e01a439082988b871a4c96887f70f76128496780c909a2201c08385c30cb619749c68857271f2d1c5eb81d715514e365f18b5303ae2aca42bc393271a294c51d8ad702d61a643118e8b10ae24229c6c5f51dee046483f538b85e2085a9c3c7f90fee1bdc3e686d30d2616743d99381270e2cf469b81db03ca2f2c54e80f503994e1e26892cf0192204c9bdca9b1792075c59d53698c3214343fc81ad00461fdc37b87cd0da61a4c2ce87b3270210949bd87f90d261fdc37b87cd0f661eec26888070b86196c967865d01924d9c9c38d3326d22a6a9c3d3870fa64e1459c938983b62f1a9c3cb2d03b62eea9bdc619035a008c9c086930b3a13449bd53858d2a4baa9c1c16d1d154dee34987f70f76201c2e1865b259e1974064936726f64e0c9b48b7903ae30129b4d38503ae2ffc9b48bd6a70b2d1c9b48b70a70707940ef8af10bf64a9a9bdd37b270a076c51c938314694e165288a4f270717c4953537b95522b4456b93698fa64dea9b3d36926cd4e06358869325a216729bcc45f036201040b38023028a4de428684c126bd4d9659e936517954dfe331937d8f824dee34c92eaa6f3117c020816726ef051449653758a4618829b9cb4503ae2a9a9b8cb7b1b8a076c603536f968a076c5ea536d8fd64dae23f86a8a6d34da457a81df16f94da60f281d718114d9e51e8a5503b62b6a3dbc7b722f14d960eb8a9ca6c7148c8f9536181560bec152535f89161fe49aec2e910594d6e3e687f4a6b3075c60342b7856e1b629abc04102cd4d5604d845d02ee46ea9a9c53102ca10029a8d2f70b714d3e38a8242a40f131490387f6a69b005c04f534b8cc24b029a4c0b700514d1e37787fca68b21742dc53438762008c00c80cca6834ccc40f87f90dee06c4262880b14ae1d24328923d1d8d4cfe2a687eca67b19242e5533b8a4644a299cc65903a94cde39887330db14cd6999881f240f1fe437b8a57240e202a999c81f0fed4cc637b87cca65f1bdc996c7490db14cae15d8488a6531c5400a8240a64f0824992c8e310e54c8e3b8876b0db14c8637c8536a63f1f4c21687ec836b06d407d81cc8ac316fc0e6400d8ac2003498ec67b19094c6e3b387a8a633187c98bd2bf0b5547ce34c91b5257e187a652c64512ad328e4308958993b10b43f54c7f8caa162a2b0c00d0ac2058463f4c9b8a82172a63fc00d0ac219dc65186310c66329429087bb0cd2204c63f8c9b0bee1c9c989891712461a5c64e4c89810a05d40ce4c7f9946158465288130cd2003433b86330f7631fc64e85f10d2e1aa448b891f262a183c04d91f30fd61f4c644845d02ee46fa8f9c00d084a10b48f991bea62b1ca422187f0a627247c474895ea623025c0cd530f8c9619640ce530d808a14d2985c53f12b54aee34a865f0bd6148c95d52f181e200a207cc0f901fe00a2928c72d243d32868de81be905f135c4074561905e326c6518ca10bee329440992f1194632844178c9b194a4c2c34a88131246245c474891f0e4e17dc32f800d033601a42b0863f24a21f9a985c6951026248c48b891f0cbe1094928895ca6131d5c3fc5307812a066a982c17310b2217c3e35303812a068a980c5b9022a1eaa97fc3a70f714bf6380925ea5f705cc8e752f98cb2068a97bc8fb12312e762ec895a94e714842c4482f801a19f46518ca10d2a197c4178a730bf6329440986a925e2245c48f8b9d033a067c04d84250c1e1ca463f87c10fe12e76006817303be2e7297ac0ad0f8d4bce0ba928e99271504304482f801a19f434a865f012e20bc65288130d52244c45292f1033a4abc8e5816902ee324c5ce8c8909623a2c63f52f18cbe05349538c7ea5d305d494a4b15903a485a006cb1500194b8e3098631247701149644b15962a19c4652400da5d24adc9748ca525c600345398b1519424bb464d806d0e4e48ec3608c9ca5df1b3c3e646c18a461a643608620a5db19e464252eb9832188a974c00d14e62c540f28ca2a5cf05b4215818ea5cb011429b52e38baa003453985fb0bf2328c96f8c9aa5c304048e752df8cf21ab296ec03f013d4b6e3ed84e3101d4b660d892cea5af015404f52d589ba2022969c1b125794b462de880690bb23ec42e40a780ba029a967c7f90fee1a4c37b874b0ebd4b363358151254d4b2e32187eaa59302bc06652c78ce61aca35cc5630d72187a962c039019a007404f52c3a382171c2ce521b8872486a930c5410b9946e629f85b4938700fc29a400d801a270c64e91d90bda326a0bdc18102f5327e8dc861e9387328c417800d962a00344e186030c02327464d8c9f0cde14fc652872724c248cc95b8ca0a583148c31085a1257f23cc48352a78d2a1f0495352bd900e16f4349421984320a6295dd2bb0c41270e58a8ca303b62e7400689c324f14aee8db92b9922a1aa293cc85f24f148ce34c85232466188295bc67319094ad62d987a3106f20dc4a05261829a) (q (ReplayFast.packedGroup 6 0x9142388e8b1312229c45588a51e7a22848db839f129a0f8c9cc862525ce4c7c371802f0d4a3c6e99285289b83117c069855108b210945f18d3f271a1a7c0b587d3070a153c0628d731af2026434c93990a4e4bac48087211022229428a937909424e526d8c0c9191d360610e8d069af706cc9224c878f82117c069821d08b210946ba8d8114760e146bd8d5916a62d1c3e9814f114a25346438811037e06b406480c50ff20eb458f93791162124c7d1903b059241f26c0c45f01a61f046ba8b5308b22d1c3e9821d084a341c579814f0906229406a894d1656321c40884cf266135ee6838af2890712c40b7814f035222ac24181c69aeb08749574d5f82f2239a6accb4707262d4a6abc841125d32962e0860897bf16442db4bd382da05ac5dd4b5182fa4aca597c0f303a12b4e30086b093130a0c2858f1b1eae0efc7a349878cc619b45b348d990421abc32588d88e1332943f746878ec2201a322d23f11da23d408985b48b2719e430186b28a4f198c91586228a4b04140e840d3843a117c6838ad316a2198c06985251046355c358928d0baa1fe43fb87570f764b049c045259a0e355c9c340d388b2117c10e8bd315a62d4434387d31a0e10943e0839301a605440b685250cc64abc4118d57037e4a340d683ad1bc6153c56181d717e514965e9845f043a2b4c5a880d302da054434387c10cc61f4c212869927324bac4808811114a1abc745864b0942295a069c6871a0e034a0a7c16f2761034e3e086630c221f4c4118d57037e1ac494681a70baa1fe43fb87570dee1f343d78b2f15d6261c4c48a3316c61a7c0b784b10d323a2c45388ab114a23bc8db84830c8a25342d585a72732071c98f85270a4a164c2ca814f01a61c248e84b2f8d6217543e0866325822bb40b784b11d1622944a68727263d1a1e3318d07255e10944118d570d624a342ea87f90fee1d5c3dd8b2f0d0e2d349608b4e8d0f198c3e9815102da35645ee8bdf0a9e1a1c9684d598cc61a7c9d64b2f977a2a3c0eb8b2e96a32d446abc82301921fe43fb8cff8dee4a443e64be1835a16743494b5195a62f4c10e8d07255e11645a88bc717c229441c98823251a33fa6a8c1ad075933fe5fb92af26664cc40df850b099e06b45da83ad27460d84393908096a3208c22f928d16a22d9c0eb8ac696a3117c9d5821d255e117c67f93af16a133fe5e98ad3096205bc3e9842507260fe4452894d0d5e1974393931f180f1eec9994ad3843a341c22f8ad3268e2b4c22f821d1a0e2f4c9578d8110421abc325928d1b621ac42ea8c0709624e741c286011b8214fc9578d8103521454267880719fe1d846a0c0db1a152b4e5698d3d90461ac2569c45f08b208745e98ad3167a199468385d510464a3469293650fee18043dd8d2d26c634c2685d345038d2b4e6838ad299bb06b40df4ad3a55e208c72581bf0d624a3432e81ad0baa1fe43fb83ad0eae1bdc3dd853315a62dac9608b7295a705445698d7b262e35d2569c15107263d247a2849315a6148c5fd8caf03ae03245654ad3996e300406481d715a52f4e10e92af08be11645e98d411692357c687815119ba14340df928d035a35441d687f90fee1bdc2998d570a463d647a488b108e63cc266ec45917a6117c5a4821d1a0e2f640eb8aab070a2f56411851497a7208c22c845f043a341c5e98bd5255e34f468586b11ece142c2678cdd26e603240968601191a356424983572633036c7754f6788b2117c28a838526e5341e0d581be97a7117c22c8bd317762cb468391d91ecd341e6838823182e1ac42ea86630ff21d5c9608d089ecf075c5464bd38f82198c10e845f08b2208c358928d0baa1fe43ab931902a23d9c5e88bd3262f1a64291931727314c665a08b4325831a6429193189ecf1fdc3fc928d02a21bdc3e686d30a664e8c3af80c903ae4b0455185230e4e3d9a9d9c1db16594ec62588e8aa75f075c55853ad8a9e075c55753ab9672075c54c53a99afe0e4c6ae53a785920b5c16a9054a74b0b3c168909a8307050c0c153a391924bbe9778734843b010422f821d070a0dfc06693a1802e008c0b35331a666295c3fc87b32661087610e881f0a294e7e04c8586a7374e7c5a845518cd24e6a2a7c6110a9e240448491b7121620e44a7818f0aa21fb299fc0cf038d4b065e981d71549401607b813c90ab40146b0421d899e087231bc6990b2248cc3c792c08a9f184431b86250a9e063c42a88391216256499f454f8a9e1564485894d0fd94e7e0ed8be0a73b05bc0b68af4a737198c3388b78a7331a64311456b8af615ac32d53978e261c4432d539584320fea9c5d38b0b994e4e34a8622a723204c9c2538b868a172a9c3ca951786075c59a538195262ccc0eb8bc0a6f316a43fc53698dfe1f329acc69911332264311534796f64d6456c52d18d32169c95f8622a00b2f640ed8b4899f32ea40ed8b20990f1fac8c7866316f124c60ed8bca91931bc49a3485783be076c515421d8082087240dc2c701991a960fa82c904091a8e16782d5206d170e1018c87093d16a637d938a843b117c0b381ad02861864011801f08b24de4285850d094237440a6842509d209143fb87f90f761d5c37b88b10f9a1b3c36987b304864e04349858f0b3a4b449b493870b86087435386a50d4616a4311890711e6169c6bd8d5719f20e4c81e907f05ee) (ReplayFast.packedGroup 6 0x77c68a52b381a6119a8ebc0e708cd475625884af1755474640989f487cb242445183e4a38f0c9418d4c0fa6d61fba4eeccd3054634524c0c2591ed923c6142820e916f34dc6c183931ac1149e0d4814f0962149a108c6fb0421149e45388b708ed0f8e33986ae830717ec2f88a3481cf117c07391d115c6134422f80e713024cd2073d1d1238e303c073818310262f2a0c1c0e7238e303c0c1881313d5060e268933481cf471c60791d101a61164073851b03062eec92783e2830747440c18bcb238e303c33580e701a6079452288f1122e247c90d8721122a23bc2908bc30d2e27745e092b3013249d45e28527236927768e38c0f030647445e5866b11e2245c48f91d5243523c68e891c7268a303a0c1c0d301ce146c8e38c0f0306493c478418381a6039c4ee851b23ae245c48f918f0f7618cc0ae81650c26060a8ebd1c7181e0794073851b25a203148eb52d1a38e303c335931f1529475e96880d293bb06ac31481be81cf471c60781e523a2034c30991d70c6205940ae80e7148a25b40c1c8c502fa246a073c0d323ae22e43dd863102ca471c607866b23a2184c22f8459070a277497380e71776060c8c7808100ba255c09e88ad0baa2f0c9a3c6970d51039e0d584d1247a039a4eec45901a647444ee91d711721eec3188165238e303c33592e7231e255c45688c5268b2f0c98fc697262f17c435452e793d62f2c968c85f190d475e8e880d323ae27ac5e5924f1539475e22c80d323a219344ee91d7118a29128ebc0d30cea19348e38c0f0cd6474495988c525a2245c48f91d724354b465e186970bd61aa24eec9dd1776493c54652b38cea2f044f0924ea553040407d8028a5231c8431252478da21b543bc522b8d8e1de28f9c2430fb21c6440751d1a456471c607869723a247cc3e98669084a4ccc3dd9245902617c49b6522b88be2cd48e381db181d47ce8e38c0f08be11649d951d1a38e303c22f81db1679471e06990d98ce6392a315c1b3231206ac0b2817d0c560742840c2bb0b393d9e48f8c209e9316640144f478e961672798c6750b153cae3668734981f117c59d8c0f1e56031454d4f2d808201143184f2b83ae2f246f1c0411a0d36c648f87ee81cf06cc0734c0f93d24cd46d8850d08be034c22c8c0f13d20bd46f18d15017e321c0d8801f0fee4a7c9af4de388da0bd4286845f01a6303c1c28b3b13d2184c06480bf190e320c15e808105464b3c1ab81bd1b8b39dc0c38f2a981f2cec54d81d7179213446074db1899e334a6c0c5a90dde0a626bac22b068d321e8de9248981f27a40d98bd3015a00a40be918881cf039c5e9c1b303a607440be91c681d303a40778028976b06bc0d68989811a020401445a9808616a2498c0ad021523c60f28a9c8fbf2024607880a87c70794546421d8986145210cc5230a7e1a548f991b511e223bc47489150aba1f7c35440d388be034c1f18219167608746838ae31262215a10cc3e301a6087422f82191a0e4dec498c0c9103e4ccc67f87f8907306dc0e846258c9a195c2c44219843a0f8c10c8d07126108661f182191b024e2210ccc071312142c286821907c608742688925099e076c0f28187177a267c5d58a45037e031406487f9115622c48de8b9701020a8c73b8e7905aa393a293cbc30bb22f1210cc66b0d2a188c48488391202229421281db07c6087422c8d0717a62eec0c7881f13121f4c03488ab0942142c29383fb0e4208621f1c81f07c64cc22a6cae703be28ba1f1cd7508b2087406983e30c4a117c2a88bb50a1a321c25084d10a9a2b940ef8a2d26661fe40648cfe9aa31b4c3e6454d8d2a1f0421287d31aa215349c84d518fa6204c3f58957115a1aa42f88aec8d37124c86e454d8fa61a543e086110d3610940b781df1b8a28bc6f183f907820f146d8890b0a9a187c8db894f1aa1153634a87c1084a3cb44ab88ad0a9a204c7e482892289153629087210a9a2d3404c85870baa4aa2796c7d31aa136c63e987c11b61378e3e987c11b8137163e987c1029e37064528db1929a354640987ea990f13440f281db02a2321c5e68a4710263d9424980c91731321e3e0869502a2188c8db894f1026463a5dac45f0c4a0f8c10e84591312143425084c509a2133c99981bf0ff2069c37b87cd0da64dbc9cd8393190e2bc45da816d03ca3a2c52888a7019222dc5d28493054611da643c1db03be467c51c4989903e4cc2455c04326f11896312845f043a034c6839370836706cc0bc81ce8c4b0874957862490ab0314923462587c6034c10e845f08b2189422f821d1a0e034c9b38459043a06fc0d683ad08be2d245aa8d0715ea12c41c9838501920314590849320fa436428687f926f222c47d182c9207518963128d0710a9189668381bf1aa205443128f4503b60e4c5f2462583b62f942498ba901924d9a1f1c0d3043a117c22c83e31ac22df46e281511a0e4abc6c1839326ce06fc0d680c9075a330c2498f4487c7087468380d308b20f8c50f845f16f2087460281d715ae4abc6bf93a9037e06bc0d680c9018a0eb40148cbf0102124c7a281871d290f8e10e92af0f82321c0a88d8108b2034c22f85511b8208740df81ad075a207c3fc88b107c64e3c31280c509264de478c8f2f05920e1479f43e382a20e4c1f18f2c8c4b36c49c743e3884a1f4c0a887c102da0e4c6f1854f1e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x207c90346678cce251a953c669254d1b0633086c0a4671984919495d8cce2572a04c67128e54f1e09d9408a76f17949db53c584c64f1a9c0c25d27890fde371938087ab0f541fb53b18c924ec29d2c2c92749486e338921a8d171a5434544798dfa11e2a3fc70f080510560318414a6631d4499853c1816e4f02478c03d11e1261e3388986840b07c410242ab85c60aaa473c17311cd51f63398630a8f719ec725462f8cea18ba7a4c5d10b9e151c7a45479924617dc48c893d0f59252630989489833306430f54778c2651d634992c381724b0a4a5c591129551ce3e984390fd951c60db81cc965f06ac59753bd83564ef2a37c5d30c09519640f9464a33f1b5436b86d10d96510288cc81f0a2d279e28d939d0dae1b2c3e686d50d96467c3fd49e3a232278c1e783d91f65278e87c914907a63f0a4f0c9e713c627a495d89e0a23344647f283cb229151b636886cb0e6d51aea26899aa8d319cc45c54678a36147436886cb0cf2180c2c1858501321cdaa26c81f2899518e8b490b50f0245aaa26c51b28c64e7436b86cb2899518ea3194658daa1b2c8cf87f8a8c71b5c365924507c651363e687f6a48b49144bb81d7132949160ed81df12c939ce4cb87271315260634b924491af2604a2688d71eee097473954618a36147433e8588a8bf18948dd545d8706145aa2dd3ab05e5513e3ed944ea8b3147c30a945783621a4a50ad0951df60bec8274a0f942a17642f58a0e942b28542ef8a0ca73b19dc9ce54558a3e18540d58692a8a7146c28e80970cfa161299dc5d7267551364c08e8d1f32092c7fd5441a882206436c91d11022282ca268d070a36147c28e80250042295c99984cf0ff2467c0839451248e173430684010f99514640387cd0c9618c2a26d44d0db1513e0bb865aa89b147c30a9448a897076c4cb5449837a1a4aa23c1df12e1510e243935d0915510636c91d114414cd61d8892c9e7b130428a4f279e7a3c541238f26a3a320544098a0914ae134426789b313b24744a209442a3a3204c40a8a0914ae133c4ec802116fe090c26889b323a2204428f851d248e510c06780d50b9a25dc2ff873514264dc4a23850b070a4cd2a23c66d0fa6295c26289fb09a226cc99985170f7610944f487ed288b3b240a75443902620545048a57098a27ec26889b316fe474424189e8a883147c28e80cf01b6174c50e543f9402148c50351c581624712a1ec0eb287716642e6468b8cbe1aa223cc62d0a7111de23c868b08ed50e605b8751278150de0ed81df144d50d60f28a40a6bb02c49ae84c1116150ce378873aa863005400e80cca85f0114a16c6f924bd50ae2f78d8aa853077c5185403a8062692109c71504de1bd41098015047d509e058935c8d3b07cc34e54258456019aa11d29b040d508602c809ca83f079c56e541d85861b54014541b83ce2b7aa0cc1d9174d505e0ec81e1163d505620294138e2a08f210cc66d0431504637a828b007a084a9fdc28127f5503e03b940d908221c2a05c6cd0ebd5026148838ea80f016438c8240a80b15fc050540383b62612a00c05900aa0d2a9ffcbed0a462f9a9fec869245a0e529fdc71527f3016412053f78e860aa29fac71904794fce02f823aa7e333a406b8a80a7df016411d53ed809e01da9f5d29b27b54fa63338d888f871bac3d887c2a7cf0abc24553e580a24f5a9f1c719047d4f861f68220a7bf014411253dd8e8a0aa29edc05306324f5a9ecc18d00e54f5e3868222a7ab02b408453d380a61c2c11153d188e6311a9e7c05502114f369e68b9115ba079451f53cda79a076c0ef8a24a79b2c240eb8a66a7971c6492953c98e520d6c21b908c87ef0f341e88fc687eb0fdc32183f4a78f097c1328e82a78b0b249e1c02f22ed16363a682e30b194f0619e82c0a77f238c4214f43a77e3d0c1eb8fa0a77f0f041df8f16a77b133459745b78ece17942db53bb83b607845ae53b9942e00a220ac659100e202438c8341082a090a9dac5f127694ede2ed85e11b4d4ed62f285f71b4504c62e585d3026218329d9c5790de600fc29c53b18cae15bc0ce52c18cc24b029d7c6670bbe1aa28f9c05f23e54eb60b086770c6218cc37e80c5017e14dc04b92f303394eae05882c4a75300fc37985790a6d443e887908b0f264432173c74d0df60b9c3af44358e521c9c62c4429886a10a42158b0a886b2cf421a8c34a7474e8c5be842b1ac14e8e2168445168d295e40f8a570ff14cd651089f5137e2764394843704364032998c3250581295e99a86d50d96207c28a875f06fe295c99a881f16fe144c325851b2662119c9cec1610c614e6e9cd8fb11eee095472f539ba73609241308e72a7373a84125900ca72b152c39a53918df21bf43fe42198bd60862734c727186126064c0825f04a609ac7264981930209941268e6893032604728538da71a414c7e082c921314e369c682cb05aa3e1a9c6cf99059e40c29c4c751061d47a6307872923d14e1e0c38078a70309341015379825604e42e652458cd249129b9c24d04a63e429b8ca210e4e284a9b7c0211d8d3e4e8158f93059e424a9b5d36b26de3f3416c8fbaa6df0b5416b9122a6d73e4c85482db21254d969b285f70be228329b2ca130bc228729b1d10d22261e3c887534590264db22a6d38d0a9a07940ed8a48a5cf06f431852d191921cda547ca8f177a) (q (ReplayFast.packedGroup 6 0x4614aaa92e48b57301c86c85aaa8bb08ec11e8063054d040e0818066a8a3452486382d51fc91ff63398633254651f2341c57512a214da2d5d3410b561ff452b850b103e2dfc52b84cf23ae3744a2881c10d05514640f80c90c2606f496747fd8b5607043fe9119103e2dfc99993a31ba21f2cab890ff21ae125c2a68ca388e6412a3fec81f19461ff29c7c0bd05893f9e2a289489ab30b547f347fd8ffa145c3cb83852a8604e488d910b0b3e444a651c51728ba144c1c294d704220aacaa191171f72412c87f8729059e183a4b0c675117116ae957956f0b56070440f8b7f2666295c8eb87c90a16133c1d78683a71e15341c989612ab2420a2d5d571019255bc21287572aaa1d7c40f8b7f2666295c36986d50e9203140df846723ae128428584cf075e321c4039451034e02043e785210b562cac6ac8b1f06ae420a2d5c67119461fac067894f027a23bc2ea85a58b4a1a0c2d5557381de08ac1a5556faade55c640f87f8aadf207c5bf933327461f241d788b11eaa43fc82590d718770f042398d14968b2d142268439187539a63948e68a32715cc8c9517d8e0245f2ab6c239043d55ae2df8692aad30dfc28b5567aa2e00a25a2cb07086e2d12a9bc64d0c9654dc20f55658a8a02242c455638c021672ab0c0550139557e0c48f5eaaa32a6c1b68c32aa87550c59d844316114e8e9d195511675555e2f69556aabb1bf4aadc04524bd328e338816b0fd6328c0e3555994760d84595480d8fb62032aabc5f51591554eaa98b47086e2c22aaac6f70df218d2aa9c439089a30f2aa8c4391a19553e331866d1b5d55362a2858aaa97142c87f55498bb24d1a978c0b1019903ae07592f0aa8f2dfc9c755458dfe0852aa1c445089a30ca7c5d05b206e0b547c555418a8e174a4b0c4b102de3a2c4528960aa7f15044a4553d9536523456b553b8e5a1a64291927aaa731d5c9605537845e00a2a9ac103005154ce33486970f82327aa98c2a320b554be0f28a44aa5b1f5ca8f552b82f6490aa94c1510f824e62a71d4e320dd291ea948a4703b628b2a94c1df03ca2b928e5d3052395481e0d592072311549e07a91cea40f07440569206aa4b4d548934c938b12324c2c3543d8a8250f264ec7d31939548e13c952180b2028264fc5eb0a46327c354551f8a82490ca8ed43d02f5546e2e785d30a821832a8cc7770b39545e8f18488aa2b025c33e9513a9424a52765c42d1d95544605f950f90da025c979550d8f76542e33b949caa131f0431155079d923a2aa82c4cf14ad540e2a294c292c34ccc4a68960aa0345e494f86c90da61d7c3fd54d181025342a7fc951033953f61af84a50ece14243d5893d11a153ee21f844b166552ae3e094aaa9f31c9c3948a62a9ef1d9ca7a88370f5153d63b38bdea9e70dac1b78a24a407480c3f754f186d60d9c30753e783624f9aa77c15d02ca00a2a76c1b109a646caa75c4e1234d53a640e8808a9cf1ab432485d0a9cb17b42fa8ab6a1cf4d5c0df50339f364e948194ee789b606c48d94edb9e023b6c1678ee6a07f40fc82e90e708e6448a81fd4e520aa11bc81f54e588ea11c486f54e3a0921f8c83a421785861b1c10b54e18a3a185432d4be1804618645f054df8eb21ea2a6ecb4b17b6075c55654db8d2e248aa6cc613015d030606080c7005149ee331927aa9af100c377940aa9ab0cac193880ea9a74e7433b92a329394bce32692f2a9a303bc1bd822b027a019c2a38604a99f03bc11a94c4a99b175c2f58dbea997191c329819c87cb0f949cc54c982e2052a859d0951f2a0b6c85954c78c8e194c0cf542582ea019a988c0ef23b71514a1251278cfa025c8ed9310a23f425484f861d1e7d3d5e7ab911f0c3a449a854d0a909ea13bc84a90970b3e426a854d4c709fa4294854859f2145531e891911f0b3e44828d7c649235d53162a28066a8db025ca369460a987162c2c294c18de6497aa5fc677293d52f669981e9153152ee02a8039014152e633e819d033e026c23147f18fe22522875d06d21d611cc89e54b7a96e07740f48c04a96f29440f08ad6a333198c8cc54b3a96652d60ee81e9179152ce54d94b183c229123f8c67d273a05842b4819c80fb17d42f885db15a901ee5ef88370f55000603d800100f91fa63f4863b0fe152be2f687270d8152ae34c8663295552b63e0866306d61ca460ecc1d262952ae393852324f749ec3f84ecb8fa63b2c0a754a982ee0254a53c45d03454a4629092909ce313843ed817708ba39c2a52c0fd11f926864d08028a947129c2558a9ea94305d4043819ca93f4e74a4e87cb25c9306633686990a461f0460c549d82c218caa4dc6af0c96139440454998bda52626a8c6c71aa149863e08b3a91cb17fc93041c38d3e164429f855d11ca23d448581c30b69526634c85230ce23084393894f12aa46dc8ee8621030e158aa4bc491292b0d9c2845493a55e0104a455081a55e136c49681450362184c34990810eee203ca48c7db0faa0ec2a47c6790bfa1ab2840c1b1091202fc840548d8ce205449be548ba366122415c80cca9130544919548781ee1ddc2e844df82fe137c8c45485944e077456f548389221422a40c6010d5a192432685cd0d220732a39c69926e9481e0be814300512c0e39487271605445688a81dd03c228ea88acaf303d2288a887d115221d149e1c98526928f) (ReplayFast.packedGroup 6 0x184ca8b86932356167499182dd8f961d743fd41658b5656340b293a30b5607041cb8b5f167656245a39115029e229446582dc872f05949d185ab08ca0e5c23dc1d91a3d0e5e2d581c103b2352c3e9814f09620e4ca4688a503ae36744a68abf231e486c3dd8721072e139c61087291b16314c33a809906f622e414f80c923850e5e6a587d3219e37448c28c211b1505962d581652b1907fe39385ed0f5505962d59581038205940ec91150b5655fc0b281d903fe123cac784e1072e11ac87843978fb61384407877716ee176c08882f507ce09141149121202218142a580991d4a0004028956d10750b76a4b864283ff059424785ab2afe0764ac78b2b03ba28ec1af85091196233446788f5236e247c3b58b7703fe15445bc86990f8252ac30f93150fd22da42908b090e4217fc9cf41ff8b5655fc0b281d91656563c247835f0a12232c47a876b16ee1f6c468893d119a23bc44688b50352077451d89931322186c3b686430eb20a8c49c94df05ba11dc23d87270e461c943b281ff072e1a1434489210b422384295476d932a17542f68b690a824d4ca8e89488ed7176c06d94f48c87032458f418f91f223fc48f88610c8646620b2c5ab2afe2d7c0b287db09c2203c3b087771b32176c47d8d9d2b061f6c270880f0eee36643b6952a82cb16ac5af957f2b1e3cd4ac185ab035205ac676885d1b321f6c9ac8165031e3ce479d85ab035205ac42e8d991412564c49c800d0186321c040c17b045e0204078854700cd063e0d485ab19da05ac42e8d9926b21f6c3b8876b031d4d660a686710b5636743e094ab26b24e646c58c53236e02642ff894f0fd21c842c39077a85e0e7e3cb87fa831f1d840a685ab035205ac676885d1b3219c450481652a5a41dc629872906b624e43d5800d12820e7c0c780710186321c7f38d8a9e6b16acac7957f16be560c2d581a902d633b442e8d990fb619c479a95971b3a1f04a5581512732362c48085410bfe043c99f85d0ab2f16ac0d4816b10ba366479c90771e77314c3948f3aa0ef16ac0d4816b10ba3664ac98f3bab2a24e63ac849305460d5c3d68937127224ec45a888d123e11dc16e83c70fd13ce650485d50bda362c64d854126a616640bd89489e6b16ac676816b20ee36743e081510192003418d875905463ce479a87f31e7541de2d581a919da21746cc876b0c2646b4064800d20ee200cacb485d8bb6036c0e3885d29e9566e3fc95998fee1f248ce5077801a1d6415190772aaa1d7a8d6d1ad271e06bc349559789260a8c82655938e421c9cac98d8aaa5b184c50485d50bda362c9a9862f0cea54b436c55938bfe19d42a080990b15563e2d5958f1a3e129c68a558fab1e16acac481d91ad5563e2d5958909421f6c40787612afe561c3bb84a71b32176c47d95932b1d36c63d192b5127618fc6d855958192003247dc5910ce252343e081510c7e4e642d988fb120d564e25085ab2b0e129c3ed880f0eee36643b695892b0654ae3b0952aa4031fa490087a2aa57176c2c88a092a5603246c5800d0e4e14fc3ac92b4ab2312ac69f558f9b3a129c6bf46438c86071aac6cd6b2b1707645a9558996be129c5a95587ab0e12b42538ce4ab0f561c6b55417a82e0032ac3c4b319d9561600f822f03024864211558383ae2afaa95d3532a5606bc8de8fe782f63f9aa95d3530cea184c34980af2a561672ac0cd1f03b22ceaabfc43f088a2d7a7a1d0fd07ae3eda4dfcf431f5643341e28f508b5716aca3d89beaaaf0a9c12054c78d961b4439a50ed8a3e16643e34f69a72e1cd23dcc0250d261ee42cd933698770a5424d829e937f16ac4df8161103e4ccc52b84cf0ff21bdc3e686cf0c2e1b4c36b87b32526201ca7c80c328fe1de43e38547019205d432d867d086a1834aab916c937f2dfc40f85ab255e06fca6381ad08be1fe41d688b114ae133c7b4953d18761ca461989bf2a2a55fa7b4c4350e7a30ee7b4914521da30ec838557f94ce311c6138c3d01aa120aa63c5170336531c01c813525920bbc3fc557daa02122aa4fd39d254319dc0b08829293e146c9a994a123793ba633192ea968b02b43f34b038cfa02823f3c055020d16ae2d58ee92542392c411864b0cba19e435895530baa2dfc99987bb0ff2201c3ab86f70e921d843af94f916061cf43d1893b123e1fa43f38b450fa645945a0556981a60e14aa354f981a655a2950d57d2542392c33c88230d62181c32595472afe029439e958103ae53e2abfc37f26661fe440386f70ed61d7a97ec04b25f955f6abe957eab03445c0c68eceaaff4a84aa351658e4e4592a57c189031a52baabec8232af704e43585553a72214caaa3c8230a2d54f625b92d0a7a3142c52b53598f8205449ac93149dd33ba42d592a196fe4aca930c6c70d9a1cda88cc0470429412e3ac87ac9dd316ac9e88b79223207042a89341103e2dfc52b8b5324c21fe45a384a1099e0aac0b78b2b2096554c1c2837f14762c7c06a82a31dd2383c05692a12591412e3e990ff20961fac608c47318214f469e8953d08720704aa3553da7a216ac0eb8b7f15521f4ca9e53d1a2320e149e88b7f2aa54f469a0911906fa0e141c1881f16fe388487f9571259e00ac94994d7035a412c88b83b50e524f4486b55798afe1cf2abbc5ff200955d60568106aadf1f743eb919caab3035459555438c6a))) (q (ReplayFast.packedGroup 6 0x39c466980bf010234bc2c8853f0bae31621efc3df0b6610fc0b28c1902c2553c0a683e10d321f0431191b7129e10d43f443e187be16cc0b28c1902c2057c0648daf18c61cb465f820f092a07ec39e8fc087bf16cc21f816518320584aa7814d07c20f7c9be87d323cd0f7e6d78d5d07be032465f43df82de12ac3e9843f092a0f7c6bf81b1184225344ac88a511aa0fe4284839106aa121c26d8cfc87bf12540b784ab087e3a2c1c98527114e229445088cb07be0b2428443e182ca02542d9843f183205840af85352a9e05640a68e712952117405f910b0d321f043118909236e228c4a787e91d3a284c0649537195a0e4424a83e09d3b148c74e855b26e24adc884510b943e36bc67e80c9095a32fc24a83550a12232c47a80811b7e53342c8853f18b3036c2da4c198b66059460c910b02ca52fcaa78c19255e03242d98d2319063454699852318b228dc619872d06c64594467891f11d21fbc31f85ed0ab9316668687d30e4e17b495a4c1982ca4abc06485b3087e52fcaa78c19146e47dc3e08c592a7632b46b9836322ca233c48f931498b310fca558c58a3ef10fc6d78cbf1afe318c396836322ca234449e85ed2095306621f85a1237e479c3e9816f18324664a838d72a3cf52ac6a751bf8b4210fc65f8d7f1aba05bc74588a51196525a2d9c1650b5646fc8f381611a3e16cc6ce86990cc605343e08623236e253c9bf87e90fa6352c9aa872918a5479e04b867d1412544a32ec8a50cb946fe2d58a0902ca362c33691bf084a479c0a6815902c2057c68f8d9d085a110c34c8d4b18a64dd43ed8e712952240432388b5019200348fb81b109ae258cab351f799da28246b5958723ed4ade0408604a3ef124c1518477072202fca9b51e7884a4c1c62984431a3d46fe6c591bf02c2347ca558d9ca37f347c6c594bf1b3a1a643e08523183249ec3e9872d1a9628dc62951a590da05dc6865165894e520a8b0c5410bfe530a885c42508924c1c6194db182ee026c22e91be96eb05849a994a1237a20a251bc45d260d218e9ce851b275916ce212842d10da05dc6a5418f800220fc43141658b5605942d9818e8d0f148c885465d929a46622d9c1dd0e4620742d9928d16ad16ce39192b7103a2d742a587f70ff2554c37b9165096e1cd20c7c5ab02ca1c8c34391e7031e28dc40e85db256e28e42d9928d146516ce2a587270a46181c8b6895322c1063e39191d9103a32141f186b10c9619742ea94e9100e12843b085b316ca2d9c59988a929f6063c5a648a9819246920c7c18f0ed6256c593863f29d64664a228b40831f06a447c818f1152036c0a78b2729d62d022d9c72716ea10fc59b85910a7e16cc47c88e90aba148c59c4b758e4e2dd42c8853f1b6216cc3ab88f90fea247c8fb4b7596ea52ac59b530986ce537a969c2290531479e39192d3103a523c64283e30d6228cc325865d147217543938523100e1d843bb8a2906be07fc49d91e726254ad63ac836724051a1e2d581650e4628c434392d316b51a1e8ec8b570bda1c9c2c8853f103a3214984864b0d0e4ad2969c81d15a5492633c85fd0d6547763ab85a692bf187c48391b723ba253c4af521b8e521fa28f1d517091246d63a9859c8bbb17748da46b78a7e1ada8d2c81d0fee1fe437b875f25b244863a490cf8ca2201a79dc727243538de36287789c3338bc70c82d91c6d3ce633c85410bfa161279ac51d23491c8e0ec92ed0e45388622284391a09387e2fa836129ed264e29085a493231a643939375246646dc31f894f184123ee0a692ae8e471c8c0d888fb084a11342228439185e277c68287db09ae24b44b183a51c3e492487348fb8e4606c48cb945911f6207423294e50fee1fe471091130dee1a4c303874b1d8e4b4a3fec6731e5a1ff2391c1d90e4626442228d1093231c8c0e088fb29b91c8e4c88445087206a40b58d05103a53ac66487231326387e0eb8a9093272b4c42e8d1a9323207447d92b703ae4a345488abd29562ada47dc81d0ce2476456986af07c61ac432585d5100e1d8498489911326164447d8db116ef1c9c68b49939a3652ac6c349919b12365c39385911b6124e6147846a92431f6c270880e919b030c0bd488d8eb2169a430c7db100d1db630091fa8e4b0b247e447239a2212cc6644689a3c646aa342c7d308661faa321c6ef0e69168625395908aa30d7c1b38c7681030204014447b817e03140bd439784560a6215cc0ef04560dec458834a82cb16ac0e0816505724e8c1cb8b470fa611ec59d8b5f222a4abc0a6937f21022de223dc16505720e5c2d581c1168e1f4c59d8b5f274611940d89115255e03240a680bf163e4dfc24a8b791c3e05742a843978b5611ec0ec816505724e8c2d581b11412352c3e9948d1b3a184c1cb84db0d26545c2438489057616743bb880f0c961f5476391790f9618ca1cbc5ab05724e8c6a587d3291a36740b286130362075c1cb81bf157e057405f8551a35655f21cbc1d701922afa15cc165036216ac2a88b5f1676135c3ed880f09121d441cb94ed0eee0c9415c8b1f0b3a0d9c24a8e110d250e5e0b285510362135c49683a5074e1f6c4078995072d15460ec85ab02ca06c42d084d3090e12241d282b90576439c30985508b4328240d884d70fb6203c49683a7074a0e5e1cb90e68aa31f6c40795190d250e5e0d884890ea2) (q (ReplayFast.packedGroup 6 0x108e957816102be19f40d880bf02b23cd4a61812d22c20324a2c95110f8e4bcca6284232a02118c245931104fe509c1cf956488470ffc211490da55e51644865375817e03240d884d70fb61224407875127824cc49c4813d0eee181232ec7d30cba053a8d2d35926ea0784093886326fa129ca41848f234a36e46aa8ecb8cc61f04765548d9d9232728d2d1a52a4a4d540b0948798ba36e43e0930aa9070784a22c1271a554e7e1988920a6fb049c6bc51a5884a10cc21f91a4a6eb07849b6c1271b4d4d664f091d90d4207645b1c12716c54c66642864b29d14bfe3e492fea62b049c5b8531384a24f924f0c1e1024e2782985c36b0e52257a840c4db255e06c449681452102439a955c09925554bae11794c48f571ca41b587aaa5d31504a4352cb8302533a95bc613017e032484091aaa56b011caa25281880a202293dc4250fdd1236379873688471f6c26b880f08463974246455f8a7e175c2af46b78e4e164435b5251829a28da8fbc5db1b31479e37c86f711713f9e68b8c2f1fce34128eec76711451c2633884390fa61c228dfc5970b95449e0ed8b5896eb110c5ba510b8ece0c724c8c5ed1321442602a80289fcf19b49284d5daa9e35749288dae9d3b0c4c1564e19805e081a6edc4ad19ad36fe0938b6e98c71bb41044c59815e167262bc5d7261530761b7835f145130660d8882896eb1cb43f44a7383c227860ec8b7092c72c5c232495fa44a1fa24acc1e103ba218c56849558e521c9c62b49518cf61ab249fd3531fce53ba468c66926d9229e3e087e891471eac41b85b890db0a3c39e463d8c7a4b2a427c77712411fc629e8a728f4b05340ce41698bda05a22d9c14d297116c6219843f08962cb22d5c1b129250f8647791dd0ff50596548842d1541049e093931d02c905a634c852307c1049e0b481dd024d154633186990c3d0f963ee9280874b0b94978412782ca16ac09381b1074a198c2d943a58b56049c0b281b10b6616ac68f816502d20f9409385f5074a352c21687d30cfa15442d843a58cfa15440d88a0902221f6c26b8487101e12241d283a70ec21d443d28c531b62026c22e8e71266e057c4b18ced19261f1cab380d50f2e02dc6ed47a58e520db460e45ef858e4b222d9c8291b3916c634c88fb25d5049e2d5816507ca19f4504812716ea3672093c5ab02ca0f9433e8d1f0aa235ac33181271d96352a093c16507ca4d543ed816502ee1a6433185ab07ca19f468f855102d2314c2fa836d262a1ca44a6894f12aa23d48db884f127a188c3d5814d0ec2248467680d50ed6049c6cc80692996490a2a8c7bb0f8252746ce44358886486a1f2c5ab1a3e05a46c585ef07ca367434c85230f820f8639383e087cb52fc0b243df8cee0584a69895106c505a60b48a9b02d20f7c55485ab157e10cc3e9843515ae46649bf894d029a22940a785b287bf05a454d87db02ca05dc0b4843515ae1a6433183df0b562afc21f87c126aa299c1f28ab309ae203c1b58729262a1d8493d8955295a24f42cf87a487cb05a4533843515ae1f042d58abf087e1a6433183df02ca129c2478551029a188c1f28909236e23544a7850904be1fa22a8c67d12ee52840ce8091194110d60b283df0cfa05a42d58abf02c252743e48a9b087e10d42a88aa908c616c42d9d2af156516c6236848f07260ebc866455182ee1f6c3f844358b5605a40b283df12ee05846d8809b26a652e4a6c92f287bf05a42d58165297e2afc1ef843f15350f86336895e87bf2a6c56494ab15ad0d8e0bb845d034105a60b285ab07be19f404b843528da05a423192e910d905a60b481650b560f7c21a9127012e154433e815f22c234bc2d98c33089251b40bb87db0192320c1b183e122ca34540d884d7114d15460b09126886b05a40b283df012e19f42d993551a1a1f4c21984ab02de218c69986110cc61a6421a814d02b2057c97591610f7634bc2a88d1503620324a8087fb090e122c26d94268aa315440648c828aa306a42ed869f292e0d9c46588d1021e242c49e81c70b62537a21ac9e92a2905a60b283df0b5605a4893946d02be10d42319510886b05942d583df02d2449c0a6946d0b6610fc04b867d02ee1f6c21a86630d321f0431191b7129e154445181b109ae0324453d295101e1224a6793888aa303242a848a3a62a311a2a8c6990c46242446a84a7091e53c428444358fb605941ef80970b5605a489381610cfa057c8b085b318c636fc064820f197e10d424a836303f635fc0d884d71f22203c2448325070d10d6631843f197e0d8c8b283e191a224f439485db209505a62d9843f02ca0f7c04b867d26aa218c0b4814d02b2057c1f086630d321f049be86230f9e1f4c8db89f5129e1fa439080c9017e4a546478f3525e624fcab2865b02721e5ca178e1887c3025c33e9161143e36fc06480bf252a32fc79a92f3092a530c9888139025a33f42a8931882d305942d983df26aa218c21f80970cfa0324957819d237e16840b483e10fa646649bf894d12b2229446a8e8b07f2325c1e0949487c319f404b9355294227d494a43df8b66059460c814d02c2553c1ef8d231a66148c34c8621236e253c1f08c3308921cb43f7863f0bda48ca1f0c165183205841ef8d330d32553c0a68d230a4618848db894f120223d44f0815f02b216cc1f08d0d0fa610cc61043e19a46) (ReplayFast.packedGroup 6 0xb760d886130d26516426b87db07be1224a8b91e325fe1ddc99182dd23552cfe7108b31085a2cfa6a4c5ff25d135162ff943c9a17136ca4543a580860e92684c67d0c4a0682675c4b31a71308630a923c96eb112490d4b438bee17ec55b47a38e4e1e8a51bce27059e38124c0d14920b20b3484f49598d961b5c3e6492b8f82327248dc67d2329242e34a950891f7186430b83b481fb03f4a9a48a38caa019a3f8c8db12551ee697b93ae8cbb3b0c7ea824b2045154611a942488471c9ca3c420f841e07ec2118551263a364a2b1c7c102d11576329817512351546093842383f619a42a8855d0ac6108c6a28d910fa610b432e44238ac615742a886a1084619a40fd85eb0d2e54cc3548d49122e1f4c2168f668ac715742a886a10846152c334820f03f6346468e8d050bd61a5c95d87d30d52053448b891f1fce4c1c2128c208abb15443508423041e07ec2ae85631b221f043dc8b75189a28dc0a685f7254d1ee634a8957115a248a2b1c6690d2e1a8421185eb0d52244c47a855103f6083c2ae9533140e158c6288a371ce2057c0ac8ceb0ed6365c05f80808ac71c9c33486970bd634222aec6691a3234742f586972576148c354814d122e28dc48f88e9185e1cb42ae8d0b0ac515463508423041e11fe2a594be884707ec45181fb041e108c04b8d850d2e0254431847e884719a410781fb0846361468c85511aba35143e9842d10c6364432ec7c10cba4e1447d8d648aa307ec107867d1a3231348f2814d086a218c6c844358cd21a543e088990869108e10781fb168635746df8981041e19f434b866903f61a7c2f886a91226245448b88a5236e247c2a8814d12b205bc3e9890b254e4e643f889df0f761c84211815f02b21fbc1d6842511f2068c329817525e646f43dc490b9a3a053c2118d688fe3184431087f11215256668292a71a91154633486970be21aa448b891f122a23bc48988a5041e07ec98394b9084a15443e987ef0e421894290820f0cfa19a43e987ef0e4249d40fd8423019200344ac814f233235a22a8c917123e24548db8d051a921f042a892910fd1260668b8d431b121f4c21687c1130136fe431820e9abb4d54a548a371a2e19dc0a68d7d254e3622625c16103352d0e34b81fb1aba11fc33486970be21aa448c893d041e19f48f2814d03f6312c9538b43185d312e0fd8c5116871ca45a1447f8cd2345c6258d891afa1f04354847f08693576107867702c2479247cc64b25f1157e47c88e90abd342e034863f24f6066a4afc729243d24fea579498841f35740fd820f0d42476440e8c85263222a409383e30d622b4c32584a11a322d646c88d851aca363c2ea8807088a05ac0d4853f0ec219746858d4501b653ac673420f83f6228c334895f16622d6434b85f1268e244c48a89171232229447a88ef236e247c49e8ddb16ae02641078b5d0f82154464e80c90a422cfc0068759127e1c842c385ff16b616442d3493f8f4636fc3d6420f81322d6459889850c264d4c1078b4b029e2cfc3ed904b0bfe2d6c3b58b25259653648de893f037d412e3ed93530cea184c5ac898520962c943b5951f16b5412e9a980992596248495591bd28ed376e0fd88a312be2d642f88669268e246449e8913114a2cc4393953316ba184c1078b4b029e2cfcaca85f10d2e1d64a3c87a31b7f0d5c3b089211649257e0fd895e92b3346468d86970eb249ca107d2af019242041078b0509ae25626bec5f70be236126aec1fb14e611ac6ae86a123b2049c40e873d12aa445a6aec1fb114619a40ed8b0116b21ca434b85f11a131aa448c893d168756541b2904a94e729cc5808443166129ce222844d185d02ee34480bb0581257e0ed88a3824e364a417c02f0dce081a33dc523143112de25b864323461fd2256c43308962d1a1efc7db105d07ee0fd8a7303c2049c1ef8433087e19ea1efc1e1024e07ec5398095234a152c1ef92af01924c740b0815f02b202fc65a8a191b7200a49798d2b092a0d9c3e094d10e4e257c2568cf687bf2d0c0f08a7303f6469498e81270a9635e439384a7091e0f7c6aa87d3029e3b2461043df9ce20f7c67b8db906be228a5a1c1e114e64c74a22467b9a56342433d94a894e74694539843f03c207640938b3494e707640f0812714e62d3c454931494e71c9c5394479809211e2594c22f00cd29ce0f0812703b229cc59a881d091e0f8c3588ad31b7e17545b6865d29fa2d0ca758b28960b0514a804959a55e01040d8892d0912051495b8166921b12ac6ed420f83620324344848a83f7083c0fd81e1263a1682451c7c112bd16860938c5c8387148c0e1420fa34a152c0fd844903c2083c39e931d0e5a0324486812708c634ac65a849521ed083e8d2854b0e7a07840fd931d08921cb433681c1024e083c23185a1220635e4273836b211a0ddc451848f261614243dd87c1119e542c48f8d5c914711246868c83243e477c8b2420f83f6078409391a5263a112439687db114625646bc4047808e083a4acc1e11a56123c4ac94869147078425084a709ea0714ac3880f0eee1d846be853f0bc2228a486d31d121a4dd24f0c91f114d07ee4f086a103b207ec0938b0483f707648d2854b13c21cf4350872d0892049c06480c508d6083c59a8b1903f63ec2988c43f0892112c57d51a5a34a4c749ac51a5a34a4d6448681e126da)))) (q (q (ReplayFast.packedGroup 6 0xfc90447e19e861f943f091429e8745443f1914498db098412a8f7091d731b44758f42a40f143c3fb4fa187b23e828d9c3c31f6d35066a083bd07a63e8a6a0cfab078e4332603ccd3085a132c66f4ad983ae2eda35cc5230d711fc601686df0ab2187429587f10e5d2af60ca8abc95af00bc9ef8acfa53645da55ec03b051a04bcab04ab1837e2a1e020920694732a1c55e8ab114721fdc3fc86f70f9a1ed4563c1b128852ac6543881f15792a9e261851295330bdc1fd4a518a7e350251cca39150e2dfc55e4a3994722a645288173150e231455e4a9994722a9c54c8a87157a2ac4a3d8ad695632ac45438abd15b2053c3e9842d0cd222944a68813180e1faa51ccab1159e294451c8ac703b62b5a563ca39154e2a645438abd10422b64946814f158e2294792894d0f761c9ca044acf950e48f455e4a87a3662b5ca4a94b703ce28e494c8acf09422a6456c88170cd210fca498ab1091e2a1c28488d3115a4c5a543d1b3296e2b5c0f38a39253213941af8a8689b306dc26c5495a3662b5c34b8acea92746cc56b94b708fa524a8d9d1b310225274a4a8a50a367527452886a115b2049c56744d989b246caa50c65903a251d4407549d8356321440e86470c961934a3991cea93305fc8c4549782ea021c8dd45278926149aa4acb1703b228e2a49c1e71471130616084c10585029e09c8331194a170435589310c0e1ffc053527fa4fe2472a43c3350e2a494aa42c59f0aaa14a2a41c2c70ebd51e6326840b285551de379955aa85707f412080630cb519be2bc866ea7d74fac1034a85823a16bc54253bd8a160e327d3d42b157d070e30881c29e9b3e9c9ac93bd07b20efc7a64fa7a8ee3e9c7e383c91f453e9e1e083db1f4d51de78a8f1907863c829ded3591e8a0f1c7b1535987ba0f5c1e290e2a4eb007400b809c9fcf102414984cf08c5357e0ca81be98cb06642c080a48af715ec39e4c618dd60f74019820698bf00c49ac807698b702ac1ca8c4981be213444449c18dc6081a4a3c249040d222e43f888b0d0f088c00382a88cdf1bcc39d4429928e2c2c2148a6903c631546248c6703ae23645c94429928e2c2c2148c5503b22e4c4e092791892319c4a38b0b085231548ec8c5b03b22e4c6398c6118be175c2c8853f23f61ab4632864d0d32473c06794770b6910a66248c6723b2316c4a38c5f0cde2dfc61f84670852392c411867318ca4c34343466f928e2c2c6248c6723b2316c337881115a60f8c6308c650a7e1a642918637030e3f9a624c9471616079453481db1726079c62a93bd185221d461f89c10192341c3078c351abe31249558dd124e547963e38d06928f51e44a38b93138248fa4a3d479263a319c4e081e118aa47945bf8a57103e251c9999571187e133c62486f7186a30a41c987cd0c2e1b4c3d987b5100e46b493a80c90c1d458604b867d22c1520602a8930a8f329a4a3c8c5503d24c746335479a8f6319c0ef92f9172551de47b92b391de4aca076c17501da07328f2d50b273a1bf40b0867728ee319c58b91fb0d06208c8f2547782c2341c5c981df10c629a2a39d475100d50f655c8a4f03c22b42a14d48503c60764520540d8282054a9f0d4b3177e2a440ef8d1ea7832cec51581e91661445600681e303ce29da7d4cc930c193d3e88a8ae928522d7a791d3c11e9e3c8c1e08fa89e9f0f5c1df8f4ea7833f247b283c521c94ebe759855922654e66012801b01994e4e37e92e4a71f165c2e9538586da0dac5405375803e008c085536d9722319c61e8c330906311a9acd40d0409303e3348c0ea68b249c10a86f50b114ce6672814f19a54c0614f829725ff016412152f982e62312974c03d24d14b2e6868cd32587086c61952bb816e0af295bd2b721861e1485d52b78f1a1e1c8b641638cee058ca7f52b38a46168a955c1ab01920af442c86530d11071e0d4816f0962071a315d2990356341c0d9862aa5231b8434e852911b621da93dd4752671435612793e098d331dc63c8c6917293ede7db8fa721c60f2c86a4fb79f6e3f1c1dc90fc9f6f0edc1df8fb68d370e4c34d527589260a8c81d52738546124c1c9903aa47f4c146835209835a15728ebc5cb0b9e151c0834fff80a60c041114f539f1e3ec41298f6e83a306ac0e84f518982134c2324f25903a1fda2d8c4e90b62353278bd1d708c9357e0d584c31abe4abc315c62b21cd31d63ed880e98e703d4a404c7187ae0f641df8f251ffe0fbc7f8423b880a08ea152c0ab054908ee19f8271047531be0888b430bf2362a636cf511ea60f6478b498798e2207498e8c8507c6164c4c3864b0d6231d463788070baa180439385230ec231cc62b853f241131ae3a982c098d331ac6348a5698d707840064c6998d24d046364c6989a22e5463493330f762dfc6358dc18fa619a40a7842d1b8148f62688a56a43f4acc23251db8112476a90dc5db29e93d9e3658f66a3c71a4496151d18cbe4e4a8d2c6692a9d46663309472a32b04a4a5d51658cfa52828aac753271d153e337854ea22f17a498046378bc218da840c6692689321e0628c86a097198c9c246b98cc21ae27f3c5d7247d3d9e36891d09d8720645604e21a2ae45543bd91529bb709ec1c64dbf89b6203a6aec6190c2e0ec2046c08d23fd313e61280db189d342601080250a3a041c2e6490b8cd2242a1efc09b1a11) (q (ReplayFast.packedGroup 6 0x258c0069221124a204440487db12c6003440b84652532482a4b1ca57124b20448c2896301ce117c22c80d323ae142c8908925221544865908813163d442e91e910b2596330a885c8110fee1f24ab886f7247a204c4e48c8f174e325c0eb848314ee033c06d9121190e32ec34893232a81258ea4b881112c6003422e8815001a2c84271910aa95f442c5905497801a20649f1c00d2443205466145dfa7c6177c91053e3995a17646535287903200328c2d185130e31e43508817001a48f46345185a30a4a1c2679351902a0032943ccc3250e003422f84cd19f14b2e0ed8ba8a50f330c272920b83c22ea28f2c81728322c7a8c2c81123ae461400651d787c6034a8c2c4e9295a1384232510b83b22ea244ec30b00a6216c0fbc0dd109a21f2008c1f5055a221444e920b002207da6abd1d7021934ce37992e4989302ac18985af18920ab2606c32b27c52ac632d840d2aad2a5e09c838e952711b41da49e9807204d475a49e592221cba25cc55900621d649484035806a12e24efc057032602724eec575111e027a4b6c139071524260228537230a497a46ac03f26411f163978d5700f10f2630e803502821ec41e487c48c4313a4310489190be2152447d4d30a691906376852b264a0812310c815041d178e01c809e8b7352fc8cc453d83c6148618e8b3a81e703cc94343fb902a049a1fccb510cb50c760b9931d0bce0c744628d1e863b4c742f3831d102a34da18ec5e7263a341c4f49305153625b469785e90bce4c7468381611a660c741fd86991a550c760b9931d0bce178c69191cf253212844b68d0713d205640af80f9260a2a6c669835d063a18fc8e98d0d0b7211f468a86411a5e033c4808909111e229446a83f90a1211cc88543fb82e64c742f385e31a46473c94c84a112da341c0a681611a6627a40ac815f01f24c1433e831d0a7a18e431f91d31a1a16e432086210c4614843dd8891114a0fec965809b11ff18242c2489182e64c742f391cf12da341c4f4815902be03e49828a9b19a60d7469789370ece30322dcc425085e46ec04d8c32863b179c98e8d0713d24c1454d8173239e05640af80f919a60d744b68d2f019e4a64250847d13be16e447f8891063a179c98e89e902e6473c683815902be03e44ee8c830bc6348c9828161018652ba4efd31d0bce05cc8e7896d1a5e27a4683815902be03e43b38cd28bc7179c98e8d0702e6473c4b68d2f13d205640af80f90a7e4c1454d85e319a60d7482387271a6d179e683935125f251542f38d17260a2a4a2f3d45525f2341c0b0931d260a179ca5e8d1c8bcf27942f2865f1a0e053434a94dd0d1624548db86210a42474c98285e7151a4be44ef8a9d0fa610cc6078721152e118ca4b8ab0952f19f454b45e782e6473ca6e89e50bce1a2c0f4865f1a0e053434a8915236e18842909305179a25b4a408173237610948e992f91a0a19f4a6e8d071a42118c3e98c0f0e422a5eab28ab093bf341c4ef9305152127964b68d0713ca4c1454b91e525314d46683896d25324d444f29305152e479626891e4a6a3177c29f8d0702c205cc8e780cf253213445e694dd29be34749a88cc8a9bf5154683930529ba341c5e68161263a05cc8e780cf0bbe14fc0f494bd14f64d46345876726a1537640c929909a2204c69054d18e4e303a8f2c1e91a352a4e0f48a9292db05cc8e780f523ca4c7494c89e912da13440f489dea3cb05cc8f291cea99f06ac41454cd8f8e52e28f2d2e101f64792a65c0c9252553160418854a2431fe43af9121259d52fe48088f518ad52866e984dd294152ee0db8692a96706c492587f8a5eb0e1c064838c956305cc97a91ce8e9f1d3c2ce44c38356130c55854af82b2057c33e87c71e6a4b840438609298552b64088b16a95719542c25495836e137424446878e1a1d141868686a92708e4916885b0d762472678c5ed0bb633c2a2fd053202e0c2c77f5025a0d20c2c8124f079e0e3dd412c865c9e0f07e4132865c9c833c2472085591e0d39f682f85591cf9510e2ac8fcea813453c82d830d203d4f7e272880ea74b026c8dd52e182ea4b8299cc7c1088a3ba298bc7ff06a148260ce828d033d15260b98549051a0672903c617076547764d28127140146360b981cca08f03648ee4e1995820d846774da9a9e200341b2836914c12f362729298975f292c0938ab8975b10fc2138aaa817302e4085490d921a2ebc5e684a517592ebe25184a9175d2e560578b950d2533f60d589a52379335e6cf85231b1925564aa84290e5636a2486c4a7121905960b28ac098b3316434940b5816a06ac0844c778dd63862608cce1176212c466c43f388ea0c241f98cd68abb05c42ae4b95a38216f42ce4b0d839255aa4c3cc77263a2c3463c898714d6078c0eb800d11b22e52388c7110aee1cf256ccad9180f463489a877b226d2b6689c91410f22451a563c12b03991fb63f693a7274a40a23f6cf911f860b347bf43919a02142c1c88b2b09a2131467284cb19be2b645448385184e1f4c5db816b0ce2301c90387bb0a1e1284ab882ab2a7a1ca487b87ed1822411a1c8c39109a22eda1c8d2070a160e4439087290e4e309c679809b03361e5ca2f43918996337c3e9816f180e481c3dd850f0a1612844ec8f4319fa198c3f6894d114a0fe41c89339158e1fe27a1c67702c24e74414819b033e) (ReplayFast.packedGroup 6 0x77c98e8a08838f071c2af8a09103a26e4505851b00361b443658021162e164c1f1898513fe1cec051943f0e5a01c475d455fa8aa282c3508f670cd9071e0e389710abe261498e8a0b1ece5154336455f838e25c4505898f0daa1b5c36886cb28aa269410788112882519c4ff86af07c6192c503880714021d842af466d841e26920e3c1c7263a261428f86150d26006c0109038838f28244c7851b0cda1d9c4e890d314163d9c50485e90d16244c0878fef1ce22f344f689a501ae071a336ca0b1ece28244c785e90222146c28e8ba3140e1a2c4898917123223d4474893d0cda27fc8258985013619f447f504b83ca28225d1ca090a36412a336c5e90cda1c9c29f8ba2a1a7281c825d39d1fdd40e60eb8cfca00f05fc0e950038686042a7f7c1e51309327e32f8c9e9f433edc7f78fa11a813fbe7db83cf1a8132f64569346943b07744bb4a05885e0dac28449ab83d228e226fc17f004a008426f810b239d157e29186650b72315c0c3855e931f28744c78cbd140a51540ec89aa943b3fbc98e8a1c9fdf32f4502945503c226aa74fc6770c6138de8c491cf099a04b44984cbda89a48f44d54cb785164ba2659c17f29c1283e2ea9453141d329e1c58229071d3246194925298ef0f4c63b4c8b8dbe156401a4ba3a22e481258dce851633046471e4963915a4c7a49fc1732a4d184672b82511ee1179e10d90071fde11cc80f449f852a4d3c14f41ff8bce2c3a0e1c51f10a901bea4e81ff0d4202340378b991922049c645406f893e24fc0e1806f263a2c82037c9630a961a840c281d9001a208c56983e30d6232f49868cc12ad2175465b853f0e7a47a4a44806e8387258c350808d041e208ca3d8ad307c61ac42ea87d30cda1c9c3088b1b163a070c58c46118e4e05bc34f808d174632c4659853f0c212e8e0468126927f2ea43e98963011a4c7456f881d07c624fc5d2449fa63a07fc3509429001a127c6538a40893f208c24f83e312c6075c5d48ba517321f4c5d4808d127f24fc5d041ff903a485c5bf800d1c6e1a84a758987011a3a7c569896303f62e840ff8ba29d3f4c7440e921716fe469a71bd1d316fe4c74a57800c8e130924846449f893e2b7a308c6110e1120de3e087d3085a412a0ffc53f0bae0d7c3b381ff106e256a657c3310715329e0468a75024e29e24b1d2ed12c6329a597c4e5165d258e9768caf0d420234093949d173d127e350808d1632049c590413b8e9238dc605408d8276023400688110d5e4ccc32587f91d3e201a046c13b093e20442748b1712c61abc8ec86470c964c6496c8807293a400ca75832f0ee60d042d8808d0fea190c60590390df60a5a046c49f234640e414e808d052d40e624f91e90a0e4232801c4e70d5e192c3268ad30c8e0f8c05f874f0d26400c3bc86c70da61d249ad50038d9e1c648f8841e92c704eca4e813b1022258a4e5c323257523e62bf860c898f131c072431b8636422c80582471f5d0c6e18d8f97049e3dd218dc24904b63fe20add437286a2b7a09dc13b02b60c6c006881311f2186c40893330ff2077c37b87cd299629e247cc813247a2ea218dc8190275056e09d831b02b6204c660415b8f96525c09d8813247a2ea44e588110ff2184c24f8c0b259e201c0d781df0cb2076c53c815b16410c6e09d9333250d04ee408813b242e323c91e800d27c6325c24f8c83091e109c1c990cd055712143fb413b85560c6c3da93330276505c5d3431b855604ec58f93e3075e2dfc96542ab99064f8c64b831b001a2dfc647839305550c6e09d91e519850aae1558c83198604ec58f8445174e4f8c64b849f1022323c24181d903ae003453b950518d20c6c80142ab9906330c09d8b1f088a2e9c9f18c97093e2044403886110161f5464783af09060e4c0ec81d7001a29dca828c6920061fe415585168277330c6418ba727c6325c24f88112832323c2418393085a40e43b088070caa1f5447c83af0276261ca82935082771d8406780db01aa0c1c65d8a7720f604ec2e850399986320c9f19419191e10b464b8393174e120c24f8811102a0034a828c6901aa29dc869831b20060ebc8fe8dd10f6a23aa801d50520720bec185907b20060e1411e50d3900e434ca35c7d5075d50666618b7f26a14f8e9a093e2a5975064006522183ae2e9a806d00d04be3fca905cc6d1cd9469ea14800c9fe33fd4775830b205132666418c99161d3fa67f48ff508e63fc28c2c6190c261a3c87351218dae5102885c34127e93ff620293f49933076c5cb4c798076059a492c0490a69219e0ca87970b11127e492860f093e219c63c8729198531e68908c79247a51aa63cc813221632448908867124a183c40891e90f3a1e0ca828a57247a4d0411e8c790a162ea464c821b1ffa3fd418d81df03b63fa453c8b2108e64ccca8a92391fe14486885892508c5219e885892510ce118a45fc1970322196a433d10b093e219ca8289250c1e204452b923d0a1631a4a9e823d04360d6c7fd48679922204c647423d847a4fd43ec8806893f20448858925162e119a0f7c041037d01be30785232256127c45f8867224201bc03881eea243148c75d81370149442e5bf935110222dfc006910b16422c5c66192172415442e4928b7f030a11aa4b1cb17285124964928963234e442ca56896290f3128c43c510b92c620441f1921e92c7))) (q (ReplayFast.packedGroup 6 0x275449f80a30a36006c0108c85103a4c744ed948f0ce612dc358897f13a6275c30087270a4625ac04f899d80da3aea49fc9d9152631944e880a303ce07844bf893f133931ae2ac8ec498cb3194a26899c98cb2a4c05180f509a20742549c9d912d62a4c0f281df12fe4be44ce4a9393b225ac0f489d08a571564295445188a212641f38a9298b702b409685c100be400a608c65928f1303e1898c5a981b24346084a85860e2a124fdc031252110d64098434937b20544fd46378a7e18da374c03713790f2637483c88c8300dc3204bdf8dca52123e1c3c70f852e8e34b8c9e973b098463b4b758a1a475a5a2c3411ff929ce0948b44943f0a4c63240358dd200d2509c27f282927be28f89ee898f06042634a118d1a478a2abc2eb0aad08461788210817b02f48da4a0f817a31aa506c751235927ee224930a9323198c4c8407b8bb601ea31bc6610c6d108e409842293f3036470f49f38d324d2a4f8c81516e924ae331892a93df342405149e7a62229ca263c08925d5108638a8281098e4fea11bc237084127160c58078937b1bb478d82049377016460649b9808a50bc798932093470d0c9e549a19f6209647b74995932a26847cb82531fa926861268247216926568118ff904be3dd23cac7950efe4472384c9950e123d4c12782571f3126564ca900d04b6098c7fd49959ede3db41348f768e13091c1268708931f1a4c32981ce9307060c51d85f516e125d637393c292e7194c349496f8cfa02440ce4965848e04641b88897242649648bb86b51ffd24d619e92368313062422748e98d92499245dc77727bd149627285248fd3049c50c47aba88e2822051d4590145071e325880681471fa4a2687ab10221fa40e3820f014627e43f481dd12dd1eae05188e911761fa44fd89f9162e1eaa474c0a3117627e40f087e8917751343f4d4550fd11fd63fa88ba91434b543fac6591ba51dae3b589a48fdf117c98147e9814651644d147ab83b2260a31dc5d90d2e18ec31f86a925ee256a3b5c1e712f519fe13482631ca1199e0f08a0a838f028ca2c89fc8147028c0e38667247a26d2333d44d038d028e0e3944d014513c636b86cb0f9a4cca253c1e513651136828902f05aa3e120fdc2892231028e0e3802103f6028c4118e4b0d62193471b40a3838e07ec86c898f00360094010947b104625ec94689a7298e1c9c05191d72ad2551c4b38109013e0de40368e4301b22672051c823251a269c393947b12f6006c0108999014611340388ea116fe119a0fdc1c7131e51544d98669102607ec4cc84a7102619a400d8027004a008448b891f12be2dfc4d041fba8aa13c40fd897a89e3263ca2a89b30bca204c334851b004a00849ce89ad13ce1a2c4b38109122e247c47484f1134e531c3058727240a044c78444f18a364e744d6801b004e00940109355134224ac33f44a7aa9226a20fdc1c716fe263ca2a89b31026071c236801b0daa1b5c01380250da200841da89a1087207ec0738393103e54143bc899d0ece43ba0fdc46d0daa009440f950521fe435c1628ca2838f071c0fd84f1094e1eac333811103c61fa44d9876b13291fa697681fa8ccf071c0fd84f1094e1eac333946728aa259a3d5c1dd07f62864a338974894f071c25384df0ed619b226fc1e70f55129e26f84f1038e205c0fd820f0fd2079c25347e98cd2205c28d939d012e283ca3087210cfe10fc3fa8917123e1fa43f787c10fa627ca3fad3470d16285a33fc31d133d137e0e381fb03ce078426f867f094d137e26f866c8f5707a44b2476b804a00840b99299239e1394085467f8cfa52a4a36455f8cfa513a278c1c70abe13c498e899689e3071c0fd946712e507ee0fd851b273a13c233dc94f114224d2278c1c70fea13c44ca81d90ccf51544d944f183ce0784253d45512f507ee3fa81c70abe20543fa93650c0a071c2af91a5298e263c25387610ece13c450981fb28aa269a278c51b0e4e457433d8667263e148c48b89d7123e248427889f28ccf006c013802500424ee44ea868b1242245c4f8891f09e31f4c2198666894f26e49b28605234a531c4c7851b0036009c012802109e21c9c8ae916b1006491c3ff9153094e128c33d876b13524ee44f8868b1966246433f893d1ce21eac4de476ba63e4bdc62b467b8cf6287a278c9b926ca1814a63898f14262844506868b0d2a1644489891911ea24f45ce87ab261218fc4dd89c50ed60dcc4f790b522d6303c40184f122a51dae4c78bdf08da1b5401286d100420b144e98779094a1dac8129157134e138c12149ef942628443458919127a4c244e287ab13762454477869506e6169c3c990b910061ffc85284a70946269c4f78cb31ce219fa4dcd3650c0a531c4c7916d26e21c9c3948a11141a26ec34586950b22245448c88ef127a26e49849173138a491c1b990bb0f26169a4dcd16d0daa1b2c3b3877b256e274c8b883730ebd157e51094550abd262e0f189968feb071c98e87f5131651540ec89a68feb071c4dc86cb103a1abc1f1864b100e1fd44f6c0c918151fd64ac87f49373515498e8021131e0094084801b0042027ca63881d137225944cb897b01ae20547398f0e937307644da896700da20543938ece92e7078c4bc48ff932e07644da41fb83be07ec4b9466d83c207a44b3455f83c226d20e3d455038e25c44d281d7130a) (q (ReplayFast.packedGroup 6 0x13b630c84eb832a31e224fc24b27d5126e2ac89fa88df10743dd8399031237f428887f6883b383420e86f708af185c30987cc883b3b1420e44218c2e184c4ea441d9c1a0e640c48dfd011a383c2888e090dce185c30987cd0de21bf40378e07083a380c01b8e07073206246fe808d1c1e1444006864f0c8e183c8bb828d04ee21c46e485891bea21042ac8051195a079c03c441d831237f4347824504ca11ac6af8dc8873337e41cc8e0704be37fc16a8613031237f430780d309fa00321cccdff05aa023470781891bfa185c30983991bea091c307829301a63724006802f09da38044018e0b06064c4c43b886b22ee172436d87cd1c190e666ff82d5031237f4347827f0c1e09746e493fb080a0ffc70084891bf60efc2378c7c831307e40c48df51ce637fc1cc8df909ee0b5412d84570e2a1074437886b11662254275837105ea126c6eb8307060a382c70086c305e6003430784211b92063424f46c38c2e1854377932c89371c546ff8df909ee126c92983e70502113c0c68dc889d737e42758dd7023e390c6e444eb8222045408e8dc91c0a00e402c8281280910761cc8df904b637fc16a8e730402080c20e86e71c11115e1cc8df91c0e115c24cc7931c11115e1cc8df904b639cc6ff82d51c0e1b8c101886b112a13dc22b8dc91c86375c08c83710f0e1e741828e0b1c1e200c700441d8c2600dc20e44579c0e0e646fc8dff05aa10940fc861300d20a7c79884518ab21076a178e02873339cc0c48df50c2e18541cc8e0b0e3225fc6e4802f04c2107427484510e921b6436d86ef0dee081c7038e0d10de1f8c459818d08ad114620e84e9031237d41cc8e0b12fe3724130802f1a7237fc7398e1f040221bc459845104f61b0ca094451831237d41cc8e0b12fe37240178261083a37fc70f8e73040221bc92a88bd116613a430b86191c0e126470184eb1c1a1f8c3e184511bf513ae309955c893306246fa83991c1625fc6e4802f1ce609846ff8e1f040221c44708e090ab22f7c7028c5b1bae013c0898c5e883b37fc27c81891bea0e64705897f1b921c6430b86150c9e191c20e87490db21bbc37b86f91c0e383470185890fc615646c6441d89d606246fa83991c1625fc6e48261005e34e46ff8e730d1a193c70f8e09040221bc43888b3117a21049bc87f91bb6381c3c88e0518b6375c027841d0e4e044c03b441d893211b430b861908a2200c20e44eb831237d41cc8e0b0e3234e427587f90ec71d243bc44eb831237d41cc8e0b12fe3724130802f0e3234e46ff8e730d1e185c30c877910061d2470084891c3e13ac100886f1166207c20e83b50d870f9c7b343999a7206246fa86c30ec60e6427d8e070eca1e14702476582660e321ccc7630d860e643b08d391bfe06246fa868d0c9e375c2e989cf1c0e1c540728dc904c21d924e7c64f0d1a1d842e98dd70ec61b0c1cc8d391bfe098c3b2c4f9189d1d8e3618d391ce606246fa824504f209ec6e48e07005e270443887850ef621047028e090ec6375c027818d1e351d8e09987628d87273c3b086510d850e663b081891bea1a3432783990ba613ec7038765031237d4327868d0ec20e642e984fb1c0e172c0998d390ca21dec704880f0a1e1d8e177838a8733280c6e482610ec6273c3b08d39031237d4328880f0a1e0e64703941325b62e043b38b8c8733280c6e48261005e34e46ff8e7303e21b8c4e0886909f20e62501c763139e1d8469c8dff031237d432880e527de1c547038263101e4b6c28784f9170d273e3b090ce8ec706246fa827b1c0e1d8c3b2c7831c1d1d8e0c48df504f6381c1228e7304f2372401789c110d21b8c3b08d391bfe07c432884f907321b0e287880e87331c1c3b086170c321944407876519d2273c5d887630d86138ca4a8cd9076a0e6467047658ec2194440786170c321d943b38a0317d61b0c27194951a8e0ed46b38399873237ea7b7c55b1c093d9e0c6844e9a7306246fa865129a9107670084eb084a19443298dfb083a11bc1f48d38893f37240178df904b639cc21281f9053e3d9c704882f05ae21c424f8841009a01ca7b3c1891bea1c540178e730c2650bc3778e030dda081c4388841272a000224fc25b084a07e4100886f10d622cc44a844f06e20f9c17a849e9ea7152c2ac930d1c053cc60178e7304b608044388841031237d43c38f211c16268c6eb4f21809e045403b4f1b822601ca0ffc1e703c207fc5cb4189831239ce1e58dfe92cb0c044b2418983120fac6fd861707ce39ca0c4c1891bfd251e7218dd68313251c43788b30492184c30c84f90312113c6ef818526ad062627c81889e1f063403c4f09a85e1e4470449478492184c4a38ecf8c261bb43738e03285e38224a3c947040600dc701942f1d8b387c6ff4ebb80a60c5410f4e738c320ec2721c0390c2a186405691089c6f387c6f982d31bcd387e16d82cf1c11350632386929a1307640394cb3856a01ca651c5af193f4f6c43e884d01bd31de2238c3498cb184c3494a938042009408349db8cc2460a4ecc9d90bea17c456449d9958617ec6d345c58c9e171434949d390c2139a475cf4d07aa0ff423143d591d6274c1ea8f1907a63d8a4ebc9d71a823eda4ebd1b31f41275637887cc93a723ac1ea83cb079e3c824e8c7db09cd26ee03c85f900e525fe13c89ba92d70dbc1af8a88927f) (ReplayFast.packedGroup 6 0x6249178e068313377c0048de702aa37f414192151c06187406086530c8e0674327864701821c842c48dc91c061564309818716cd05560608dc91bbe00b40048de70c26194c3238425031606840aa824504de0a1c6fa8e0700a21c2c36f87e30fe2380c4a2854b0f8905560608dc9031600246f386130ca24854701861d160e09541368df51c0e535410940c18012379c478800905d6379a004c6130c3206246fe81cf001213ac6ef40098482381c0e78399031237f434786150c32194c01981551bae07340048df904be04644e78869047208246fa827d00b2030451f81c50f0e38045a28e0a8013073c09a80091c1a073c0c48dfd0ca210846fa94d500b20a3430b8613047e1b143e64421831237f40e7828d02aa375c01982411c0e09343858053139e21a411c8421044508263858ffe82ab390c0e74141807e50b2004c00907320b1c01982411c0e1b8c1ee82090282073c1cc86150c3211446fa8059018105060048135039d00261cc82c70066090470386e307ba08244348239039e06246fe80091c0605046fa8451051a0552228c2411c0e1c2c12681cf10d208e46fc8fff128d05561208e070e1609340c48dfd02aa375c0298fff044637e4210c2f5062a4ef47004155839e00fc1208e070c26015405085751e1238120a0c6150c32073c01f80590052030c1cc400987320b1c01982411c0e1b8c1ee820910e22384437885110d208e40e781891bfa185c30c861d006a152c237824504fa37d40aa800902824a749458dfa8483073c1cc82c7031237f430982932766380c01b86ed048211446ef84211c1a18741ee820910e2238441880350a9611be052818502ad11460e78613031213b46fe441d8d1e06fa120c0c90731073e20e8e051b9211446eb8117009e00bc237854b039e503c4e741cf839e10741208df9031237f4147848c88df09046fc81891bfa21b40e74451848237e40958dc9039e09046fc84fb1bea092c228802f139e21a411c88bd031237f4147838c88a309046fc81891bfa1944228441d848237e40c48dfd0ca21074228c50b0a22202220ecdc9039e09046fc81891bfa0a3c228838d083a27ea228c241027237e220ecdc9049637d41208df9031237f40e7828f0ca253541c641cf9c0e09046fc8399083a38140e78e0b0ef6172220ec2411bf22e041cc41cf9c0e10746e481cf0226375a0e7ce07083a04440e78ca4883b37240178265139e21c442082411bf206246fe84511c16107403b804f00a2375c6fa82770e32324220ec41d1b9111460c48dfd1b9200bc1208df904ca273c438884110d208e423784510ef63822237c46f1c0a01dc02780510f06375c6fa8e0f026622f413b8511071911be2ad8077009e01446eb8df504ee268c3c28e0a84830904702846f0f1a382a237c2411c0a11bc3cf8e0688df1c3c3618dc904823814017825d139e21c447086130c9e191c7048bdf1c061bcc02294c30a7109066e4802f04ba273c435889510e2210443482390482152c20e8e0708de375c027811500e612646278df4893306141cc82c7031237f4180821f06e20f9c274846488df0904237854b039e1704096860a88df3724120841d1c0e152c5018e0a8483372412e802f139e21c44208f211bae21a411c81cf031237f409682411c0e329470589530f0237d44158e088483097401789cf10e221047908dd710d208e43c38e0b18b637d4028869d06c201da0e7cdc9005e07e42378df904ba273c43888410d1a073c703841d1e4209046eb829918b61e1c70542419b9211bc6fc868d005e09744e7887110823c846eb8241025a047c531424188de37e46e481cf1c0e184c32786470b1250bc24c41cf9bf21a3463c8c7d1c1633642fe8603005e09744e78869047231f470589531bea06246fe827f0e2a21c44208f211bae017c12084050d1e194c05681cf021133665018df898fb097401789cf10e221047908dd7031237f463e8df500a2047c03b4c7d84fe268a63cc54b1bf2280c705870f0d860e640fc82f2989f06246fe827f0e79280e017825d139e21a411c81891bfa254c6fa827f0e2a226c3c08e0892a70c0c989468d8c2638143cf8e070d1a152c2aa89531c051a360c48dfd024600bc12e89cf10e2210479080771bae01446fa827f0e2a268c2018e0b0efe3822237cdc9073206246fe8a0308de09141478373070209dc7038df500a21a347028b818f221722346cb81005e273c438884107320bbc704841d0d1e1a3403b877b0226382c6eb85c11006263c0864b818732383c3c785c888a3184c2284a038c8e1444357446f9b921944237838d13f6092ca6a8df493f700bc3478653139e21a44388239108222f46eb81cd009e044c51f8d0914c1273e1cc82c71d9e45da45ec2f506620ca470593e51be91f0e38786c28b930bbc704448d9b92193c32382650496381c6fa873d0e2a12342c2446f8c8e04e4356441d8c263d4a1ccc1891bfa0e644e782771bea0a3c70387c31b921074375802f0b9227ec103886904721a7417a88711082014423788bd071527ee1ec8dfe939f1f0c6e4802f0b9211bc20e86eb0f760e643098dff0ff60f64a178207071e380c4388111027204ac4208e051bae15549f648bd822204e47b780768f8711bc1cc81891bfa0a343b2c135071d1726122846f073219441c3838f29aa37d412581351b91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cec2138b4691071ddc051888288ef2a7c2528a7c86d70dbc1b58a6687eb0fd417b847699d74b0c68645b781b216da674c4a91c2533863bb8dbe983f086c60f895e99b308e434e4c798a7e31e2658c2471f7d165e2cb875499530d6c8614c91aa36182263ec691090d31ee3c2909898f30d848234bfd802e0b125b7c5d30145285e177838891b3285c5fe8c791b2223649a08d7691b3285c5fe8c791b2223646dc8b7f1aa64ccc3dd8d291b8236ea528c8132919285e5288b6f247a364446c8db9142e07a491f8a3894a348f446c8db903ce364246cc8d91b2231e4a4e8bfc91b3207435885d5251a369498e8b6f038e1d8498c84a111b254149a08bfd19ea35dc0eb816b035228e45288ad31b6931e66dd81dd0c4228e263bc1e31471313e1268e6a8b8b02f424040b980c2193c34985c5017131261d68d5d297530ce1d88f4c9863010c9344c0d9d663f241329144961741041858ef888771c944f3843d08762c2a596c9e71a991c964f38b3d18ee3482226c44d165a0b3c3924b2d965a3efa04bc0c5012e19f494a88632a052eee167902c97033a141678e7696cf3b5c7c882fb1efd2d2679f82c91e5d2d1682b83071dc52cb622682cb1f2d1c9682882c9212d1a8e7c586a30e4a4282351c6a305963e7a2e5c51d0a3e172c05147ed8fda2cb45a282cb05b23e225a2cf9b05a63dea596c7ed274e0b6c8194b07851248ba581ca630db1130605884c093b71a644ed4aff80561fe257ccaf91f564104164908495f32be481382d51ef92be616782cb1f1d298e3e487f68bbf177c65d8cb10bd632a252fc745189128960938cb4939f0c047f549c581f22f4a2d2c5ed0a4616924cccd411c951aa633486a88e774e5c39d49698b2227ca3b9c2ed0c1d1a7e3b987d91b7d071e0e386ae8a9f17ec3d642a7854e0392275d28d0c0d12160b7885c85db295c262923d14ae143c1c1837f16060bb424283e31472132c51f869f14ba05bc21487c10fa610b498e8c85144a19e40a8854f14c512161bf838305da297c91e8a3f12d2295c28793d116064f345338f431472132c4e7842906eb204c76542ed86fe0e0c52b850f247a0dd49e88b0309d60bb40ef8c2701aa132c1bf936c85db0dfc1c1923d06ea4f4452b850f160613ac9e68999172217ec1768f43171d0bb61bf923d17220e0c52b850f160612141768b8a890b204c21442ed8cbe143c9a38915236e132c99995710f76121417691d1029a3c8a275c9c5162e2b7494684290e7e1cf45c480a5088a13aa4e2c1d7162e2bfc57c80d50852120c26589c49607296c5c181d703be2bec58b8c32951b0f8c58b816694cb03ec47e4a038cd232724fdc5fb0be229924e7ca5d03be30f24e2ca5d15fa075c5c2492f925e09841338f98925f423412e8fb0921b3d3c497890d03ca075c5f7490d9e9e078c49742bfaa0a4d0415f48f1921a303447884af096a2f6a478cceb179d111e47891f5088e10bc5a449c38ca249ea4a3d47503a924be7a7892f03ce0764529492f957e076c5254929816e042a478c8f1160247d458548f191e230dc21c8c5491e310c48fa8c3e917b1704303483180e60ad49f2482b8dc609948bb47f18d8a502a361c12b12611a36361868c8aef1bcc2bb47ef927a1e9a2bbc5770e69101e203865a8f8b075c59141cb80ba072a361c813103233ba346cced102a34022e4c0a30fbe1de2288d33d0d5913de7528e7908ea3a52228d1d508a22eea276c3d5241a275a228c4b109663312215c4511cd903b60b980ed24dd107e215841e89d701b475044bf803e00640cf8b030335126600c80a088a3114480b448d86160c4c80d446f9d0a096484c445184ca3dc2212c619240d025604a837b053d10863009004883f0e4c86641cf8606073a1f5c57513850e661cc825f04ba37521cccdc704d637c2104c25304110bfe459887a84830bfc86a4221881e084e38c83410485082e30b8615265d073e386822082ab0bf49ee40c192a60c0c128925a801337fc34786170c320554244848b07620ff425f80c11bf200246f385a91c12082c0048de7008603046fc8dfd09ee184c30c8dc9039e059c6ef818b079a2cc20e7c6530c8e068a0aac6170c320ecc0aa80091bce19443298043039e107c120827524d1073e0048de70b52382402180c1039e37e20aac6170c320ecc6fd8dff0012379c309815507864da470641558c2e18641d98dfb0012379c2d48e09008603046fc81551bfa073e0e78189851249a20aac2131b9200246f38043018237e4133815524d206220aacdff018237e41098dc90012379c2d48e0905b2090413a8df507d6047c0aa4241818237e40048de70b52073c7044213818237e40048de70b523824105ccb7039f1e4c70341899c0e01a40048de70c9e191c4938e030b1215646184155818237e40048de70c261864329864709ee0edc63d8a8d1a0a082c3f78167165a062c6ef40c18012379c17580091bce055410680c11b9200246f38155249a377c016824504de0a0c1438df51bfa381c028870b0312380c2ac89c5107608e411283e707d648d46fd41898012470c6f34155818200246f38e0d02aa0624122826f05060a1c6fa8dfd1c0e1b7c3f1917d1c0e1c2c6e480510c9e191c7018589006215643978929125e08e4420822500f210ac69241898012011c6f341558012379c0aa8dfd0506) (ReplayFast.packedGroup 6 0x29f4218843c888f05b422380c903d9111e0b681ed1dce111a1b5c36b06de0db4629436b86d62afa223d341088e42844b58abf06c233b2223d341071a24342239355137a3c149a0838d0f9e2bdc8c347cf921a06c44148bff14a62f5c5f78c050bea44f43068ca50136201c98793e10f9e461c0a6842726fd26f69a0838d121a26f45bd8a52937b046c089913d1d66026c30644478c1a33bc89e41ed9c624b620e1c0392ac1063e163838e82db05b471881ab031e1abc358864d0cf246240e6812d161a38620c7c16d247a070c0f689bd165e44f40d5919b088e15240c7812b21420d7c70085db19f5063e0e092fb031d15269db8dab0bda36da223d1f71b2507b60e189bd02da028c93c418f8a960444223824501323acc0c7818d086d063e0c781ec838705b42a4885f2a4e03d432b8179038617340b685490356549c32c8e31257933be6d385ed13b1335e2f68ad09433364c45bc5f5157d15262a4923d143244f44c19217116e364c0f18ad0916f44f44c185f5157e22dc56d4a19943207448c48ca51aa528667188b0d035638c40e686592579152691e81ab0a4a4b840b981b50a924a642718cd719de44f22a4cd93143238046d387c7214219f42a4838c99df17d42f68977299a276266bc1ab25f638c4ab54b6382f222424dec609227a01f4739488196c62daa06dc88127e2035406d8aba9103292c5f580d91761111e223846921fd1f7644087dc83970f8c9869133162e26f40e581e31c9516862d0842896f72b6c54cc12715a126f60ec8b7a910334040eb88811c262b02440c127041e2ae20e5ce1f1472148c526416d839605b444089bd153207640e5816d1102335c4de4ce799ce049c6774cd799ae383c1078d949533220454c89bc9a032d640938b6095332a645bdc1dd1a02083c5bd4d01947a049c51a4a9999ae2d624dec9bd0ff23c9437b81c707c64a346059553096e44cc8a287dd03c60324506ca4d0e4e29524dec3e3251a554c7354881921a2204107868091031fe43fb86f70f7624345f78c09141a1f6c43088091816128427089bd176e22045c84a0d97de2bcc60488b7889610de23290fe82db10dc0b648878e9a455422ec3f1058910de79295710dee2dfca828a57251a436425b81c7228a302ca7c8da512aa1cfc093842904a6095caa590a082db072c21b93330f7655c452b84a116fe541422e8b711b7a33dc6aa816d20b600ac3a680c3058911760938a211b86340221bd3332ae21bdc3dd8b7f2a0a295c7188af313662f5c5db8ecb1a52283482d8c0902db05b42508439231e1f4c87f894d0a16229454c90a08293052434941cba63a072c71887f90fee1bdc22e92930ebe302c9258861035a0ed4872843715ee22da22ec45d110e2bde093820f1d9d221e064918688bb1fe43ad87f70dee1eec5f789b317fe30246948ec7101212844de8b9108ba2f8c3fc87f70dee2f5c27388830f6a221c5e4445d88ba2bdc9aa8c0502d22fe2680caff1a02416a21bcbc917c62f5c1d78886839710dca82947b0ff2072c015905b1a02049c6ff8cb49a03360c6868d0083971fe4a2693330dee295c2508b7f2a0a51ec061875b1b863b1c0648cf71c622b446d38e7301aa19f492181cb1e09370e3fc86f7024e360c6b08d01035234a40b7885d1b864c8c3da88b721c910dea82947b17fe1fe4765843718113b2e5db8be3174e00aca9844378ff21d5ca3d8b7f17ae54145db8a57094210dc0648a52886f3b2c1b0893712764284452891f086e0bb2765c5f51d96428428a8361099e2eda765c3531d953b3e56881dd1b253b2e3d6872905d93b16306913c9ce72b443048db70bd244f26d3cad10c1a369c2fc913c9cd744cc725caed15e2148c5754e1f949e078c5764e0f921a0f8c70f928d261a383a70fce1f19af0f8c946930d2266049c66b4e1f96b2075c55c4e19a3da181c89e4b7b8b260f8c986913316d62dcc2918b7a9c27164c1f1930d226636346ca85231b3d383e3ee91329c1b45543494e0b9e0a32948a74e09841e2ba23eed3ff17d108de3ee82369c0f3f0c1dc90de983f0c248144437886e307a702c17b2a7d380e1af8a429c030d7c67b422f845e0a6253fc7f321c21e0486f447794fe11da6ffccf7054635e26fec7e3213122061c0888087eb0fd44a64dfb8ad61cd2502c7bb2a71257e40a895f23be2812219c433244a1a1263cc5e90e4e31e215bc2b7091137e6022888e9aef35dc70c4ad784962b5a6fac5cb1e9110ee274843a888f13a4223452b8dc214aa608c6531821071e40e81c6905700bc4154bdf80622f7a11dc05f0475240e022919282670cc409989029bcf1a649594ddf814646f2433c19710cd1c8e0c28722913b02ac44e4ddb80d23c1a6ebc1512671375621f844b15c52b96219844b15c9372679a858a94ff128c2548a7e9b8f08a41bd82988fbf13943ef4dc1836e52823dcc7b91b7716446dd4b6f8a3a147c5b74d0d8546330a21ec43d1a1936ee2eb91b89b7317946934db58b9a028a45acbcb087a2bd2074c0a301d11ede3db865a87eb229445a83f49b4b08f480f4d918a7e175c9194d7786be0dbc5454d678df2161a6a9c659101d34e627289c5917606cc05189c49177139445d81050cb2074a694c8070eb63b1a461ceeb118640a2684c4dd1015304e96a84dd0cb2304a682cc3105e533d627f82f294fb)) (q (ReplayFast.packedGroup 6 0x339e82882f72029322e86e8fbf078a3d6a609cb51239d30461729388981b2d440ea4b7b98a6077c5c34b45819248ba46ec8dd0069273e4e78ee305ee3b724e7c2fb139d048e71e82fb1cf104760918ea9023a38f258cc2970e324c02581c5591e412bde01e9420901b13844064ac393be145a558c6490ba52a9e58b928d0149114e064845294fb09ac128901694eb38bc712861d1bc9284e916868693d3047c58c42fd968a0bf417d8f02937b0b5c89f456d80b200e409b856c9307260c72b826b1f81260e12f825d1d5523161998a128c23184412e82471cd91f3e2a586068ee7049489b474784fa145a374c30327ad1a96383870d202d1906403871b048517262a585368b4f152c2aa8d332259048e09181151df9165609f81528317062ca06457d840a44b20bec039026a277a099c12b06621704099838b126205f44624497805e4f0c4388841092d15ee14787730719125e028844782424f620f6c3250ea207b2187c13507120e3c4f4850b06a107b6170830e82ab0a04a4340db80b20a0450c40a98682172203ac573126500ae06d87f91c6201d4177802b007204d496440758b5200ac05480c900ea44f485081ed113e05520f6d13d0afa4282054c02b00ea44f4850803901524bc406686a3015a3c1408e85f114e902a60158075227a3f2485080a902ab1e7c8a240a9858e1e348a780a9048a51fa054c43d0a964ea42ca913280eb3f2485080390eae1a842ea813711f2451412f81ed25e2033482d86a3015202b403a8f05229e0bec605860d2722152c0aa41ed8d4204dc47c914504be17543ab82c705d2416c03a914f194a1834782854b0aea0bec0558155a2661a9432086e910d21a54345922d122a0aa447787470b4d01d647c8787228900ae2d4815505de3acc7e4802f005644f403a9145181a156c37181ed022204ac782804f00ee20f446d919122661be46058785229d07b603a802b227a05541778e31087a48ec2c34075805644f47598fc9005e05541778e310dde302c1ce8497015e453c2e5874b2496416c0d681bd1eca04840c381ed0256215478285cf009a16bc18980ab276a037c2a58849107e01d20f6c6a1087a03344c180450cfa4ec42c2402b9f92055417786a1027215ec30686090056041e24e8c0a80573acc017854b0a8238c401581ed093a041a15acc61264a322a083c54105de38c4057875f019a492c9c78015008201140d581070c4a25bc9e68379121907b61778e310dde302c1ce914f24964e3c0de84fb1eca407ca04818700a24f9415a807882ab16a4223914502aa03240f6913d0f3e4282223c155019207b485086ef227a302c2be41ed82223acc850812d1e0a07b48a284470df2302c3e744479f923acc02790a104ba00bc89993af1e42317c41d86a3047208243c3901f0742453a0f6cfc921421bbc481875f181644cc3a6914f0dda416c35193fd270105567598e3102aa07b44de85870a360114a1786f91372150c2a291bd24962c0a0f6d0a11f921bbc4de81ed0a961bbc89e825d13f61cc42238c0b01961654899851b2b32497a2cac5f10dd115f63c6914e82ab3acc8508fc904ba1a840aa91450c1a152c2be882b058e1a8c978874d00823d946308e9722a115f612e802f10e2210479087871c1505567e490a10dde05540f6c2c703d9055648191330dda1a84306854b0baa0974017875727861904374886910e21a543458239245a210448a8f2111de3c142d38ca50b2a453c0aa895320b6407c19a9426881b103432d456d93be02842b6857d1561286601c8137280926f689e843d8bf610f2473c2c724f915ee7e48eb31c620914606824b04c2407c87f86090c1a1c542bd8c110a82196c206945d116b0cac193880a91031dec8a74875858e470a3eec24d05c7524c434820480570b8c96c91c70056529442947cf8f0e453a39cc2c7245110f62f885f71585087637c92e483db1d7c3a686a282db0fb475d40db82da38c406d80c925b1036e0f6816d01b638c496c821d087a4a343fc90a1162e029475987cf04ba09441358fc9203e451437d87388f9f38643fc90a1055e416c16381b108da1fdc10887dd0f9e21a221ec21d055e0bd423682ef20b60b1c58b914b07462214909928d058e029475982eb1f9225d439e8c0c843b38c496c8b17036211b4163821d214210f482d87f9251a029470c8eb30fee1f3c43482111f9209743eecfc9040a4e4c89947cf9c621a4c91693611e0a51d42df8447a29e1e3489e443d85d21fe210ecb17071a4a3417680a50e7a0bac60641cb816246aa06dc1ed02da036c0e583791e79072e0e5821d251a111a21bcdd51169036e0f680db086e475c28b443781b642840b681ed043a2c5c21e843714960d845d844379aee3404673872306c22ae206dc16d03da087421b843d01b610f40b681ed086e0874223cb1707c64c343ee9132887b05b40e581ec886f38c41bf92d881b7492408680db1e09072e10e81ca8863220457541cb89d24a340e5421d9c6237020f6c44702da13540b681ed088e03240f684d9043a07b4163843d0f9e25ac8508431030a0c7421b90ff084e10fc6b04437848a0a34141828f04ee3acc7e49145203e0144017882b10e2210403c89bb0a963b12218c431086d1f3e10e8a19227a34246528c12887b0e341b590a0843b07b443a8aa7043a0dfc47384668863) (q (ReplayFast.packedGroup 6 0x8541768383070a1d2452b82bf0a1604ac09a8c6d28fe1334585945f0fca10a210ac2150ff204c43d0947f0a391e8610a851d02620854a8287a1247a27bc3fc87490e1e190c28b80d314c64cda3d0c1310b971fe43fb86f713d90c3e3fc81310a3a0b9e064889e842b172c10a87f9026254143d08ca505ce0c3c2e5c2150ff204c4a8287a10c1218342de851701a619d42d482990aea4b9c6324215aa0a1fe40988215019204ea10ac7f9026254143d085c10faa0854173c6110b96133210ac7f9026254143d087d50b821bec17389cf042a13323eac5c10ee22ff437d82e71816273c49f919d14c653e23d0c7490e1e100c32187790afe17042ff93410b520a544f480d31516184c44389ce8c6b1bdc9994147828e0eb22e5d427139d152689a8ea90ab244a228ec51d0f421e6c84c451da12e1e7489a4309a76a152210ac611061200f410a448d8a3a147c6da41318ff204c43a6880b091a02dc19c882d100e1f543ec853b8eba5102246c7f902622dbc694853a88df00749a64391816245ea1c7c38f07210c2623783091fe90e4684e878321310e3e3c5879d22810c262378308861f08443fc430994fa39b2176c385042104c63fc85a9061e04c4176812d0b961fe41c78d2901190bb61768309061e04c428b80d3219e1fe45b788070c96196432a91e71a521d7c9258c87176a019a184c131061e0bb43fc8ecf025a04a4867880705320a546c088610c96196432a8f690b0a1fdc2328797297104c6187813118521fe491e8a93100e1f643ea830f026230a417687f9139e2dbc54589e906120a5c06994d9233a1232184c245052618d2098c8070caa2184405830f1d9e02b41768309052e0a6474b882702120e443488cfb02610e4614c8391052d209e0e48391837e06542324309900e1f6440582ed0ff2190c1848293013633bc1c8868c86131fe4403880b061e3b3c86783090c1216fc5868693037a4c3c4864309900e1f6432187d50caa192c2e58585233a0c22389c1251aed18d69d488f90e26209a246c0cd28624e643f894ef008a00e4200829887230c3c68682ed052a0a5c47c8eb30a0e18d2187c2ed061e0e141bd8ac30d190c3e18787f905de378c18787f905de0e2c176824506f2202c184850b104e12341c84827891a473480a8fbf20a244e477e912921ea1c343a293db00a602ac28c80370dda21dc9f58dcf121e209c1dc82ad0f5e04fc86e846d07650c3e187832d10151e263cd878922810de624e8378861f0d4417684e5061d0de63af874b19210c3e40386590c96433c1b9837925920104904890c861350bc02294d901990bb618782ed061232c426689cf1a1a04b43d08eb2871f1c4c226430985da0c3c1c787f9196213344e7830909a22a4e54995751a5250c2658c38f05da30a6267834885db0c3c1c782ed06fa1334561c12b09191336613881318510bb618782ed071d0c3e1878389099a04dc65887138f121e8484e44cd861e0e2401c8611071e1fe456184cd0c220e2420195791e361c4c6588e431bb2384471685d115091336a008a1909993c6e201873d0b024e5a1c8c3910a250c3e3fc82ef1abe0c441878dc29abf0bbca6b44cd80720d2c1a484cd280202b48ca9561021215bc9c586911abe145a1c7cc67071e54f43084ecf939e0d2c3464e9780aa5004700c9cf0d1934367fa9029061a4272658d09719624052308cd0d1fea4dcc84c4389871218447fa4d298eba34a21c7c38f18cf3b3c40a881918cd0e3e1c781351c021e2474b438f8ff20bbc1c74e97827204d474b4d538dea498a461c71525a10bf617e88c29307260c7c88e8504ca4262091c1231d09047608e8d531d093c2613a857f007a548258dc7db0479228e32c88a293d327a458d4d539aa6425a4f4c9e902263baa783c54b0c19016e090913680af015c02d4f05943e277c9cb49cf939e3fc2237c46f04a6094475546358d4e049455f43898c2218d47c842ed85da295c26783889d9f314c4098c549d971bd492e4ec58f1e44fc3be91408f1f1e0c3c791469d77410487c82d11f553a5e74b8ea895172a2c4098a889d674054828830d227127662fc89d898db31b4905900898db3acc1258c6d1f553ace72b82491d35380680d8fc504963aba494c05f12511f863f08d4c9b87370c70090f704923f0274bcfbf04964052739cfc505a2415a361c05f0d8539ae735912b0ab63a9a735c5530aaa3aaa585cb0b201137fe6ff913e9c9744d47df82651d5138be72b8ead05a239e270fce191f460eec78c4e1987720f447a24e019c02370a6f1d431015a55d46f180cc9b4f369c89b444193ce10ec2208b609c27450482983131dfd383e089811b0009382e8268fbb05a2448a700c257049a3eaa215c64b29550c46188842a9b4b369480c4dff9f820b4482943118622093412c8e569bab3b5c1688ee286233f04755824b202d0c266ea831120360c2482b4dd5a09a449418690109b87405c7b8826320110c4618b83111fd50e463538390891b123480d8feb06263b72246cdc3091a0c347814dc3a0ae0c647714dc19f7a0b448274da7a0a20b447df4da59ee20b447f5463584963a12200c401234618d26bbc1211d09354e08b8eea97fb04dc14c46ffaa8a2ff467a445d817a171422e44538dfe114a686cd0d048e094c7e04d0d9ee2097c80b4cfb81362432677c4e51219) (ReplayFast.packedGroup 6 0x30d43958d24936f204c57a4499803e12624c7c81317c9252e4098a54925319f439e48f78e5232a2464c36d06c23092461c0d91ded20162a3865b100a174a04ac5fb012922d637892ee8feb1dec85c46b98be217945b646b78bee5342206c4dd0fea1034a4a44ad8d321ae215fc4ad057d15b613a8d5288830914220427d84fa15b2341c03f13b90fae34183ea8c6b175c35b40d3822e034a2d8c5b10c6922ae08889d88a3b186428e43cb879638620c0c1811651203619a89288d870ca4361427384e62bda0e1c129038505f6146817c891b04dc094848d1019025ea29809690f3123c43c40f9820a028c07c454f86c2153a026c04d21412186408804c8bd717ac55b483986f635d2406c0c51019209e0ec8bfe8fcb07843f2480d817e304a405caed03c22d623f2c1e715cd1f861ab836518491f0e32f93e88f43138c94c478989c6401a3b2c20f17dd1d1e5bb8d208e27078c52646bd83c62baa35bc5230d321ada0c5c02d03151ade29f894a8d1b1d6435b4643865a0e2a2f1c0cd259202b432991ce88df11bc01085e288df178c237801500aa304a320ce71154115de2bb8a308c6b2cfc6a645cb98aa083c5c3457795221114560456b97e211145df45499c122d8229dc6c71e5514ae6ca820f17d113365d78ac089931d645f4449d970e075c5804415958228e43e08a90881b50e441c440b9a8a3812204c1e31669101e59a81e315290e3e1c78a4503c62b8a1c7c1d903ba28aa1bfc92b14710d0e2048406861f19c4a9442fd835613743fa898f14220742176cde711ed08860bb94a6842734045744131a5061ab2091c1e303ba2b72083c10703c6077457a4107947a076452a40d3809e297a04ac5f1157102164208446805700ac026c085012a034c02687f906520bbc95240d3809a1fe404a80850652034c0958a1681a7013404a80850652017c13b838501a655d4264851281a702541bf8085009a1fe4194805f0fe2090a04ac08501a601344d180950c69034e042804d012a034c02f810714e5047600c80411865034e04a8085009a017c0699575020f485c08e40d3812a0214026805f01a6041c08ec6bd0c81041e3ed928081a7021402680950ff222ac02f829f18761c5443087490ef21f0c2e38123020d02a67358548812b01340428343067e202a026c085009a034c13c80a90ff2025450b40d3810a013405480d301ca1c6431a40d3815202143fc80d316de0474694880710c21c6c187411d809a1d1c04240d3809a021413e82730502016405480950ff21d2438c8b190ef21f6c5bf8415101226dc90b83830d1a0884a13813101a602341b08af91dd640a43f280d505462f92069c0390e92048c29d8617015e00a48de851d029643b4486404d815202543fc804d142e1fe4054804d010a230c06984cd27ea2dfc633404d8152025404287f9009a0bbc1c5811d16fe201c38d94310485047617782ed0715013604a80d3009a27a41c140d381521fe4a13809516de0bf41c78a8a809b02a43fc9427012a021438c8b7f14ae10541098021009a50c417880d3233901363a48719100a1bbc321827504fe1f0c2b585770ebe04741638a8b009a2852098c131213102a638980a886f3102c20640a9810a0de404a87f9007202a45b790cf1a524b22054c749093a02a2069ca6301a60a7a1bcc0950ff254141c1811d0c121ddc5b78378899b08444c1438f823a0de66948378812b1fe40428095071e1d9417783870b9604e409a8cc7284e08443c4852b09991e263c48e4a8ecb0e3c389c8b501090e3e04a80850e2618d438987f9012a0844042871901ca51fc4c18c67071e295a389c7f9012a08440429505082a1c4c867880d100e319ca9e864b13060164aab4713aa0a02143fc8749068202a440488c918ce1f6ca0389828c6b2c6c40345cb86562dfc9fa438f8996442a04ac0850ff2025413d838506f604e4a13838f0d1a14ae70987890f0644e21c7c09507023ae21a3ce790592395a10ac0310a5504c677f82fb20a502562e58b6f010a1fe44038d2910c21c6c10a830f02620252187c68d04860bf400e882c812b08543fc80850b962dbc694808d10c2202c867822b066602543af874b020d025637d88c90dee025210ac0850b96145c098c27f071d02a638c87770151048e3659120809b2d9c38c824504262c6402680590c86152c0914095812a1f8457c412398be048a083c51d10a9021604282150ff20844a9e8c670c220c441778764810b1fe4098808505de041a173c129290102163fc8131010a509c187821505ce0d1c34683830c6a29cc0d594751bee384417b80088c6b1fe4a1387130c690d1e3fc8085284e08547004085861e1fe409885a90eee1e8414c8085068a02b402a8809279e02d44e140858ff20a643ea8039042a04c404283468fab0ba41c84085852e0a643bb84e5121a02140ca8ddf037d1e860988777061e1fe43a482150b520b9c377889f058e0ba43d08345015a202432c936f231204223d0c245068e13943d0838319f604723d0cd3323da40548948fbf1dfa0b8c828430f861e0b9e3fc821502620b9c3048ca50eee509c70042e78ff204c42d4813705ce0a6231acce7212d14760d6869287070e0c4098ec287072afc40a8ada857f2d7c21c8d4a842b0afc10a95050ff2285c10a87f902620dfc176c63518150afe3fc81312a0a)))) (q (q (ReplayFast.packedGroup 6 0x3540ff806f0d4202345208ba903d200342618b99085a177c5cd8393103e541457f82ab18d2435c22f860f047a179a2efc06f01da29040f493410019130e03780ed148207a45bf800c81db03b42618825098607fc037808d0bbe4ccc9a08a570f7612845bf863d03b62e645cd918f1d924e0a31ec0ed0986177c5bf93330f764d040ff806f011a2c4456f894b1625177e26180ed00de0234006820f2835130e07681ff00de02348e9923d001a079c5888d07029a2c8441b85df0f7103b6037885f001a078431e867b02b2057c26181ab01d9130e037885f001a07845d4808d00de19ec0b087b9029a07fc95385d50f82217c00681e1012e130a33dc67b00de217c00681e103fe1eeca8587b90f82341c5d4467b90c61ee4037885f001a078431e8d070cf654545cf467b9a0e01bc42f800d03c202345d18ba083ff01bc35081ff001a19ec42c8a6d03fe003442fd3332ae2218c67f485983fe003403781df03ca2e5c97c8b0e904b33e4037467ba47a32620ffc1ff00dd18f6a2a899a8bbf06aca6781bf12fa057444844c397422e8c5cf42ed801a01bc0f381e9144d056e2698237104903560ad806f80de330c06a8ba7011a289206acd07029a035453b885f05da2c7c4e4808d1906130c42c94ef0f7248f48e98dd30f8200346478c970cf6463a261c0d514ee27245b142ed81aa29dc4e484c323964bec9d68cb5195a033c07a87b91976177c2c882ed1b75130e5d3808d196a049c66140d5990603544bb8111131e445458f8bcd130e0d848e98c8f001a130c64b808d091e109c28488cb119e229448f8cc3011a3a2c495863d2a1a1ee24c7c0d5001a130c64b84a3191e474c4bbc0d512ee003206ac0d5163e48f491040d581aa4be45d340d59986320c06a8b7f191d03562618c9709060354a82898689874d040068977098611f458f44c3822244544e484c3244125de0ee8ba68f731ee40378cbe8f7325dc5d287b9247a00323dcc7b903ce2c723dcc98f001a26ac4bb8ba525f6033c4e3808d239603d465588d903221ee465c498f92ee4be45d249779982263c9a08976931f0704350800d296e02341074977992a32040468b7f266632343dd894b829e3b2450148ab86a622ac46648fd85b20b3482990590fc6410247bc48907fa122a402c1630c2619dc0bb88048feb1fd485a90bd0efe42fa3fac7f50f221e1486247f58fea42da466d4630f1a1e648ba48ab8f0e1e7c8b7480587ca534a32ecddb0cba273400547e7892a1244616416382ee058a37fc2d31da510f635f87ec879b34dca228bc881ef267c01440e981ee03a21e5c8ab087a335c56443b7937e0f2c1e683b71e291a9e2758d3c8caf0f0c83d416f903e05bc28b82ef2ae1143606588cc8a172a2c41444858f22426222dc9d71ba20f521d5c0892a990ade0dc8029090e0eac15b445988b2195c2a391a888b323f42e986911819106e37f945a8347192432b81a282df032491e816e83231a5c34a88d882df54149a095710eba4ccc3dd8a570a16128440f8b7f0322119c78b921f075a2dd4531854d083605bc5eb8b4713ea355466f81a902d634a442e93231ab505be1c9816f08b611649b3445b8eba2ffc4d98bb70bea34a41b0907f2646182222cc48303ae55620b7c75d14a625dc5688a89035205bc694885d26462b5220dca4726ce0e4c20d81df08b207944db44598cd2327484181e512ae049465e8aec883719a45289383029e288a1acca9914a5065e41b8a388323032c061934108b60eb4a3d845f14ae207ca829333047a54f4ab8850b0eba1d6c162898f032206fc0cb835919a633acaa88fe886b3142c22d845f06b230ac6628d0f102623da1acc50b08b6117c1ac8a7d08be116c28583590d221a3c0d395450942235c0c981990fce106c409848513d620148de441b8a1a077c5d5435994f62a7452d881313a9065ea82845f2666551452b850b103e54f422d823d075a51ec0c28f2310c2065c1ac8bd708b2337c5548d610e520db446b80d50fce3bba1acc39306b2106c5c88c2701aa4db220dcf27142a0f5c7c643599512285c5334197903e117c99995451e46116c1ac881313b106463ad875d037a05640cb8161032230843e686cf0c2e1ecc6948029139e196a1acc45f2666551452b850b103e54f4a82845b047a51ec0df8f230d1e218420d81df10262e4c5dc835913b9106e3538a570a16207ca82845f08b608f4a3d894b289a204c53488d7132a3b1c2ae8199083618324c7d47b26822a3ca8293412ae21d5c065845f2666551452b850b103e54f422d823d075a51ec4c78c471a7e339450a802b13bb086c4ee498f8f7655144c78197032a05843cb88d7188a324c62189fb258231024c7cf23131e077c4098ab48a1b086c52a83590a192a5674981191c8d2a2e0b0935315152a4e6c1937d17c527561ad821b13a92a2e8b291bc875b374466e83ac890b2f2c6878d2d1a62121466a450d8a1a275235bc8130d6d1166545845908be2d1a545cb0908b630f253ec1df1705297e43090e494ab09141ac821b14a927564ea900094ab3fdc91393f527e640ac85583131dd9275691393f527e640dc86583131de923a647489d4942f086c1ad89dc942b0d6c1b68a88898b13145ea49ef9d8e20224f6cb7d262a2bca4eecc711ed916862d08b9093b32f640ef8aaa939f151c3bc49c39cd2) (q (ReplayFast.packedGroup 6 0x143616385e2801b1434006441b883600324b8c97100191036163840c856f0adc006416f82de0032512c2c71d69190e163864294430b1ca184391858e0e42099c2c70265227e163889e920b2414006482d858e20b250ecd050019286e67a800c942f0b1c58347f1858e1fc241ac2c7106902ee16380ba8d7f0b1c35f49cb858e272a50ac2c71b51214e163885294270b1c6534047858e011a1cec2c70739283e1638c0a94170b1c54b4a09858e48ea503c2c7195d0836163820c89b313640064a05858e283a500c2c723fd27fe1638b048d130b1c34449fd858e4a4a4fbc2c725e12096412800c93eb4f9c0064217858e085a4f7c2c7282127ae16393c693cf0b1c91749dd858e4e224ecc2c726612756163924c939f0b1c9a149cd858e4b124e4c2c71829271e163929687430b1c1d049bd858e48424dbc2c7241d1a9e353800c8eb71d6c00649b5858e45fa178c2f100190b96172800c85d70bac00642ef85de0032174c2e90019032e065800c85bf0b7c00642e185c20032159c2b300190ac6158800c870f0b1c1c342bd858e0af21c5c2c707150dde1bb800c85870b1c16142c1858e0b023aec75d001926ce16391aa87030e04006437386e60032157c2af0019031e063800c87cb05fc1f240eb81d637d24d6cd410b1126ae3b686b0935306e40cf49a78ff228143fb49a590c243fa4cfc03900823ab40c38f5e933b0b3416491230b523eea150c4e10541266e16386bf2051265e33183f4932b015405686d0931f00244c782cb059237b24c7ce11059e37a209dcad30276071a4c6cafb0e522cf24c5c3c11f19262602092c88fc743e43f1913e81db03b44c482d3130237f48424989a06a409c3f19030928705bc4a149878472284a4c2c25527c925f6430914a92f744dc7df82d7212d183e2f8860e92f31d4433d401b803654520adc01b02b5224600d889092ef006c927450b8036142a286c01b0a1925c600d959a856f006c15b40fd803603f222cc01b08b1259e00d92a892b3006c4f7440b8036102a1fcc01b07f1252e00d8c12927f006c60647df80361f7a482c01b1a5123fe00d898881d7006c075485f8036531242cc01b16a1215600d885490af006c5da40818036020223dc01b08f5209600d956e8fdb006c54347e980364bca3e3c01b29dd05ee00d817a8f73006c64347ab80362f4a3b6c01b24f11dae00d93048ebf006c65046d980364c8a36bc01b251d1b5600d92948da3006c3e346cb80363b1a364c01b23791a9e00d919c8cf7006c36c4029803600a2336c8ef0b49199e00d89048c7b006c91f462b8596538a076d0bd01da423a30ac6151fbe0b3c837461585b60b4c7c3455d8aba3f044de90988abb157416a82db217915767ef82d91f3113061658e4e887b05bc26043d59f8e3f9416c8f9c847b05bc21e823c81931fec1ea89d722f205140dc816708b606c432688b90aba4c8463286d30c2a006c05980c916a21674a47890c8c2b4a4c8bc455d8da61b240b7875e8373006c2ae405d8036194c02e81b923c110ee4f3843b18a910965a18c6f157d052621281488a9b1534249937b10ae54bc571460f9786076c59a45e79bde1a4a03ec07d0bce17942f48ad08bcf01f456685df8bf636da28fc6af15621a9a28dcd7b01f1140e0958139026113c66a086ac876f0edc70f42f385e61fb400644df9fae3f6c3f98fdc8187030c00644c38d8a48aa176cee7001903de00d862a81e3006c9a440cd8a8e03c4a1240a38036543a04fce75201e09847bc402781920032012d31d1a6e0c741e688151a3e00860b7885e80370084a32945500361a8404f851b01ed0086a2a801b0042027c28d939d2805006ea2a8021003626cca268a088037008400d84c305da4772010c0250042078c0ec9455013e028c4d9876d12cd009601084e9013e146c9ce945501990086274809f0a364e7426184df28aa177a00dc09f0a36006c51082ed14164e74a2a88fe8037027c28d939d132e006c0f38a0a803751644fe801b0dae009c012802102de08f4a0e950516fe24fc4fb83b524e627aa261c811233e0f8c04f42eda1b2027a07bd39d05d903b63f190c6813f130c278809f0146006c01380250042515407685030a3e26d44d289ad1352079c4bd9161134e158c07b451f841e199a076c6150a3e1a4ca2a84c309e2006c01080ed0f5633f22efc5df041e1daa2efd44b1369140e51087e91365130e4ac8f24819b26144c6899707f625ea04fc09f0da21b5c36586d5288220440668a1b102a2802066c0a315a6006c01280cc813f2044051801b0daa1b5c01286d10d965104924873515a62c5c261809f019b05bc06644c38da21b5c36586d52882028c4088b1715a620544c58978813f006c010809f0a36282c50389ff130a25c439385231339129e25384fd0a0643e2253d09b09f2423a22fc2db1f3d0bb69228967094e25ea0ffd0f11f5a0b3c82140ed81da259c0f489b281db19b450e40d58a022182046cd691ac6148c6b2406f838a2272006c06f01da08f400681e914f201bc11e800d03d203b406a82ed2532139453584e314de137453884a103fe023433483f50f72058433b92e287eb109c1c9848f0f8224ac1fa8432847b48f406ac0ed00de03540f081df001a08f49a08a70847b03b403780d503be29e40f0800d03fe02349998b7f0f76252c53740d581da) (ReplayFast.packedGroup 6 0x24f448b891f122a23bc34b8183183a1d5c3f984230f5228cc3b0851f147205bc48692db145a24ac515451f9326258228bc16f1462145451d88190ff2201c3ab8a3503061d843d48941115a4c7c3348a3c8a2b05bc51886a1293a288c51a83fb1479144e02a8028899705644b341b582e64b840da84c18da2341a20fc48f083d119e239808c870b0e1421ec61325f910760618028870b107402186130c32193c329864702ce0e1404d93a5051216221c2c6130c32010c0b3864f0c8e48c49a280c3010e1b421bec5db1a5504ee2c3942f137215143dc402182764f4401040e79cbe0b3c73f402181ce06f41be8021230a207c0b78ad30d250df62d480e7008205bc4fb8b22847b2c3c16a84c081cf039c95788b081cf4ccc37b80e7007216a40b7898f0fe617bc0948137037e34f42268ad3141e06b42e7885f0611039e99985a91a0e05bc4c780e70bde0114957843d02de1bdc40f802b0a9a3a7c4fe87cc81cf04ec2d4837d004205bc40f86a30a2a4abc11e802b01ce132c23340e782de039c2498b5510262d4a1bec16f0b520b1e1c2837d058e061c260c4c11ca10e161c28513030e2d22289cb81059239e21c2cf19030e395a1bec2d5059e3712163cf1305963c4209dd3330fe6145c37b816f29060b1c0df86910d1e4abc68387f30a261bdc0b78a0f027628842f78a471042147c2a6802a82771b3416381bf035a06bc34887f30a264d7437b816f141e1eec3ab837d070a04d409c812b018a04ec4a1802b0b9e266444d830914f60b3c83690650f0641a253dc4df1faa1e0c7ec49998d9a266433a942f24c2161a4ccc4031b910b1e3f9851326ba1bdc0b78a0f008206f44ea879714f61d2c92589991a82193c1638009059e2c8409a813926f216141848dee964328945908c911bdd29ee53d816e8cff09b433f4b23931e17ba411c6091045113e7668eab05a639fa17fc051031a0fb422782ff043d2c862ea807d23620f2a4fdc9fb18ba17d45334b1f80ae027258ecfd505b645a2582c6530c9e186458240678c9219340334a57896a382a267cedb1baa0b6c267482380fa1bfe6d386ff05a60b6c7c246ffa0ce0b3c7eb450f9c9e0b4c73044cf8dfe3b6a262c50f14ad08f60b784c5047a145221ec82302de145421e84c5047b133c09d823c887b208c357864b0c921454358928d02de181c21e82f32666201c35fc6f7141d10f60b786bf087a0cec19c938e962f41cc8a382cf1fc51afe59486be95a71d2c3fb8a7b8dee520a523c32d2ae9008e50284810045185630a8dfe87e33b540898e50804728141f882bc8033008c00c881a9337307c84944d1933a0b547c044b5896a0b4c1678fcc896b3e0416d905c88a313442288bbd096a340a410c0390082066a3e2c1271a4113f635084fd27c114f654d84e90a7a4f82346c0bd1e8e0bca332c35509220a8c4cd45d7967607645e444fd863a1a8452393c089a3134453d84fd16460084664831d1756175c0f08cd28baf13f459184d114f61a8401244fd963a334c2688a7b09fa332486c8cd11042333434c85931996148c332816f15a633c466a868d199d13f658e8cd309a229ec8ec8ccb199a1f144bb8d070a0631cc3b68cd1124a333c291933b0bae13f485747c583b22eaa2d2d199257e1692268c7c517560c746838b230fda134459047c5962e077466488230f8a2c5a166c98f0b520b3258bccd303ca2c7a3e2cb170f892ca60d881bf008227da590c1e319912c7658e81e719912c7e58e8b23063a33240f08baa963b2c7491e8baa963b077c0ed8a7b00422c8a58dca2124cd2676165899c823b010c08e4969a7560bca41cc0ef10710eee2eb896883170eec0c540cd806e318a03fc07f01990e9e269848726560e9c33d408b811601fc3648667037d2c663da867a96271b2434948f385263c122eec90711e6148c34c85dc8d7b1af45264b11835646349d0894a961f2e0472842cd80120b3416582d31c2d0b3670882cd1c552c2e1268e6e959b2b347444b079c7a0b4c71d4b0580ce00a257fc5530ab639ec1678e5a95f73aec57d8f7d05b6412257dc2cf05a63eca57ccaf91bd237cc16c8dec95f32be416a82db1c2d2be671582d71c212bde71b80091c560b446f64499a36212646fa4adfa5a6119414f4adda64a00d2392cadd216d0ea6276845b0752275a21dc43b0e492b5656f8af715aa394257bc2d705b2395a56fce8f1cc20b547564add85b63e5a56ac2db1d092b4616a8fd0959b0b5472d4ac385aa3f3a097c291025e0e32558c74501563a7254ec0ad00be00a254cc0510736254a54bce150d2525e63878978951f054403c44418b7a1d3a21dc441087515de2bb843f14792a2e51c8ab70a462ae2543c6cb100d29f612d8e8c94f317b46c54a6f925e29bc1328f8e94ef4244813830d1fe529c64c38868880b10141a64a6f84d624ba536c0f9129529ae0f38a328bd73e9c2f985ea812b025445bc5f1116d025604a8d9294d31b2c6df4a5ba96e28e45f681df1b3929668938d9294ab2bc40f38c0494a71f945f14405880a0d2a31ac7610c692946a868a38948f079c5234179aa4e05e44484a4783ca2a42520c65f0cd62ce2513c02714b1233626e8e0c915721640e647f58fea22ac3c988cc8e3f1c7c33d42c790c238c209dc2c702752626163898892db0b1c92b41cb858e072a2f1c2c712d9))) (q (ReplayFast.packedGroup 6 0x119c0d6885f16a1119e0468097230a492a21cc74b0e9a179c51b924a811b16a40464401859e3f3c2338fa4811b1d243a5851d01d60874369808d10c244f48948e270fe6492ca24913b23e23d6c1e490dc811b1d2c36380210e9a1d6c28e87490da61b3410e87570a220234004905f20d2492ca2491f11e660efc81e83c920d61fcc358906d01aa1e0c21c840120c9023601086c70da61d243ad874b0a3a1444366821d0eae0b3c2f38fd9011a06f4aa184010f763f543c184de8a2303ac8fd851081d703ac06283ca8a231a844a887cd0fee204428891ed018a22440b38b07255e3d3429e85b30bc2124468940eb861203ac1e5408d859e179c7e781b1037a47c478e8fa508e60f24046850109bd2d46930813a9543147479a49ed80822894588476580622f7c9df84468e1f16a44c0461ba30e1a0443185c59b3e20443fb861b10221fe437b84cb230e532c3e644cb835606fc02088110ff21bdc22b8d510b3e2c442658c588b3f348440887f70ff21bdc22b8b611b4221840d5924b0d964b546b68493004e07941c140e3826a123401389ef05e62be409b80bf0ff21fec04589b31022207c2cf868101c61d922cfc027017e27bc09a8af905e626cc09b812923b2468c29d87150e1e25b41a794e70b89038e40889ef03a24ea44f6836703b242cc5ff859f2152129c27080e294df010440d49a18ea6512231dc6771e5a06e2136c26d0c7523465378aa08c774e6c31d8c4f1ca918ee13289a08bb3176431d88d096934bdca6d497390b251c2289c039015a144a4acc135031d0c1618281c509ea2ec20eac1ab12e6075211ac75112b103be077823506952d0e84b8c7b213914f66938d31024e2f12274c4e909fa14f259fc64b18fd2cf67a08f3f05b63c4a591c0c30f8e29a2301cf1f1e6e0b3c7b045378c0614da590d4430015038e40f846481c326f4349400781c2001c0714b178f921f2c33d4a01808a27da4c0c8350ff523f643a858681db0bcc0218a0111ce03b2165c2cb1d01121647e8799090923f689a8793212d18ae84d913f0f0e451a076c0ed130223f431587e29303260416c82cb20e92c2e02f95748f231e443cf909a960f47c40df814521cd0f561ea94508f630f6c1ee8fc287ab0f5416d82d7213d1ce601e873880231ec40084ad383ca07a4580471f8c9e185c38f426da736098c136492392464c7c5f94aa19d424f1472a422f91fe08ba53cc5f114f129ee232939f25092966146818e86af01442ac803100ee0d5c66c883a94a7294c5ed4a5594aa2fb2528c9671295264e5d6814e92f7092c7514975851e063a05cc0b9039925364078c7528d5250e2628938906f422484685591d050f06340820f1722507c2e543bf877e3d2c1eb8fa4877f0f041df8f1c8b3706bc2cd8c649053461c9f092a706b1201619c833d101d1f163e587c9100a19ea392ca5917d11b5e013890c8d6f3ab43be8eae878f128463a88f087870f1c72b8e650786394a1e3c3c71d320f6474a43c7877e0f1c758465794e225d21e7c0c301961b5a1dec657079e0ef483e46578cae4212335c993128516ce5df87c51a3110e668c8d17258234721f0cd6b03be2f6a1bacb5b0bb62d620e8c97b0e4a0b6416a8fd682cb2a440a7c3e1029e06c40e892ae829f10e45258aa107c2050c0b28aad1582053c452894d157e19a43e9838306ea29443f5443995822a841f08143157e1f4c0b294cf02e628e420a869507061adc77485b3156d03f607e9541005110d6a4f8a38884b306448643e1903a3c9451e87bb0eae4a3435883e3156e175451c92c1157107461c18ac1029a2afc0a1882903a228e4548843514c1074655f882914722a4441b92a715424d542124143921a06ac151851f15422ae48c28abf0d2e22dc33586930b1e2b041c187d30872420498f87bb07c2245202ec05d0286374a02ec4dd1ba601740e84a69837e3cb43644a4785860ddc1624a3d903a1fe251dd401013928d607e8df49467136c9564a3180862892517c4d3255928b61fe83ff06a128ae40287cc8a1f38bc28782db059e3a0224fc02f093d28a677f8edd160e12e477d42bb857629a2511c4db03624cac53449c984b23daa4dfc4870642122a4ccc9991fda092c73f499984ca09347334993932640841258eb693270994585494392863f2a4b0c1dd03d22e424a1cf7304b23962381ce73162d1b865e781df1a951a8e94c832d25f509b612b826d1c991a16262838a8ca71b8436f86dd22cd173e141828f0e05126e89f849b225915de0109570876f0edc4df45158a2a15dc6f083d71bd515de1e083bf1bb915367c78c1b1fe5149e3a8874905e5145670d8ded078a37921aac1d9054714541aa881d121a060e28a81830a4e0e2c5148a3106ce06ac1518491145e2724a4a84dd145a33a434442a38a2a28c40d581830a4e0e2c51483671c221a248149495054628ba293c51506aa2074486851789ca03da1aaca2b147a145451881830aee12541aa82a108ca205487f43558a2a28c40c18495147a28a41aa838b102a428228aca3d03064d04517950514520a8c91e8a2316fe28b42938a2a830705bc5188515121a032c69c8c1d03061fe428b875b0eba1b2a0c1c515147628f4334816f1462206451a931f122e247c0c187fb0f761a14516851fa3a624320c1c515147628f4334816f1462206451a931f1232) (q (ReplayFast.packedGroup 6 0x104ca15892908d108fe7e180c703d703cc97a806e81e701bc262957b12f9031e03781351d5a00bc0dd8f01009e04e489b8111048a0dec1c0828f15b209dc4ee913f20324154385855b0736216a037c1bb1e02044484d806f228e031c079824504a240649ed887710d607ac7e182f3047e3ab414c802f1532152c058878d226e240c896853b058208120f5c0f3048a06ec780806f228e094480c93db10fa213442088771b9e014c84d830702220aa482a80ab072a037c2d7913703d60d5a140c787227d09460dd8f0104a23ab402780f3048a031c84d806f228e0c1c0888e2b0f1a1e2c3159137229609d413f8fc305e643e40178903103e44b4253818d0dda2c940399307107a21ac8bb8a0528910946079806f04530a0431540f380de18ac079901904523ab411fd09b00de451c3c684f0845306ec78080c7213601bc8a38307022209443c5914b103e0dd451340f3818e06ec780909b00de451c18381110e2a08fc93180e50ada00743638ead1f860bcc160825d144d031e0379147213606ec78080c71f860bcc3c6878b0c5644dc8a58137103e3ab412e822905f64064199912309ea07145c380f326521eaa17dc229018e3f0c037914721361e3489b81371d5a00bc12e862b02222a64162c54b0e7908a60638fc300de18ac8a3909b0f1a44dc481912d0dda04dc756802f04ba06ec780804f05e604441149019069e0a549ed8a99060621dc2a581850a763d44435896d040908a67e1802f045209fc87c818d00e620f4435820713c6381c1e883ef1ebd031e0dd909b00de031c80c834b055209441298ead196e44fa154c1bb1e02014c84d806f228e4f6c43e88410f1a18ac0f5827193ce0b920f5d13702220a2414590f91d5a240c896803127b1031e03782710c5501be0379019018e07ac138c275168907ae89f909b0d1e031c0379019058a010c0dd8f0120aa02ac84d82fb02223ab4027826b05520d0489187ab09ea071406e884b10ca1e748a5881f170e09c487c818d03d50aa684d80c700de406416290551d5a06ec09e830100863c0426182a9225a14dc4be881f1006448c3d583048553426c063806f20320b1482a8ead037604f418087190ef21d041358f01009e02ac17d81110062156403b883b245a211415480dd038a448c401847b12f90c0613581bb1e02013c05582fb022216b42ff80df12662124896883f00622c0a162c3371821031e03790190e32426c0dd8f0105e6149c19b80b10742031c162816f12e60c0418292ff09ae448a180c06f20320bcc1d0816f0162149c19b82c5018e397484d81bb1e0225cc09e83050c02448c401897c80df426c0dd8f0100de12ec1808fc30a0e259401780371d5a4ea489645078a0e13d48a584d19006448a180c4bb00de06ec780909b060204442688ead027a094448182e5225a415401894931076224c79083710a96129c1448eca89a332dc03744bb80de426c25d8251048e3ab44f78fc2897701bc84d81bb1e0212ec75689ef05e6149c4b689dd026e49ac19d91370bc2448c40f84f5038a2e1c04c8be70bee038a25dc06f03763c0402981111c5601a409e8903225a00c425d8073031a061c87c8f5f142e0bcc0588441289112ee03781bb1e02426c180883b1182239c179852712da2774236833b224613d40e284ba84131bc458c406f83763c0484d913f0222082482a82530e1601bc891879d1006452a1abc1371d5a426c89f825302220d5c2684209a13644fc1048ead0d1f04dc3cf9136841301a43a8909b03763c04104887710d604f4058868f09ea448c19d82c1182220ac7e1468f816211043a881bb1e02082411c889304a60c040888e2b06e2515c16141bb825a06ea181c25100a20c0c41841bba26e04ac84d878d228e28443c8913f0bc2207c71588030ffe1feca2b80f70a3a448c0dd893510aa20e4ac288f08bc31ac44be453d84d6097489f89e71f85144649992fd167e2522278c137226d137e87c89e323f2381a268c875225911ee3fb86bf1479119e199802288a31be4a4144398dee0efe0109482876f263c4c442cd8ca21c7a15cc4d11f25008636982cd23e21a3c3ad80ef0bde011402181bd0356023401082b90da647c40d586a1263a51f46a887f71e9a20441c785b2857318349f093531aa23d32077c2cd037a06c40d781ad011a00843ad87490e9a1b4c0628139026e04b442a85a9058e0efc9c791f108720ae41a580ef00c6071c93084630c0a4e348dd83b7131910e63a687490eb6008404682cd035606b40d781b1037a031409c8137025a21542d483bf271e0b1c34786cd0d8e10e44e884e713a6071c23d81810fe618146fd88eb003626349c64439887206044788f9309a22674826443986ea0f1c7c943bf9e6a151c0e3860486eb0d9c3f042cda49602341ba81390eb61d341664375837e01043a5808d0eb61d2400c8a2518ca324498e90e6827706f42784067825604d4033408d811a1d240e3408d80421d2c3ad87490da61b1c0468c9b24da04ec03e8439035606f48f893e103ff0efc645413b8eb61d2c3a4808d19361b1c93680210e9a031404b8467035a06c40de885f027604f422682c701d21ae41ba8b2b0cca2d4a09dc75b011a1b1c9368467035a06f442f813b018a1b2436991f1036206ac04b80210e9a04ac26f837b051e131c1db85b108a2139c0ff44df811a) (ReplayFast.packedGroup 6 0xec05b913f02aa21a40c082f301be0a44050818f0af215f20c0c0691d5a001c89b8761030206de3c6909a8303037c191812e82ab02dc89f80691d5a001c87c91371f861d8411c80d302aa4064282912306721e3484d80df025d034e9168239000e1d84037905505e6037c27d82912032063c34340b78f0a44da042cfc31c0e0f447af81450a25020687c8fc3040a4ac4100912d227e278c1e88579030101a689b80071f8601a401780d32136020460384fb016e406487c8c6d092e1b6c37686eb225a4524042820107a23d7c31684de810b01447e1802f010a21c205bc08101a6426c89b80071f8613ec80c80b7022b0b8482a40b7849605bc0178115030a24e2040d13701a6426c60381b7000e0c8c71589cb0ec201bc05b8080836f3f0c00384fb2032092c017806f20aa04540c690f902a30a3c0d14115861a4f9443e884100a226ea040ca051aae06dc3444007800e426c0698f01000e426c0408ead022a3f0c12e802f009e0bcc0378e2b02a206141818073203220f443581eb140207f489690f90dda1e1c5ce8207227e452470383d10e2a3d7c4d0820882a33c04003909b01023ab408a8fc304ba00bc17980b100de0a8c0fb8a01225a1bb40c690f903fa406454c93eb0a9629bc0378f5f02a228e410fd47d0c1907f6003909b0f0e44fc13f806f0f16285440f914a83ef426c08a825d009e0c1c3b081eb10d221ac11c88950dd20dc480c862b2136129c27a88c5224507ae4158205227e240c89640db84fa43e2040c00721360204069c78d226d02060038761010208a404082450072001c17980b121363c047e1876100de406402986e910ee21ac40d80cd840a44b4481862a810300e4003909b1e023f0c03780812032014c12386e910ee21ac0668205225a15d46fc80a4819b001c17980b100de206a040c0070ec2036c31540079e023f0c0378e2b000e3ab401c808105c241541ca888524264964066913701a607ac80c80db2a4609f489f857521f21b8c8968263006e45da069c24504f2034a0f5d3db02fb0934abc913e819b001c756808105c2415478083950f0a44fc148888524b2484c3b080df00723f0c0378e2b071a05f438a93fb2a4615bc2c0857906f244b417c89e3019905f6780876100de38ac80c835127b6092487c817d143e21b47f3924081031d840038ead01be2564040829115b1037e26281bb22960a440f54081800e3ab47808fc303e201bc4f5895914b244fc122827921f21b8c383901927b621dc6e783910032288482a86830e8a2ac4896846d0a3200dc48793eb0f5e0ecc703400780d23c042bb8ead02263f0c780804f00de07dc0fe823f031e091404080df07160bd4190831f2246001c80c40df80de087a040cf0120aa0c4c05582451f8600bc027806f0032094404080df20322124423827b04ee484c6e7913f21f227045588e0713c60986236921884a301bc2d68822847f01bc1709055181e087e2d685af0c1244da0fec811009e01bc350931d054607f40c782e120aa02ac18983951112213406e81c103b213320fec06f263a0a8c0fe8245005e01bc0c690f9051e09dc89f90190dc60e2c56793da83fb0914017804f0ec201bc17a8373031a43e41478277227e2b6480c869d10fa210403b854b0ab244b450090550c0e02ac2d6808083ef3c043b0806f12fa4c7415181fd03ee063a0fec97d00de013c1709055181e16b42d784eb226d07de8a5818d21f20a3c0f5c78f227d06ee03784c5154e25f20d1c577031d060623c8f5e81e715e443640c7809e0c540e281f70d3902060298319193d01be03781bb1e0204d409c8ead226e013c0408557227e156c175876910ea49b491891490ca644b42e7824504de1f8c01890f9088e4064421870b13c902060dd8f0100de04d4756804f027244dc7e1802f018e43e41308447107a21ac5ce914901e607ac70383d101021ed47af81a322f205140c0885483d703cc03780c721f204d47568fc3005e04e489b81bb1e02013c1308447107a21ac41d82391382081c89f86b504f640649ed885b228e07b482a408180de04d475680c721f206347e1802f027244dc0dd8f01009e0984223883d10d602044e0913f018a02fc4a585a70c1e2ccc8ec8b3a810301bc09a8ead018e43e40798fc3005e04e489b81bb1e02013c1308447107a21ac5ce91491c0e0f443da8f5f008245e40a280bf10aa131c583808123f60c22079c1eb00de031c87c81351d5a3f0c0178139226e06ec780804f04c2111c41d884502220bd407990550156037c06e85af038a451c197912281e701bc06390f9026a3ab47e1802f027244dc0dd8f01009e0984223883b047207b418f914701a74f6c80c40c780de04d47568fc3005e04e489b81bb1e020444063823f05ea0944069901901e641540f68321228e448c2d78007a7b6071443e884d000d03ce03781351d5a00bc063825101a6406417a80f303763c040278139226e044405581fd22460cbc651914683fb02ac017804f038a03744249259107e087c03983e7030a1182069c06f06ee0bd40dd8f01026a3ab40278139226e044418f89c7065641548919147015607142d780d301ba40fc4248a2d107e07f403985d1133e27145c6425180de0ddc06380f3027244dc09a8ead03763c04715824b04ca406489f831f138e0cac38a9055228e034c236903f145a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc019818f048a00d4780811b02260c2c89b8ead13d629641c5913f21f20cbc385912310b6071427983ed10f6231c25e4035806600048a3806f140d00ce00390190002451c0198ead006a44dc08d8f0100b644fc38582eb1f861b8c198803d00de0154aba8931071a0a3487c808507ee21cc48885f921f244fc89b811b1e0200e4000914700de1cbc2fd879b229601a496b89511a4501a604d948f057e200ca4c405b866204ba01ec06f048a0e3201ac2eb1f8600048a381ed20aa01bc01a8f01007a016c0528df9225a05f4171405b8afe15d489f87dd225900f67e18245051a524c45790f910d2278c1e882051ebe44b42ba8478806b015419885c1126100ce000914700de38ac0908113226e3c0465288bd014e4a32003c001228e25fc756800718b6044c78040078002451c4bf805b1d5900060039137000206da003c57700663ab4000909b0baa00d4003806f023e01a44308073007a298453384f503c2079c8918a3f05464beca67823b1472406432f86950d160c0c48a802d006247aa01ec5d5000200cc2bb8069007a01ce4308ead2136047c03790f9094e063455f82a30336312c0a68a9114724a9c560406980663ab4000909b023e01bc03490f9031a4c7415140698002001c3b08043031218aa01ec0070ec20a243154033800e00043b08033051618aa019c03300aa00043b08a190c5500ce000803d000e426c037803320323c2414040339e02426c82a8745006a001c386803324fd00f600382e5000e000484d803393de0a02000c00700de000416f80331d5a0a140dd818e806715dc00380011d7e406402882df006a01bc0c78283050e43e489f818d00660bd41918321130a3c04891887d0226031c420800300e500ce16f806f0715000682a803d000e010c0198ead006a01bc141828704de43e43529019031a0144186822310fa210403482a300e6000462580310a962514896406980de044c78080ad10360baa019c007050a00ca01ac035048a00f6003806f00d100d61228007213600d4756826b0a7a44fc1728a1c806b001c021909b006a3c04122876100de00f413980a52032094c89f82710afe28ec89b8499150900f6003824511be00f487c8199048a01bc003804313be426c01a87611c564154040913f04a6406402c82a7080a555a040c03d21f206547af8199048a01bc003804313be55148a480351e0238ac37a89e711e60e54337873b110a44b42a588dc807b001c021909b006a09143b0806f1c5609a4133824f227e3ab480c827104e64fec38a952101ca0d3433e81770ade105c32d4035800e00d4756824500de00f484d806983460baa01ec24504d630c489f4035800e0914019909b015a144c01e8035227d00f60378245007a55840b88055014219f4715826904a643e480c823b2aae06cc1bc8541279d00d66188006806706ec4ac82ea800f3f0c0038035006601a47568055048a38ac50c913f049a098c06d901880d3099412e824b010100ce01982f3006a001c0378e2b016e0334060901900d2032c54e4069901a16fc58580690365030606680b7000e034c75680c114e5034e019909b006a3f0c4a9929b03d5030601980b7019a001c84d80c122460bcc01a8e2b05ce16fc03440c1894213d40608ead0a2606cc53940cd816e00cc179909b006a001c7e1876105ea0cd419c82af2032448c27a80c11d5a144c0d980d310ee21ac06640d380de426c27a80d301823ab4386816f0ec2073c12090f901be2e1c149862a81bf077c0eb84b116964c746b540d382de0dc45258aad112e12c492c81ce8183047c06040b7800e00cc05682f321363f0c037803b225a00dc05b833520320e44756811f0606267c40d40b785e638ac0e5406983921204706403380d200cc7568035000e3f0c3b0806f1c5602dc0f582e110d241544c390190d862c2c96d8b0d23e502de03780798aee0e2a034cfc300663ab40178035000e07c403782f506520c8c196901920aa1c349f28745015a21dc43581eb007644b428c86ed121e081c3d7857700d2278c0c790f90536381c1e886f11ebe01048bc923923e205ec11b83a680d33f0c17a80331d5a001c194901927ca21dc435806f006a0c8c0f5803b0aee21fc488887d108241543a2870d00d2452c3c1913f051e282a034d12d0a32236c4358051005e07c40378811098a25d489f86e31382126c2ac82150d32243c03c872f0fa2375a01dc045144900ce0038055006a00cc89f8291143100ce003806f006602b401c881a80673f0c3718007006643e4042876101be01bc101886900760e3413c9019130e045201dc329064640644c3905480671d8406f8035000e3f0c0378abd051a29647af8033071a0ca4191901920aa261cabc8869256244fa01ac0070ec201a4756803b016e0a3401a8ad8816f06dc89b40359f862af47af803300de037c52c8e2b01e644b43768039232a23cc2a582f922921ec499380348077001c7e190f90076096c13182490103426c89f84fb203100ee00380691d5a43e404280551f8601bc01d8f5f0066020460380b718c2081c8a486ed225a15e49d9803f25ba189c0788171033d02de0348ead000e3f0c7af8033010a21bc428955f0a2616547af40819f8600ec7af803300d23ab43b08ad90ec20bcc06f806f01a60a44434818f010100ee00380691d5a01547e1876100de) (q (ReplayFast.packedGroup 6 0xdbc1af8a82825f04bc0db81cf03ce072a097cb15025e080e98e81cf0d7a073c0ec931d0406073a0e5d1d3039e03540db81e903c2293457582350d2a197c0e58bc10f82248c48b891f122a46dc0e789f123a249445c44235949a218c5fb42299a0e1dac0d3422383c62a8a101c1dd054508060e481ce83fb073c38981d9039d07de0f481ce83d707a40db41cf8aee07ac0db8d8d039e2f9c0ef8ab700d2083a0e7c5771b1a07ac0db91d31a8607dc55b81e516ae533c6c48069039e245c48f892b1a2d07de2bb81eb1b0a29e42bb91d31a8606ac01381bf05fa1db44ff8d170d36358a0f5c577263a2d5c0f58be703ae04bc55b41eb83d6341c02080f7263a46140fb881129361ac41f18a8d16222c349ba41f78aee4c745ab8d8d1a2e1114683804123a601746a184651ac60eb41c9881d21ad07ae2bb931d16ae25dc4d58d8d1b12361440886991a2e375c3e991d31a85073e2bb8069036e36246be868a83972fec31e8aca8393079c0dbc5771b1606dc0e48bf8836f06dc17e8d72836f15dc0db8bf91b1607260ee8ac90c4236ca0dbc57703922b246c581ab1a46123c6d9843f039633cc5e6852506de066430581b721ea29ec84b41cb8aee348c6c58db3087e123c43081c9159206ac252835d0a12232c46788a5123e072c6a784e30f124b6c7119474839715dc6c5848f10c24e0c4958b69299e36ba0e4c46d23a62cbc0138d4f075a33cc95592731a4506ee065841c836f17942f48ac88367079c57541a783d22aba0cfcd7303ce2d320ccc577033236ac6c38da31b5a0feca4e8bf4833315dc0cc8bf51b0e069c5b2863d033d069e2bb81e71b0d067e0f48ac4833315dc0f08d86832b2074359418f86be4c6a0c0d0971d0a155484a417d807a3fd412f8f7082df11349c6855b047a02a20b6c96d05e505562bb849c829706ac49f412f810a009a08ac577025e30f408a816d170904562bb8c370296308c1af815514ba341c01392f511221dac615814508c2125408a414b82aa29740a58b2f170905b60f08c3682ab15dc0978c3d03d230da097c577186e4c7457e812f0aee30dc0a58b85263a2cb42348d0723b2009c2818977091a30e439e892506ce20da0a5c577186e052c52e8621187d052e2bb81dd186d04be0f18a5c822b41f484283bd0772427c95a8f90821b15dc0c6894b021a2d7c5b884f9021f1d64000410d8aee17c440540a7a14e3a1c2ac90a280df1ed426d8c7c80d30354034881300dd0206020894a80df15dc40887f70c36045426540698aee01a45f78811021a01bc6cc87f70ff21bdc50780a70e9202046a580c30b3a368468f845728ae35ac24180d7004e2afa040c7f70ff20a84040876280df15dc6d08811219e01ba086c57700d2368440887f70ff21bdc086810f100e0084365410f8aee15045f787f70ff21bdc6c98749141e1dc43bb8b170d96082c58c8d9d1012347c250812f034e1a440d884e70abe2d7c187816b12022434087933f11c904be2bb88090a821a4c2cc80a70abe4d7c27340a78aee1b5a034c5771b4220443fb87f90dee364c90b81ab025e352c6b580a700d21d2450787710d96009c1058b1928e622dc68f869325f610b41c985bd08ca4342034d0cf00d1029e2bb8d931b32176c40887f70ff21bdc3ef8ced025e35ac90b8d4b0356368468f84570556029c1c9869300de009c50883830c12230a097cd0909ba08d4a4a410d8aee04bc06a85c510260432097c10d102615dc06a861b022b527c2cf410d8aee03546d08d8b0e4e364c53c88110ff21d5c3fb84b70dee04346ce861314c601bc3b087490db2220c3658b170c0a366467688090e32315c22e902311ea419449b82f70f4d01be2bb88110ff21fdc37b806f014e2412086c5770ff21fdc3dd87571b16364c53c92c081e71fbc48340e58aee243206dc5910b6d013602680db01ca3f2206dc0db1ab1013602680db219103c676c82db1e1503b600088812289039616b800081bf070c4a540dd81ba0b2c74740dd85a60b6473b40db85b2117a069cef105a63b82066d13520ca0b3c7ea40c7818e418c1678fd2818f0b6c1698f82818300942eb40b78fe6119422d40a790c2204c6b584931a3d021640e847b038d020636286cf145501ce93b832d036501be0d88069a4962a1a02dc99b1fe900f69b99099048e3f0201ac0290d9225340a540078da25322000ca3d12fa207c4be8001228e00d400384d08067079c54d400780de13d4279909b21f2001c1c5838d048a0a3c1468277050644fc75690191f861c2c028802f25621b8c4348ad7047212a4111400789ea426c0038001228e0bd4198832b064a3c0480c9055038a014c055803301ba212442392591b9e247415286bb0946089a01ac97d000e00048a3806f1c56200c89181432532292c0e28f010ff6461c02d8331067a00f401a8a1b08c603b202dca4b1502043425985c728ae2ab201ec331067a39c427f82f2806b00d43208e71255a528a01ac4b1095628cc55640338002451c0378a071e020e2c192905501560cac80c805305ea063c1228007113a03743858849227e49644ba816d21f1001e003909b006600d4003909b0002451c2e0803d1a0e1fb408f834505ce3ab201ec0350002451c2e08007213601bc05693cf023e3ab201ac0070ee6426a019c1191e01001e2bb8001228e07b482a80072032) (ReplayFast.packedGroup 6 0x43fa083d31d06a903ce07984e1020e0592079cf25147a1bdc3ab87bb293a2074250931d054602e40e38761020e0b7c11b816b05f20bdc0d482a924921b6406a87c905c61c9c51c85ed01e6276a0d4c1a910ba0b8a17cd19702c9071e40390cf06ae52cc3654107a63a0a8c05c844b147a1d5c79287bb293a207440a81d9038e4a343588a0d0ec2175490040b9820e527405c410781720be498e810681730be456d918b03ce0a8c23e8ab5179a05cc8e98aab0356488c18e8d0701720eb422b8393091e297c70d90cd100222fa19ec35b0679007600a801d00be24fa22fc13505e511762bb8958816f15dc05b44018aee100222bc5771325111e2bb8a52888b15dc56943c18aee0f0221dc57714a910c62bb88c8878f15dc1e3442d8aee2dea1f0c57707c110962bb8724829f15dc0a7441f8aee20a220bc5770a3d050e2bb8142882b15dc37041658aee0592209c577151510362bb8b2c880f15dc21d44058aee2b7a1fbc57709910fd62bb85ea812b15dc04a43bd8aee296a1ddc57714290e9e2bb85e2874315dc2e5439b8aee1f0a1c7c5770c850e362bb8746871715dc2a443878aee10521c1c5770ad50e062bb85b086ff15dc26642138aee084a1bac5770a550dc62bb92f486d715dc1b5435d8aee23c21abc57713a50d1e2bb8a12868b15dc50543418aee281a19ec57727090cde2bb93e0866315dca1e420f8aee083a18ac5770e450c4e2bb93ba861f15dc231430d8aee314a185c577070d0c262bb838c860f15dc62643058aee363a181c5771a310c062bb8be885fb15dc6ca42fb8aee364a17cc57715810bde2bb8aac85cf15dc55f42e38aee2ae216fc57714950b2e2bb8d9a857f15dc6cb42af8aee2d6a155c57717d50aa62bb8aba854f15dc6a342a58aee3662149c5771ad10a462bb8b5c851715dc6ce42898aee367a141c577185d0a062bb8b8684f315dc62842738aee2d62138c57716c109ae2bb8b0084cf15dc6b6425f8aee344212ec5771ac9096e2bb8b4a84a315dc6b5424f8aee11aa126c5771521091e2bb8d1e848315dc598423f8aee348211ec5770d0108ee2bb8cec846f15dc54042358aee2c92114c57717e1088e2bb8bee840715dc5e742018aee2fb20fec57717b507de2bb8bb083d715dc5df41cf8aee2ba20e6c57708d1072e2bb84e6836f15dc6d041b38aee352a0cfcb0f047a0d1a0bcc57708c903062bb8424804b06cc01280c103c2079c5e1831d16690306012819f1a5500960cf81b7036613a406081b7033e009469781b302f213a20dbc025033e06cc274806903c2079c0db831d02f22cda0dbc1cb036e2b8c5e280c522c2035460b8ba28397527c4bb8ae2836f2f1c18e8b38804b06dc2ed819f036613a40348027018a02fc1b38025167607645e481ab0eda216456390ba836f16442ed819f036613a403481e103ce1a5c06280bf036e23b447788f5122a1a2c9a386390b6a033c4a58ae310c62f1a0d9c577033e01a468f84fd03662efc4bb831d1a32064452085f1263e245447781791a3616440dbc88d004d06ce2bb819f1a3e13f4034820f1a41067e2bb83e30d624c7494686af01aa192c0d98d1d1662067c5df81d71522180468d85771a321fe440387570c69067e0d98d07029a067a0d9c6af0c9a4a34358931d07c606cc1c781ab039a341c237814d261a06dc63b8b388393239c17941b7917a101c06a85230b4a1d5c0db8ec1226647bc27c8990836f205428091ef0d6d06ce94680d50d6217541f186a10eda06cc4d38bc707f634d20d9cd2d0c422f0a0d3c3bb0b721dec6c8419f8aee4a3406a86b107c61a8468e819f0eda18042d98d190c6e346a0cfc577251a1d1c98e8b3107c6347406a86b10baa2a4403686c11a3105be0b781998b0e0352097c577230d026e04d80d583320354097819f09ba07f20cfc199025e03dc0fe419981aa0bf4097823b039e2934575931d03d504be0cf802681ab067c013812f01aa2d340e781e3155d035611d812f17ba073c98e8bcd299e4bec0db80d519c635c4067865f1ade4c7c48988f52436066407a81a6833f04bc11d819f03662f7460c8bf7047604bc5ee81b1039e4c7406a81b7037e2fcc5e0814d0be24a9c5fd41b3a63a06dc097929909ba08a40e7419f825e08ec0cf8bdd15d6080445481fc833f073c097840d293a067a097c12f036e52740d941838aee1194842412f836604bc0e7818306de072c5e68a6a8307073c0d9812f03920c740f481cf03ce060a0e4c1cf103206cc09781f70946109c247850903d2233c56581e70306247ca67837e836704bc0e7823b149a07ac101812f8aee11b40fb823b025e073c0e481b3036e4c745758bc108ca0eb420f41b38392073c11d81b3039208ec0e78223091e2f02111c23b0392044411a8223025e11b45fd86690d42073c0fb84a30056257c5c4837b17820eb41c987c110f2438c83e880314fd088e11d81c917f619a40e78819022207dc2518bb303ce2bac11a83f5178107260e78223293a0722111cb2f08da07dc09780270c7a4aac1d68b3324e62c9a0fbc23b025e073c5e88223036e07dc0f3863d168107de0978aa303ee088e097823b17a2073c98e8b4101ee139426e8cdb1a76088c28182368477073c0f081cf036e4c7411d881503b22daa11dc1b7263a073c0e081d9086107de0fb81b6846f199401341cb839e))) (q (ReplayFast.packedGroup 6 0x9f4775803d023623e484b403d807a3e447088eeb21323fd408d8263040a425a054c15501520754108817d038609320bec15501520754108824d04fa384410b828d21322d0c4d1817c851b465433e8039080606e49cb427d86da0022126c98308220e2210bce111f22015450c909904c605f4102c27d210905560548009015a05540e18055263a13040c341978da206fa0c3c9610859055605481d5001202b41088155285e01140c381230fe6542a0c3c613035606fc0ae89670181055605481d5001202b41088197030e047c6e68155035655ac06041558012048c98e842d03d20daa091c12302a9061e0cb8217015207541088f911d0a4254102886f10a238447c880ad0fe6061c0de94490b7e03020c3d09f212a00c479f911f030e0f740ab4217815207540048a25077601043f981bf2a86447c0d5827903ba2e3a0cbc0a903aa00240cb80d50b0e1bbc10b421b9aee425a10bc009032e03542c382170b0a150c39b4217801219e433e89fb088a0dac84b41d583460bba0cbc181024b049408f8ea8815304a4096819701aa087405491a11135065e096812903aa161c377819683ab04b40d7c6f9032f009c0469482830b425c84c8553212903ce07980e482ef06bc02181b1042d05ae3c0877b2131057e757912f0ab245020a3c58701520352087caed03c209ca07ac0bf018a252c09580f5112206ac013851d037e2f844da868c8203164c39e40f3a3f64bf2060c68d0d2502e60eb81fc801303cc05c8009028e03043fb4009821e00240d881bf028e1fec174848b028a06ec061804109aa25cc0808f471891051e08780c3001206c40a389f526be02e40af80c1902200241ac81b1037e05340608337066228e42f892a682bf051c00481b109ba121a0a3c009036206fc1f784d7001206c40df83ef021e4ab417487f91022002426a80b906b206c40df814d05ba28e419885f1083d043e00481b1037e0104087814700f226fc1f784d32915051e00481b1037e043c4ea804108722be42f7410f8ff6002401081b1037e0104a4189f71a161bec03c83b680670bcc57c8688801300cc00482a301e6043c0a382e705c6527c0a78a39070e03541fa89a710222e8a0a3c009054610d405c80f300120a8c0878d07028e065c247886106b200cc0f08a4f2a6603540a7c1bf22ca25bc3644147821e341c0798336821f002415180f3021e0c7419b410f81e6043c03480b900120a8c0b08a39029a03cc1738095254d043e05c80090546058451c87c101e6065c247810f035606d4304807d2276389c0a1cd5118b1043e0798197091e218405c80090546058451c814d06b2078495385f1149d02de42982c31aa21fea019c0f300120a8c0b9806901720d6401994b1049900ce00482a30372057c06580f302e605dc03481470066065c0a7848f1e463d3419887f3021d00ce00482a3008606e2004c0f3032e0bdc0d580b703aa050c00480330d26010c42c859900fa18241464143874a02da019c1d5030a05e4019818501e6079c0a1403386ae05ac0c280b901e60b7c0a181d505ee01f445d84770796150405b85d5089625ac544821b00660a142888586806703cc05c81850286112c0cb80332109086e1438275210e200c53b416b830a02e4079814303aa0bdc03e88bb016e112c18489fb067a0be40b5821b03ce3fcc2b6835286af0bdc0d5819701e602dc0ea80090d260a342b0860886a703cc18481d501722a2455493c914cd0a3607981d5017206140a1844b06b605e487a4009870a002447d83cb0c1a38742398e2683ab02dc17b81ab01e6065c271817f0f124b6c4a38935194a0e141e58354816f06140798143032e00cc07982df06ae02dc03c8353051a0bdc05c81850286112c408867103aa1fec3dd80c3019621641af84770a1210cc4698aa512c62aa21afc1ab09c61e2496d89670c32251a0eac357016e01e417740b785ee0d5c0ea82f306b60d7c271818501e60b7c0a180b709d10d7e07982df0fe60bdc0d5818502861fb4aa18a39285e3d5c53a847702fe251c96d428d83aa0bdc0d580f3032e01f4304828d05e611343ad8c590012389c1aa847309c623ec70e428d81e6182403e835703aa0bdc0d581c1017206140a1844b00f20c24122835b20a23efc87a857b051a09dc89a8ea9202a20ac385889d10d23bf44c391391c4e51d21adc0f3030a050c0cb8033891e00ca17cc18501e60be40a143578a2e0bda1aac0091c6611c471341d585ee06ac1aa88bb09ca02f40ea86930ca220121aac35505ee06ac8aa8c6511621fec6a8896886ab01e417042f7830a03cc07242df817206140a1844b032e0b7c24784e885bf218487f841702f1065e0cb82a305ee0b7c079c0f32631065e17b931d1566065c54f87a106a9065e17b931d156602e440b81e114920c7468394cf029a065a1aac1e114910be60f38a8885bf079c55942a9a91e035211bc14d1b6203520e3c54101a906a60b08677191229a20b5c1e7155105964f08916820f19e406a40f3820e03cc270816481e74c74151949d020e0b7c0b580f31e4a28f437b881d09421a840e3823706fe1e7417c82f703520aa492486d9096e185c3e487b5110e4c34209912b20c211cc874410781e6527498e82a3020e136c0ec8e02820f4c7415180b9089603cca4e881d020e292440a835f148613840bc8a45091e) (q (ReplayFast.packedGroup 6 0x1cc00091d912ee218c046401b8036011c039c6f9077d011e00d804702fa1bbc03986470c9e07cc052c58901a901ce00d804702fa1bec37780a50056001c14f8147025a02fc062807301aa17fc7a38aa10b1219f458984c702f101ce00d804702fa1bbc0a386fb014a00ac0f080070322037c0cf8183271a0b2403940df82fa1bbc37d94271162119c6e392af13fe24b2052c01b008e05f4051c6f71e49011e004804706d2425400d80a121323e4474289830042520c37b909f0146206c02082b51e7d028e00480ad13d1028637783be808f16a400dc01b001227a400d8a310036002456a811f00362be417980470162079c0044047808e006c1798a01014203540c88ad51fea0e240588af91312002406a806d1f223cfc05283dd07aa087c05140a59e7e01447c8802f05e60004417886910de08e44288157281a054c88f907d027e1bc43da8979213a1c349f2822505ea0c5c1f391c926d5028656a8ff500a20e240008f910dce006c1798a01212a02c42a5881b00824d4c79f87590141028e3788f91078a47e483e40a1805e14a446c88e111c621c44218a8f040d011e00d806b0011006e050801b008e24cc47381468143006c00080bf012e476406f848501421d3c28e8891011902866a489dd0391011e06a8ad503a2011c2ad8d330ab902363ac806480371db400d80010eb228f4032c0a1011a043a00dc20d000e029403287330cfa04b406280bf00361fa436a80a3037a07ec8ed803280cb0834052867d03c2031405f801b0daa1fec051806510cd0296000818101aa0314447819105ae1fec41a80a4841b4c74015418190c622d43fd404795aa0004023818083e7373471285591c51079e4d9833513d105ce92480d482d70bd41d3400f801e0552001c00300b71c3c175400f8ef63abc80d84b9225d000e0f081e702e60b94178800102d6083474290991fea40a402886dd03e61c2c3a1927f1dd6200c02d90930d3a222c43b887d1b9e21049fb83a30006003c2368475106641f43d7920d1e7e22f42a59386841b07840f3817305e200040048793023e3aaa0f3c173001228c44f441e18272001c14c8027130236040be416b82d642743c9914083233a1410b90988307414c2ac904e82e70a6400340a181422dc2097c6d90ba50496120824703b607aa08dc6cb1009038e3278613285e160a06fc0df0f321dfc84e40dfa12e1e0489c40a595aa1574039c5591f7900f601e8f5c80d7049410d404783a20b5c2aa8fbc807b44ac30e9142800f20740388009000e078c05294f303d203945be8b0901ee105c22484e50612060a003c0710012029401e8001000e09ac023836d0196030c40e80e500e6105c2068182800f01c400480a5000e079406f806b06da3a140d180cb018601cc40e80e481bf048ca4e830c80e70c240398a6c8153111418681e31611029601e931d0ff601c400480070002527c052818711d202a2052c7fb1a0e11f45e68d5113da0c2420d4071807a0004003802701ea01c44088759014a037c5c583f710c6064446c865f18021fec3dd89f1129e255c8db88ad0c46248c0a6801a81bf029401e8001004e1d64408820f03c20bf2052c03d0002009c3ac800701ea01c498e881117fe083c6de407190221d640388aed041e2dca038c811011a02848ec80d512aa1cf41ba8eab03b201c45c540a1904e0bea046c6a10141001e01e8001000e009c07a808b011a1a843ac810f0143079c212408d8002038c04640478eb209ca003c039007a002405280df263a001c02380a100aa016497d8611030d011e98e800900720c243518187025e011c04380a18d920842023c0d50c1a0f2c3969134800f037c98e8009008e061c97d929902e606ac056851300aa1b4400384bf07fa0c3a023c27d041a037c01c811b0142142c023420d88ba0baa023c927263a070c5128047041a4bec88f83bc83871b24061819682374c74043923105d618341e5909681bf499c02c811b007a029406f824f1b85037e58d926700b2046c0e1803d014a00241758253049a093c06f4253a132046477f424d84d2095c7fa40dfa1ee42141299008814b093406f80a4849b00e439e80870d921fec0df92b5042306fc36880b10186068c17940a980120db410889e921321dec05489a32139084600481a306120bac1888329065605543bd8eaf03ab044c78141559d56044c77f40a98f263a1412c8ff4811b04dc09a8484807b02a4046803d13d200240aa86ef02fb009c077948282ab02a4046803d13d2002409e82111022260c06280bf004e03d40778451290605540be91e703a9085e2ac9094840b0354183830d04f219b41cd81912571075606a8429041e2e2c39f8b8f0a4644aa0bec811007a02a404689e9001204f41088983018a02fc07a802701de11440aa80d50eae1aac0be8863074210a42d0819106ce108a0bec0a9011a00f44f48009027a1aac4088211130603d41e04155a3b217fc7a38aa10b1219f41e0408d807a075409c8d5f035e051a01ec03d08ba0bba01ec211007a023493380a500b2046c30880df8afe160493a803901be1ab4072411ba4ea002401c80df0245023609b803d1022009c07a81af011a520c377811b02aa0d9c1d0415581ea04dc0c280d523b20f0208dc0f5004e04dc1b281852132035439491d9047900f6045931d01524bec1088009030e) (ReplayFast.packedGroup 6 0x17942ed82fa8317045c24a83050be20a9208bc16b1a5d025608880790222175404a92df00f902562ea818d0222068c04a80938a8200641df86ef0df2161c04985132876206a04ac5fb0bea1754088818b0032045c01d8513071e000c79c8095255a12446bc411795ee044426781170bde00e4287418d86460c948d8418b8a82068c0c58285050e144432687048317068c14282870b0d060e342860906460c94a8d41818bfa0352076c2b301d905ae2f88db882bf0a943b3823a82330fc408f81191c71056e0ad811f02263bca0adce4502323a420aac11f02263bd20a8c1e5055d051e53792ae8267079413841218cfa0352081c54702050406013800881db008417940ab91a219fc4978a7d1cbd008e15d8023101d01de85982d921660b547e940738362122a028ce7d05a60142038c58701aa2c7402882db16410146635915e808f011c2ad85531cb60b6c75e4047807a0b6c3bf8fe0807b3b342aa9162806f156c2a98ebd05a639ea018c58701aa39042ad85531c7d006e22387e52b15004625184b10501003e85785592169000e01880110036003c0238557028e04e40d1826f048a000c01b4031801e00be37d83be8023003c00886fb141d004600d8047001e155c0a3813900f20cbc17a813303da068c1378245000228a40088ea71cf239b475585190dca07d43a180ab0e164f4c43b8dcf11b6243c15687af08da13dc4db920d1d6239243ac852c8023006c00780470aae051c09c81a304de04cc03c82f503da00040f08a28801f011c00d800f00220cac01783a7028d00be195827b0615004600d800f03da004444f80310dfe04e401740318036003c0f68011113e143c02380011b8200c46d280510aaa2f7c47188430242002403b824500e100be00d800f03da227c287800906820602008c01b001e011c0a3813900f2004450786f70eee3c943044011808e051c00d816b001e07b4000850f0c2a369425c8dc0801f011c00d8011005e051c09c803d001e0c8c03c403d8036011c01781470272004418f94270d0a1fe2007c01b008e00bc0a38139002205ac03c8321001e16ac458400f8002006c02381470272003c00440379d8a03b2017c0110162011c00d803d03460914147827b005e3a9c72b8eaf1d3639b401b86ed00f20c8c71e93eb07a20f4c1dc8e491d623a5402086f107de48e40de817b02b500be00d803d0012004402380790646075403c8323001200bc0898ed6805f068c122828f04f601e417a8323001202c40898a6f005e3bec76e8ef91da21bb49f283d1284500f600d8139002201c41bd9427000200f4757877f1d5100f6008801b027201c41bd942700020914023803d00e61dfc894407380620004095813902220a3c13d877f202a3bf40288319020100f600d812b0272011c89791391e06013c038824506f60a3ca1390fb0eca0002008c0730142011c008912f1d5e01cc0cf801b028e45040af813904ca03541df81c90dee180c0a8914c802301cc0cf8047003600f47538e790dda1d1405081471d5604e41d38707034600644fe83bf05ea1bdc758815504ee0d1c19383291d363a949568e3d076a02ac74a84f707d200420aac03d00e6006c023819f0142051c1df86f71d6204e40d1824513fa0e9c75380370dda39b414d81551c7a4fac1e18a2d139d055600c801b008e3a9c1c78a25255a010472483c907663a5201ec073008e00f405081468203405487a93d7031a32ca038c071020200aa01ec073033e011c00d8139074e0284004801913fa0efc17a86f7007a44ac0aa8f59008228940898efa82ab44c40d1824518c221a4437823910a21a748098277068e43cc1d8818b21b500f6023819f00e6006c09c80a1034609141df86f703061d141d382f513fa00640178155029a00f406a81512286079c4e0886904721a7480e8277068e0f7c1c090fc83cf4d641d98a2f139d00f600d83bf2aaa1bdc09c80090142011c2a5806d0ab2183401e931d1a0e0a440ee8af082ab006c09c80090142079c06a85591eba0104512815483cf006c1df86f70272011c0e48f6300360284023813903923d743838519077e1b6c0d18245074e0bd401781f103ce3b441948f290d3a21dc43588db121e081c3df821483cf006c09c81e1822600220e4c019144202840208029144a02cc64886790b12193c2f741838012413c0c1905902a23cbc0208113144a3b8a0a8cadd18c101ce0cf804700360004287870305a2413c0e4905b03c204e4004868503020bd40d18245005e000416886e706520e3c6d2805109724f5c30a887702a221ac57d8207173a0f441dc90591e5e01cc81d41e180020b443bf905083931df4000419f8036395c7e2819f03c21bfc09c800903023dfc3a280471f7a067c00086e50392006c72b81e10dfe0d1413d8da50e1a14640fa824500a20e9c17a93d710ee243c3d7887d108221ec459828f15f604e40048031015a0e3c52b83ed1e1e152c03684f305fe11543de8fc70de21f34510860d0f8e1ff20f0c77f000107260cf80010ef618520cfc0471f7a395c00d80a1028e3f0409c85590012035431281130272288476b838f144a01044b780f727aa17f40724073a55a48e2023c875008a011c51289f7001201cc0c8c50f0303044c267415786f60b02023c04500e6011c0a9d25f021f1bf43fd404780e6011c9c987fa808f)))) (q (q (ReplayFast.packedGroup 6 0x8c00d813703a200dc0b38145125a0cec8d894e701aa17b4032403782ba2c5c3ba8a34803702c400580170ff627540de8af90d2602f42c780e10066053400c80f508424014abb808d0baa110406a801b0f96288a00cc0c5002e1fec005808b293e00640de89d50cce05640198af901d21a4c070813d017a16ec03f855100de0ccc99a401981624abc05b4017801602fc062802129061bbc37c801710a620b40d88019006e0354abb80bd154226b201bc0190016031400b80bf10a620b49578023027a000c01094830dee1fdc40881b10df21bbc36d85a901ea1d5c01d80430e4e1cac01b84ef014e0ccc14c8428808717547468f991dde2a5c86087ad2ac611041ec8941217e22b424f8ffb0666429c27781c50602536c111403b801616a401094830dde1be400c80c5002e02fc429882d255e008c09e80030dee1fdc40880f50eae0d9c16a8365006e1c9c1d08df101be360201bc5d5017e00dcab1851d08520e5c01440378a9603d411e939d0cce0e5c102402386724ddc0744019811604dc01094830dee02fc00b88530fee4abc41686f90dde16a407a800b006e008c00c80d5007600f42f6806528d249c201ecfd505aa42d201dc08b255e02fc00588ff028a24b419984d302f20a5a011c1372132001c89a878d11fe008c8a04037817e005c416885300320354393872b011604a409b92af017e03d411e86ad027610a432480bd11fe1744011c145067624b200cc0bf002e20b401080831a922f8442a40178042520c37b86f90dde27f42d480c501ea002c9c687f71022006409b808b089a1e7c01180d523b218bc04c808300ca001c36485f1002e2c1c2458a92804711349c68553030a2eec7ca40198b52002c01094830df21bbc0b7800301ea204400c80851466008c018c23d041e005c22340238b520214005898f018a02fc011851d162651248b286050eee03f2011ca33025a16a4005802129061bbc9c6898f0dee27f405f86911e8e11042dd81bf0bfe0d3433388012ae622fc011401b80ca27cc21d831316f207641454019810a16a4005802129061be4377816f271a263c05f80f50032006c0de80c10bfe0354393823c80372044001800b01ea4abc163838b0922006a00cc5a900160084a4186f90dde05bc001938d131e1bdc4fe80c5017e03d400c84c30882200c2ff8b132892515c15c807f03360d7427783ff1e9a0e3200cc0c5037204b40018019037e053c8d7869128dd0066005938d131e02fc07a81bd2892199c0ac80c10b7617fc03f8019078e0ae440081cb117e08bc011c4ed138500669568073081e45e200bc49309220492005c0310256002c00c80c50162008c15e831f160a0dec4de91c5002e1fec41a8139000600dc930851d162601c40338dc92725008e0188139001602c400b87fb106a00dc07a8019000607b4957879700e21bc4077809723b210ac0468e35004500c600580170032000c01b8009074a00c403c8323000a044c0784031801602c440d8041008a005c3fd87f9006247144de818328fa3542018cb290015005e0058019016222c400b8139028d006609a8390802f002c45880b1105a0c84496831f0e9a16340f68017001602c40a388b0802f06c40628b05255e05146fa8c58801700dc01d800b026a005c010839d02fa06bc37d8030802f002c09a803b006e1bfc01e8017008d002e005931d034600ec00c8021073a00bc0218039139a206c33c80e3015d010e010839d007600dc018818d043900c600180cd0b0e035473e82cf1641006601d80370dfe00f40238285002f067c06a893300a2000a005c01714420064512881b0d9202cc0d18009007600dc02186ff007a011c0fc8285033e002c49981130061010e010803b006e0efc37d85e7146e316200cca21001200ec01b8043008a010401c86ff037e00841ce80b500f203347078030802f068c01d80370032031c07386ff004227f41ce83bf00f2024c06686f901aa03ac51a80e5002e023ca4f8147000639f41d98337092a1002075c1ab03de1432073c019008628c46fa40c78eee01e2051c5a90ff500ee01d8139077e1be41d380a10346025430686090a82246c45d80e4812b028c1df403b812a21d409c809514421a0c01d8191001102563fc8811027200244c08af71442025406380e7099e044c287803910361b248c040e7a7aa0e3c07b40c7a63a1a841d38139001217f406a89cd0006143c0368113099e0e3c08284b509de084a04ac13913020e9c30688230a822bdc0d188bb0bde039448d828f1041011e832916905a644d201ec5570dfd00de04a80d5006e17e40044037812a175401b803d0e9a02fc4ec82c1148e0c7c19092af125a051442a80eb00ce1ab201ec03d006e025406a80470dde1be409a8003018e039c2aa8fd1059e4182073c0e70005031e57f8002808f05f401b403d8b5200de04a80d5008e031c499803d13ce04d401b40c781aa117c001850f0aaa156c30a8d33018d00f61438285006f000c01b844f007a15541699060808f260404a80d5026a02c40f680030ff64e4c02380ef8e7a14ec0ab40958baa02540048135021a03bc0c6410d8baa02540048135033e000c09580bf018a47643fc818b012e15048d885cd13b21a4428787fb037e04343cb8afb1286161a0cfc55711f90636a41839d1acd062e0c5818d092a05ae0b5837c831b) (q (ReplayFast.packedGroup 6 0x15404b40f382aa2a52078c5c1013d03be26e80b481d7515c05a40e987b2170a073d31d02450396122805881c717d42f485de81c30acc08d4077824219dc03b40df838e46fa06ec4d5016902f60ba80bc8107020c05a40d5a63a36da066c17502e206ea01ac03500e502fe25080b988e24ab405a40b7820e1ab205ac0cd000602fc05a80b70202527405c40bf816e079405f40d383ca0242066c0b70193078c017407180e2001c03940c586e6073205bc0b7018a4c7405a40c5818a02da063c07f0981031601781e904ba00bc0f4825f0d420f84a67829300d217cc3458915236e341c0a6890b04cd02de05b86a104b652745aa8ae707f62d3a05bc0b704b503060f4802e817f02440ed81fc817b00dc32d40b7816e00ba05dc1610cee06a4796830f135102de0f480b59b06094401780bb04a200bc05e80b51a7e1f4c1288d15084e01a4a6780b6816b474c05a8be2816f341c05b8d7e817b07745f140bb83c62d4a05bcd79029a4dfa05ac02f03ba0942059c07f0da102c60e385d0815f01cca60806e814f071c2e640a382221f3a050c1111e0d0276088809c813f044430440998222042204bc11102150166088830880130164004409586ee0022049c6010011024607a8008811f1a5c2ec405d80ba341a046c4e51199022e2578996811309fc1874087800625c2042c36f0861020e00184d880ff000c061407d80061d7203cc54b0a6501de2a5853880eb152c29a40738b160352038c58301a901be2c280d480cf14c406a40658ae6035202dc57501a901662ff80d480af15a406a40518ace0352026c56501a9012e39880d4808f14bc06a40438af2035201fc57101a900f604380d48077024406a40398cea035201bc54501a900d62a180d4806701a41e6403190c60022017c0030201009e00189050ff1009606a91d90011008e04f80231cc609547da4023849225ea007c7bb1e49002e007800325fa012c4938189126619d400583ab1645002e4998565001e000c005817925fa1f6c006894880371a440df40198ff6005e3cb81be801f002c97e89330cea1c0421e8003001e01d42b380a3124e1f2439886a70cf625c417280170cb6006434887ff0ea90066499800f0146249c13a873100064bf43e486a70e0219ec4b882e50016016c03a8567002e19d421e865b003247042cb801b0692008c3ed83ae8047000c172841907022074011845300f9008e20c900b208a43441f9910080374bf449986750ace10f4400865a803306c44008488802f10f4057804b10b2114c079400f801e1fdc49992fd0006003c4b8867500b6001c3cb8927053a08cc534400fa5fa24cc33a80a30f2e249c00783ab14d1003e003805b0146249c14e92fd0f2e1c0402589330016159400786751292018c534400f853a1c6c58b87f30b361c6c32c80030ffe20043ed8381001e0adc01a400f8fb6196400f805f045652440e9892d06ba441c881877b2209002e97e850b1265001e003803f0006223c043800b02b21072005c007007e223c043875e800f001c01f8153000e4ea401f80030c26002c00786fd2546189c1f580172ac24a24127840700b247ec034910f163e0dc4170801912e2446c9b187170f2900664009316802f000c0448b22801f001c3fd400b8006009a003c8d50ad215d401f800302821d6c00393a900161fcc3cb8b17258e01a40078017070226947dc8f5507ae009200bd2c700d219d43098003104a0f9400b80990816101c4d291131f723d541eb816b022d005e96380e4801f1fcc96380030eb62c5c33a8613049e05e404c83e501c9002e005800302f220944a480c302f5002e33a86330c26002c0078009002e275c06487b6802f000c1c0801706de0064177908a803317d42044017800608fc18185f5221a3ebc87a91110dbe1ca42e1400f81061ee2005c003104a19d430980570015001e00182f1000d002e0018b22800f24cc3fd892701121e5c97e867514d1000e0058003000e0e42005c00f00160062007c003000e1f540018739000e000c01c8a210d9206fc00583b68007000c40e87f9012a000e00b800b00d2000c02684390fed000e00b80070016000c00d83bf0dde1be40119427001e18247d4864b19c1008e1df86f90dde05bc3068fa90cfa5254072401b8006005c0058af905e6069400b800b05e602c457c80030ff6001c05d801b28ae282400784411f52192c6df401b95f20bcc05d869f09b608244964003802e001c00580030142006a001c00300122be41798ad502da26f4a2480e10292047c0d58b3d066e0f5c4c5401b802e000c003800b0fe622c44c785ef14421fc44fe83bf008a05bc30686091f5219f407281ab11762e5496d811d0486360446b87e70505005e00180070012002c1d28a31005e037408f811301a5003e2c380d50006003c01e80170aaa3a3416a8e5e802f2b44858400f8b0e035400180170036156c561800e80372b3400140178aa615640024007802e002c003801993020bca003c0170ff2204407a801900364abc00380030046476401840238016001c00b801b037e05dc56a92af000625b436686c701aa4b9403b85590e6a1572003c01b255e25b436686c7037e06b400b87fb0ff2002c09b885710be48c4003943301aa4b940e880770aa6157200dc019018a03d400b87fb001606f44ea803315f21a4c0708753017a) (ReplayFast.packedGroup 6 0x6c00c80950022002c0158023000a00d40898edf1db23c347858ee50496195a01ac2e10031008e0118019012a00442fc85f50bd217ec0588db680570bbc00c40238022539c00881310036006401182e106a1008e00c8373012a039c011801900560dcc04a80110016011c76c80431faa1ca411480d70595008e00c83210056006c1b982f50022002c01a80471fb23b647ba8f850e1a014c1ca888524b2089c1f3842f00463eba021c2c50086383a023c02b003600641b980950022011c1628043000a092c7078ede808f002c008801b005600fe003865c806b006404a837301cd00ae00c802b0129006e00c83290022025400d85f90162038c015c5f9003b004405b401b80320bbc18f83270022006c05a80290de6004400c8327063e0bbc00d80b500520dcc00e873680532b64710847120ce41943bd9068803b1c6c407401b80320c7c19392ac80330114008801d0fea006c00c80290e3a001c4dc40298016001c46b4023a63a073200cc011003a006c1228019001603b401188d70e1200ac01a81cd00ee064c16680290cb500d6005802300220064076867b0c2e002c00e801b0e12235c00887f5003250bc17485c9069200e402b83428057006418787d70cf5008e008801d0fea006c1228019001603b433d80230caa1f5c9fc89b88047002c008801b003a0064076867b048a008a014c5c900ad008e30b87f5101e0ccc01487c91242550c314942a803b006c122801100321cdc02280110032497c30993a90036091400587150e22248431d81cd081a0c6c011878d0a99006e00d801d069e0d24008801901c100760088019003a030c0158045021a00e44a580ff1645007600e802b80220064aad401d8022006400e810d275200e43fa82e928022c8a00ec01b003a0404015931d030d00ae00d801d0246040200ec6130022006400580ed05320a5408680390096014458b950b068605e200dc0450186006c00880190202497c00e87c702c208ac091401d8022006492f810d007200741158a68803b004400c925f0202006c8fd81868037004400c800b01da02440d5802b2532006c00e867b0e2a08b4022810d013a497c01c80348057030c19f80451295006e06181ab0fda0114484893f0f6a146a00cc6f90de61fd2008c079002200fc64240179aba1452008c01b0202005c00880a9299e061a008c01700f2184c026805b007e00ac0088179001a1f6c32d401180f2005c080805b0016019404f829b00ce011c309804d007e004434881ad037a1b2454e890900c6196c3d9812e8023004400c402b82c20d8c05d40178022043caad401180f200ac0088017285e06ac026803f0c26019c3f98c650c6616643f6880107f1005e03c802b0df2006c080805b0016556c1778613002e1e5ca2485bf023227a40ad86eb07b252d4074401780221be43f98908802350bc177807900ce00ac008801b020201a4032805b00160ba400b85bf01e2012454e81ad18c9012614c8085206e430c7498f9f2002432c538882a8057027c080401780d203ca008c011008a50b40a9401180220b8403c8065001600fc02d81010036004415982b100ce00ac04f804901fa0a6400b404980f2040404f803f00220acc158802b009a0cd42e98691037e0ba41cf402b8882027c3ba80aa8023040403c806500b6002c008809f0b7a00ac1b98397005201143098b1280570044080809f0eea1dbc2de8079007e02ac00d800b020200440788029065e030c022814b030d00a6a1782f28023006c080801106e600a40668186805301e402681010022027c2e9869100360dcc014955b002f005c08440298df2043a008c0110696002c02282f3285e1be4076807900ca016c01f80c300560e5c11686c900521f1c33d86330f6a5324202402b80160bcca17801b0202042400582f3020201a403c805b0fe603ca008c00b020201e401f805b05e650bc032801100560cfc14c8b23003603fc0c3402b815a0bcc034834900be1f1c31987f3215a45643c3915a8023002c03c803f0942012402c801105e60d341a480c3285e017c3e386330fe600aa008c3730036128402c8101255a02d405c80cd0022248408a40b980b2040404f8079009a174c34882ef003102ae58b8c65037a18ca024c04900b304043bb809e809302fc25080690092040404f8373003612840228187019a1162024c00b00f2019401f82f3069a0d24061942f00be1f1c31987f3206e41e43c390708037040403c806500b6002c12280ab11ae0c4402c801b064a0cbc07280b90cd5006e03c806500b6002c05588d7048a040402c83110092006c191832d0cd603942388103a55e02d2072c9991c9e27247c3401b80f20404024804d00350336082809e815702ac03c804d0202039419583290092006e04f801b0ba502ae03c806500b6002c088800b00f200fc02d804d00ca012405580cd033902ae0558379048a0732024c0490f2e0bbc3fd404982060124122807900ca013402d803f001602ac8c28379039904461cc8e151bd209946e5410382c241da024c24500f2019402d800b11ae09b41cf810100b2012403c805b285a027c0b0815d01860734014817b020501e603c810081fb1a440d680fc8213542c05440798142042437c85c900f219cc7964087810e1dc4013410d808a1722085c04500e90426022810f0b9103d637e85c880ab))) (q (ReplayFast.packedGroup 6 0xfc87a4007800e4c7403d8bc9273a3014601809f006a0156029866100aa01dc02b805907b6187a03dc021005d008e011802e800b021400240598bba016203cc18f000901de0d3805880e3023c02c406d81160012033c43700090186572800480bf05a402c405b92b6016202bd33b00b10156291805880a71a6402c40518d2e0162026c36f000901262518004808b176c02c40438bea0162020c1e3000900fe2478004807310fc002402b902a0012006c02f001a00ac01c800500b200ac006802f035600fc07d80030196341c0a682a903d2078c0348b3b00ba2de45be843f26fe1f4c8cd8b46807f06ac0df800d014e16640404039816e008a015c00d038e0484015806f006b00ec01e8003038500c636481968057003409081c7254251dc038400d800a00ac017800d063a4c74a5a402b800a0164017800d263a01a401481b508fe07a460285631811003601780290056527402c8005005e00a401581ab000617d403f81bf03d2078c04280411156294402e8075020a05145bc8b2b0a46003489482e1091e00fa015c023000a078c02c800515ea2b8c40a856323f62bc2014c02f03ba0012011c00503d207740f18af2804307a4002400f8c3206ea006c0590a4601642f6810102160d8405090ae800b00140e0800f001a28f4029400d80060034002400f8006001408081df00b2000c0808757004217b400780050382014c792881d0f764b041f181d7052100860018005001a00140e0804d0552014a007c003263a0014028800d83be0402002c04d001e001411481b7012206d4099400580b2003c034804d0042014c34b85f10d52000c4898917114a247c0148023039e07ac1c192cd0402184c00287db109e07dc01587bb12ba0032015c0590be21a5c3548919127a000c3fd875700561c9c2a781008057184c006c1c70072003432d40058006080c8c78f3b27061eec01c802b11721ddc0024023801e01a4010800300a601340f58023040600d410080312a1605849ce81630f921f2c3e2805f01ea1b6406f403580b2003c010806900a607ac01182030be2158c03c8237254d00a602c800f00d2008402985f100ce040ca4f814d00a9008e02c85f10d2e1aa448b891f00b500860d5804d005200840df8059036a000c04885f503561fb41f780ef0082030c528894b0c322c340bc8381011a43d486884732089008601480030ff6008c010804d036a000c1788179008a0902010c0590006013401087fb00461d5c01481b5117602442fa81ab00d219c4069823b03664e8c1b087d324061c9c0e381bf0fda200c532804d036a000c02082f114a205e4024824680470ba4011402980b202442fa802901b9008602c88bb012217d40d58069006a1fe4010807d0fee009c3b8820b16321a4c02185bd21d5003e02b881107c60134007949d0451003e408817300c201dc036800f293a080203bd31d293a073a007c0590e4e17b400784ac80c3024c358405780b24c74a4e8229039e015c339810700c2003c0b4405780b24c740268229039e3c9440e81950f760604043816900c10136001804d190a487408380a30201015610092a703d50136017805900d20134001805303560a940db809f01ee01fc0df84e5019608ec0af894b06c231e44fc80d900aa01ec3ab87210ff61e5c0cc404d813e01a403b804d00b217d40f281ab0d2e000c03f81bf01961fb4272805704e208d435492f701b5015e02c94cf25f6033c02a809700ae00dc054405b9256280ca868200809b016434b85f500b601a4026841503be08a4354949f122e080448f892b03d501de03b81df055501de02c85f500d21a5c16586a9122e247c02d82a702a20c74a67892b057d016e02d807700a20704033407780b6474c111806780060134080405b80b2016c04d80770bb6527c03380950f4201e6034822304520a040f5868b0e52110c0b2407780b6026ca4f809500f201da04dc7a1055502563d0820080f3016429f85910bda1a6433085230c8a168a03bc0590122088c11482ab0432080202dc05b00a101ce03980110149018602c8289062a080202cc02f00ee527402c8061012a09ca03bc05900ee0186030949f11b1018602c931d05f617ec034868b122a46dc03c8059263a0bec683831d029a242c17e405980b2026c034809d03d2078c5b8800300fe032c0da94cf25f6341c04f80d502b21b4407c851300c233dc0548c791b7902a609080ae813b024402c409ba93a016602c80c117fe4c740648aec812b079417d4033863a00ca042c1dd03c614845e4407983be0c0203bc27303ae0c0202fc0a10022017a033c12101360882032c7f9004e1d5c3b087a880c72cac45d84e5013e42940629100805305fc0d592db0f12138c4a3802901e20d5202fc0390c6101760ae8a5080b7077c017405983ba00ba02bcb491b75014e111805180d20bec09381b6809b077c0f281ce8097017405a404988da0ea2023c8f701690116236845a808711b4443403f891602d201ac8a1016900ae236835c805311b449a4023a92a02d200ec2dd0169006e6e980b4803306c405a4005800a0114008801923f601d200cc01d000b00640028095003617d42fd80e305f604140ee8bfe803700640028323065a004417680b500361be437980288037004400c8095000a0cb407b8373030e006c005880f0fb21cdc01f4005800e) (q (ReplayFast.packedGroup 4 0x2de402e8179013e00d4002400b804200040368b3a8013024401080030122020c17a91d3009a010c0008b4700922df49d18062800300a4000400780120032000c0030202000c03d931d00d2010c0038001002a007c0ba800f002e048401b80730e42002c008809f273a06d46028bc918121e94009400b82424c74057806f2a160584005803304c207fa00bc003001e001c021931d0142005c00681ab299e0c7401f806b1c4e0bbc0a187fa801f000400a800f0096005e98e80a1001a000400a807b1792300c23f8c0500ea0152007c001003e0054003804300f64c740908037001e02a4037950b02c200740058033253e07fa007c003000200dc003812100e61c8403d931d00d2004404f939d036a30145e4800f029a3024009c0530cc600e43e08899114d003e0018011273a4c7404f8037024201cc00c81750342003c1b1804711d20ba43fd400f800600dc0908073002a05d40d08189002e000c01b812100e602f407580890b7e228a000c0b3020602cc98e807b018e2f24003803f000202840074001800601fc4d889af009a010c0068231212e3d6c6018099005a3bf40dd82e105de013c06880d9027e4144000801311124fda007c00302420f3c003c00725f62654683400780064c74003800d014200f401d86c9001e1a4c2cc8030806b) (ReplayFast.packedGroup 3 0x1008200ba000c005103a000c0008022800b001c014800100062bbc0228af5000a009c3fb87610f760024579800b126e24ec47a891f00b618e431f80670fd5002e00080290006009c3b087f90eae2bd400280650f46013401240098fee1eec00080290006009c3b087f90eae011457a800500a21aa4038891900c224f4150807915c1001e014800300022bd400287f70f76021c578805f0552001c0108af2800b000c000802900562bd2001c003293a01a2001d49d000601fc06588590036000c8e98091004200045be93a3035606fc0658b4700122cac03f80430016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40772 : (runProg 6 (evenMask 217) (s40772,get4 s40772 0) p40772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3244 127),Z7511,(R u1 Z3 1)⟩,⟨Z904,(R Z4560 u102 102),Z904,Z904⟩,⟨Z1389,(R (R Z5289 u102 102) u124 124),Z1389,Z1389⟩,⟨Z2084,Z6418,Z2084,Z2084⟩⟩,⟨⟨Z173,Z3517,Z7638,Z173⟩,⟨Z1025,Z4816,Z1025,Z1025⟩,⟨Z1506,(R Z5437 u90 90),Z1506,Z1506⟩,⟨(R u45 Z2297 45),Z6814,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z344,Z3707,Z7742,Z344⟩,⟨Z1154,Z4942,Z1154,Z1154⟩,⟨(R u16 Z1641 16),(R Z5578 u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2558 113),(R Z7141 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4072 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1239,Z5194,Z1239,Z1239⟩,⟨Z1883,(R Z5740 u124 124),Z1883,Z1883⟩,⟨(R u56 Z2844 56),Z7415,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3300 127),Z7541,(R u65 Z27 65)⟩,⟨Z958,(R Z4700 u124 124),Z958,Z958⟩,⟨Z1411,(R Z5327 u90 90),Z1411,Z1411⟩,⟨Z2177,Z6566,Z2177,Z2177⟩⟩,⟨⟨Z190,Z3564,(R Z7659 u94 94),Z190⟩,⟨Z1042,Z4839,Z1042,Z1042⟩,⟨Z1572,Z5467,Z1572,Z1572⟩,⟨Z2435,Z6843,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z371 16),Z3767,(R Z7770 u94 94),(R u16 Z371 16)⟩,⟨Z1176,(R Z4963 u124 124),Z1176,Z1176⟩,⟨Z1731,(R (R Z5614 u90 90) u124 124),Z1731,Z1731⟩,⟨Z2628,Z7200,Z2628,Z2628⟩⟩,⟨⟨Z615,Z4208,Z615,Z615⟩,⟨Z1279,(R Z5214 u102 102),Z1279,Z1279⟩,⟨Z1964,(R Z5780 u124 124),Z1964,Z1964⟩,⟨(R u56 Z2860 56),Z7434,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3357,(R Z7588 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z986 u81 81),Z4769,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1427,Z5364,Z1427,Z1427⟩,⟨(R u43 Z2223 43),Z6742,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u70 Z276 70),Z3606,Z7680,(R u70 Z276 70)⟩,⟨(R Z1091 u81 81),(R Z4865 u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1600,(R Z5496 u124 124),Z1600,Z1600⟩,⟨(R u49 Z2499 49),Z6868,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R Z7788 u94 94),(R u1 Z414 1)⟩,⟨Z1192,Z4993,Z1192,Z1192⟩,⟨(R u107 Z1815 107),(R Z5660 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,Z7234,Z2681,Z2681⟩⟩,⟨⟨Z724,(R Z4304 u124 124),Z724,Z724⟩,⟨Z1313,(R Z5238 u90 90),Z1313,Z1313⟩,⟨Z2032,(R Z5840 u124 124),Z2032,Z2032⟩,⟨Z2962,(R Z7456 u94 94),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,Z7613,(R u65 Z127 65)⟩,⟨Z1003,Z4789,Z1003,Z1003⟩,⟨(R Z1460 u90 90),(R Z5400 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2244 43),Z6789,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z324,Z3639,(R Z7702 u94 94),Z324⟩,⟨(R u70 Z1124 70),Z4923,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u127 Z1616 127),Z5532,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2525 49),Z7095,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3881,Z7822,(R u78 Z498 78)⟩,⟨(R u56 Z1211 56),(R Z5018 u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1862,(R Z5699 u124 124),Z1862,Z1862⟩,⟨Z2787,(R Z7262 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z787 16),(R Z4436 u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1330,Z5262,Z1330,Z1330⟩,⟨(R u56 Z2055 56),Z6190,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3065,Z7480,Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7522 u94 94),(R u1 Z9 1)⟩,⟨Z908,Z4572,Z908,Z908⟩,⟨Z1393,(R Z5304 u124 124),Z1393,Z1393⟩,⟨(R (R Z2099 u102 102) u120 120),Z6434,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩⟩,⟨⟨Z177,Z3524,Z7645,Z177⟩,⟨Z1030,Z4821,Z1030,Z1030⟩,⟨(R (R Z1516 u94 94) u125 125),Z5444,(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u45 Z2309 45),Z6822,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z348,Z3715,Z7748,Z348⟩,⟨Z1159,Z4947,Z1159,Z1159⟩,⟨Z1647,(R (R Z5590 u90 90) u102 102),Z1647,Z1647⟩,⟨(R u49 Z2578 49),Z7158,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z577 16),Z4087,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1250 u120 120),Z5199,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1887,Z5755,Z1887,Z1887⟩,⟨(R u56 Z2848 56),Z7419,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3320,(R Z7569 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z967,Z4737,Z967,Z967⟩,⟨Z1415,(R Z5337 u124 124),Z1415,Z1415⟩,⟨Z2196,(R Z6582 u94 94),Z2196,Z2196⟩⟩,⟨⟨Z194,Z3575,Z7663,Z194⟩,⟨Z1065,Z4844,Z1065,Z1065⟩,⟨Z1577,Z5474,Z1577,Z1577⟩,⟨Z2456,(R Z6850 u94 94),Z2456,Z2456⟩⟩,⟨⟨(R u70 Z380 70),Z3793,(R Z7776 u94 94),(R u70 Z380 70)⟩,⟨Z1180,(R Z4971 u102 102),Z1180,Z1180⟩,⟨Z1754,(R (R Z5626 u90 90) u102 102),Z1754,Z1754⟩,⟨(R u56 Z2646 56),(R Z7206 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4224 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1296,(R Z5219 u124 124),Z1296,Z1296⟩,⟨(R Z1968 u6 6),(R (R Z5793 u102 102) u124 124),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u56 Z2864 56),Z7443,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,Z7593,(R u65 Z70 65)⟩,⟨Z991,Z4773,Z991,Z991⟩,⟨Z1431,(R Z5370 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2228 107),(R Z6755 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3613,Z7684,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1096,Z4871,Z1096,Z1096⟩,⟨Z1604,(R Z5511 u90 90),Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7792 u94 94),(R u65 Z449 65)⟩,⟨Z1196,(R Z4999 u124 124),Z1196,Z1196⟩,⟨(R u107 Z1830 107),Z5666,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),Z7241,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z764,Z4352,Z764,Z764⟩,⟨Z1317,(R Z5242 u90 90),Z1317,Z1317⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨(R u126 Z2978 126),(R Z7460 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7620,Z141⟩,⟨Z1007,(R Z4796 u124 124),Z1007,Z1007⟩,⟨(R Z1464 u124 124),(R Z5418 u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2248 43),Z6794,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z329,Z3654,Z7713,Z329⟩,⟨(R u70 Z1131 70),Z4927,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1625,Z5544,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z7106,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z512,Z3988,Z7833,Z512⟩,⟨(R u56 Z1217 56),Z5024,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1867,Z5711,Z1867,Z1867⟩,⟨(R Z2813 u63 63),Z7286,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4452 u90 90),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1361,(R Z5269 u102 102),Z1361,Z1361⟩,⟨(R u56 Z2059 56),Z6302,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3074,Z7489,Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,(R Z7531 u94 94),(R u1 Z16 1)⟩,⟨(R (R Z931 u81 81) u90 90),Z4600,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1400,Z5316,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6458 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z182,Z3543,Z7649,Z182⟩,⟨Z1034,(R Z4828 u90 90),Z1034,Z1034⟩,⟨Z1521,(R Z5451 u124 124),Z1521,Z1521⟩,⟨(R u109 Z2326 109),Z6827,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z353,Z3756,Z7757,Z353⟩,⟨Z1163,Z4954,Z1163,Z1163⟩,⟨Z1669,(R Z5598 u90 90),Z1669,Z1669⟩,⟨(R u113 Z2603 113),Z7189,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z594,Z4101,Z594,Z594⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨(R u45 Z1892 45),(R Z5762 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2852 56),(R Z7425 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,Z7573,(R u1 Z39 1)⟩,⟨Z971,Z4741,Z971,Z971⟩,⟨Z1419,(R Z5343 u90 90),Z1419,Z1419⟩,⟨(R Z2203 u110 110),(R Z6598 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3582,Z7668,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1071,Z4853,Z1071,Z1071⟩,⟨Z1584,(R Z5481 u102 102),Z1584,Z1584⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z6854 u94 94),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z386,Z3800,(R Z7780 u94 94),Z386⟩,⟨Z1184,(R Z4981 u90 90),Z1184,Z1184⟩,⟨Z1772,(R (R Z5635 u90 90) u124 124),Z1772,Z1772⟩,⟨Z2664,Z7220,Z2664,Z2664⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4235,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5225,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2015,(R Z5804 u124 124),Z2015,Z2015⟩,⟨(R u49 Z2902 49),Z7448,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z7599 u94 94),(R u1 Z91 1)⟩,⟨Z995,Z4778,Z995,Z995⟩,⟨Z1435,Z5376,Z1435,Z1435⟩,⟨(R u107 Z2233 107),Z6781,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z304,Z3617,Z7691,Z304⟩,⟨Z1102,(R Z4878 u102 102),Z1102,Z1102⟩,⟨(R u127 Z1608 127),(R Z5515 u90 90),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2513 113),(R Z7044 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3860,(R Z7796 u94 94),Z475⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨Z1847,(R Z5677 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7248 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4384,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨(R Z2047 u111 111),Z6006,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3002 43),Z7469,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z7626,Z161⟩,⟨Z1017,Z4802,Z1017,Z1017⟩,⟨Z1468,(R Z5423 u102 102),Z1468,Z1468⟩,⟨(R u43 Z2252 43),Z6800,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z333,Z3674,(R Z7733 u94 94),Z333⟩,⟨(R u70 Z1140 70),Z4931,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1630,Z5552,Z1630,Z1630⟩,⟨(R u113 Z2550 113),Z7114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4012,Z7839,(R u107 Z542 107)⟩,⟨Z1222,(R Z5031 u102 102),Z1222,Z1222⟩,⟨Z1874,Z5719,Z1874,Z1874⟩,⟨(R u127 Z2830 127),(R Z7402 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4484 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1369,(R Z5274 u124 124),Z1369,Z1369⟩,⟨(R u56 Z2063 56),Z6330,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3078,Z7501,Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3284 56),(R Z7535 u94 94),(R u65 Z21 65)⟩,⟨Z936,(R Z4632 u102 102),Z936,Z936⟩,⟨Z1407,Z5320,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6486,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z186,Z3553,(R Z7655 u94 94),Z186⟩,⟨Z1038,(R Z4832 u90 90),Z1038,Z1038⟩,⟨(R Z1541 u62 62),(R Z5461 u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2334 45),Z6837,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3761,Z7764,(R u16 Z361 16)⟩,⟨Z1167,(R Z4958 u102 102),Z1167,Z1167⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5609 u90 90) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7193 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z611,Z4192,Z611,Z611⟩,⟨Z1267,Z5210,Z1267,Z1267⟩,⟨(R u109 Z1931 109),Z5769,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2856 56),Z7429,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,Z7578,(R u70 (R u65 Z62 65) 70)⟩,⟨Z982,Z4745,Z982,Z982⟩,⟨Z1423,Z5354,Z1423,Z1423⟩,⟨(R u43 Z2212 43),Z6733,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3598,Z7675,(R u65 Z233 65)⟩,⟨Z1082,(R Z4860 u102 102),Z1082,Z1082⟩,⟨(R Z1594 u63 63),Z5488,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2492 49),Z6863,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u70 Z395 70),Z3827,(R Z7784 u94 94),(R u70 Z395 70)⟩,⟨Z1188,(R Z4985 u90 90),Z1188,Z1188⟩,⟨Z1781,Z5653,Z1781,Z1781⟩,⟨(R Z2677 u120 120),Z7225,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4276,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1309,(R Z5232 u124 124),Z1309,Z1309⟩,⟨Z2021,(R Z5823 u102 102),Z2021,Z2021⟩,⟨(R Z2942 u125 125),Z7452,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R Z7603 u94 94),(R u65 Z117 65)⟩,⟨Z999,Z4785,Z999,Z999⟩,⟨Z1444,Z5385,Z1444,Z1444⟩,⟨(R u107 Z2240 107),Z6785,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z310,Z3632,(R Z7697 u94 94),Z310⟩,⟨Z1110,(R Z4891 u124 124),Z1110,Z1110⟩,⟨Z1612,Z5522,Z1612,Z1612⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7076,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3864,Z7811,(R u78 Z486 78)⟩,⟨Z1207,(R Z5013 u102 102),Z1207,Z1207⟩,⟨Z1853,Z5687,Z1853,Z1853⟩,⟨(R u56 Z2750 56),(R Z7258 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4404,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1325,(R Z5255 u124 124),Z1325,Z1325⟩,⟨Z2051,(R Z6134 u94 94),Z2051,Z2051⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7476,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3501,Z7631,Z165⟩,⟨Z1021,(R Z4810 u124 124),Z1021,Z1021⟩,⟨Z1488,(R Z5428 u124 124),Z1488,Z1488⟩,⟨(R u107 Z2273 107),(R Z6809 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z340,Z3683,(R Z7737 u94 94),Z340⟩,⟨Z1150,Z4938,Z1150,Z1150⟩,⟨(R u16 Z1637 16),(R (R Z5563 u102 102) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2554 113),(R Z7128 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4040 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1232,Z5042,Z1232,Z1232⟩,⟨Z1879,(R Z5727 u102 102),Z1879,Z1879⟩,⟨(R Z2836 u120 120),Z7408,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z883,Z4516,Z883,Z883⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,⟨(R u56 Z2068 56),Z6402,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7506,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3246 127),Z7512,(R u1 Z4 1)⟩,⟨Z905,Z4563,Z905,Z905⟩,⟨Z1390,Z5293,Z1390,Z1390⟩,⟨Z2093,Z6422,Z2093,Z2093⟩⟩,⟨⟨Z174,Z3519,Z7642,Z174⟩,⟨Z1026,Z4817,Z1026,Z1026⟩,⟨Z1509,(R Z5438 u90 90),Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z6819,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z345,Z3708,Z7743,Z345⟩,⟨Z1155,Z4943,Z1155,Z1155⟩,⟨(R u16 Z1642 16),(R Z5587 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2574,(R Z7142 u94 94),Z2574,Z2574⟩⟩,⟨⟨Z559,Z4080,Z559,Z559⟩,⟨Z1241,(R Z5195 u90 90),Z1241,Z1241⟩,⟨Z1884,(R Z5744 u124 124),Z1884,Z1884⟩,⟨(R u56 Z2845 56),Z7416,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3306 126),Z7552,(R u65 Z28 65)⟩,⟨Z959,Z4734,Z959,Z959⟩,⟨Z1412,Z5328,Z1412,Z1412⟩,⟨Z2178,(R Z6570 u94 94),Z2178,Z2178⟩⟩,⟨⟨Z191,Z3570,Z7660,Z191⟩,⟨Z1044,Z4840,Z1044,Z1044⟩,⟨Z1573,Z5468,Z1573,Z1573⟩,⟨(R u16 Z2451 16),Z6845,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z372,Z3769,(R Z7772 u94 94),Z372⟩,⟨Z1177,(R Z4966 u90 90),Z1177,Z1177⟩,⟨Z1742,(R Z5620 u90 90),Z1742,Z1742⟩,⟨(R u56 Z2633 56),Z7201,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4212,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1280,Z5215,Z1280,Z1280⟩,⟨(R Z1965 u6 6),(R Z5789 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2861 56),(R Z7435 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3359,Z7589,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z988 u81 81),Z4770,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1428,(R Z5365 u102 102),Z1428,Z1428⟩,⟨(R u43 Z2224 43),Z6743,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3608,Z7681,(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1093 u81 81),(R Z4868 u102 102),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1601,(R Z5500 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R Z7789 u94 94),(R u65 Z434 65)⟩,⟨Z1193,(R Z4994 u102 102),Z1193,Z1193⟩,⟨(R u107 Z1818 107),Z5663,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),Z7238,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z729 16),Z4332,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1314,(R (R Z5239 u90 90) u102 102),Z1314,Z1314⟩,⟨Z2034,(R Z5844 u124 124),Z2034,Z2034⟩,⟨(R Z2968 u62 62),(R Z7457 u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3471,Z7614,(R u65 Z128 65)⟩,⟨Z1004,Z4790,Z1004,Z1004⟩,⟨(R (R Z1461 u90 90) u124 124),Z5403,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),Z6790,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z325,Z3641,(R Z7703 u94 94),Z325⟩,⟨Z1125,(R Z4924 u90 90),Z1125,Z1125⟩,⟨(R u127 Z1617 127),Z5533,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2526 49),(R Z7098 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,Z3892,Z7823,Z500⟩,⟨Z1212,(R Z5021 u102 102),Z1212,Z1212⟩,⟨Z1863,Z5708,Z1863,Z1863⟩,⟨(R u56 Z2790 56),(R Z7263 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4440 u90 90) u102 102),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1331,Z5263,Z1331,Z1331⟩,⟨Z2056,Z6191,Z2056,Z2056⟩,⟨Z3067,Z7483,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7525,(R u1 Z11 1)⟩,⟨Z921,(R Z4580 u124 124),Z921,Z921⟩,⟨Z1394,Z5313,Z1394,Z1394⟩,⟨(R Z2100 u120 120),Z6438,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z178,Z3525,Z7646,Z178⟩,⟨Z1031,(R Z4823 u124 124),Z1031,Z1031⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z5446 u102 102),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u45 Z2311 45),Z6823,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z349,Z3716,Z7753,Z349⟩,⟨Z1160,(R Z4949 u124 124),Z1160,Z1160⟩,⟨Z1656,(R Z5592 u90 90),Z1656,Z1656⟩,⟨(R u49 Z2579 49),Z7159,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,⟨(R Z1251 u120 120),(R Z5200 u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1888,Z5756,Z1888,Z1888⟩,⟨(R u56 Z2849 56),Z7422,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z7570,Z35⟩,⟨Z968,(R Z4738 u90 90),Z968,Z968⟩,⟨Z1416,(R Z5340 u90 90),Z1416,Z1416⟩,⟨Z2197,(R Z6586 u94 94),Z2197,Z2197⟩⟩,⟨⟨(R u1 Z206 1),Z3578,Z7664,(R u1 Z206 1)⟩,⟨Z1067,(R Z4846 u124 124),Z1067,Z1067⟩,⟨Z1578,Z5475,Z1578,Z1578⟩,⟨Z2478,(R Z6851 u94 94),Z2478,Z2478⟩⟩,⟨⟨(R u70 Z382 70),Z3794,(R Z7777 u94 94),(R u70 Z382 70)⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨Z1755,(R (R Z5627 u90 90) u102 102),Z1755,Z1755⟩,⟨(R u56 Z2647 56),Z7215,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4228,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1299,(R Z5222 u90 90),Z1299,Z1299⟩,⟨(R Z1969 u6 6),Z5797,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2865 56),(R Z7444 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,Z7596,(R u65 Z71 65)⟩,⟨Z992,Z4774,Z992,Z992⟩,⟨Z1432,Z5373,Z1432,Z1432⟩,⟨(R u107 Z2229 107),Z6758,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3614,Z7686,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1097,(R Z4873 u124 124),Z1097,Z1097⟩,⟨(R u127 Z1605 127),(R Z5512 u90 90),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2509 113),Z6873,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3854,(R Z7793 u94 94),Z455⟩,⟨Z1197,Z5002,Z1197,Z1197⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7242,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z767,(R Z4360 u124 124),Z767,Z767⟩,⟨Z1318,(R (R Z5244 u90 90) u124 124),Z1318,Z1318⟩,⟨(R Z2043 u111 111),Z5982,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u126 Z2989 126),Z7463,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z7621,Z158⟩,⟨Z1008,Z4799,Z1008,Z1008⟩,⟨(R (R Z1465 u90 90) u124 124),Z5419,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),Z6796,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z330,Z3656,Z7722,Z330⟩,⟨(R u70 Z1133 70),Z4928,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1626,Z5545,Z1626,Z1626⟩,⟨(R u49 Z2531 49),(R Z7109 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3996,Z7834,(R u43 Z519 43)⟩,⟨(R u56 Z1219 56),(R Z5026 u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1869,Z5712,Z1869,Z1869⟩,⟨(R u127 Z2827 127),Z7398,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4460 u90 90) u124 124),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1362,Z5270,Z1362,Z1362⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨Z3075,(R Z7492 u94 94),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3281 56),(R Z7532 u94 94),(R u1 Z18 1)⟩,⟨(R Z932 u81 81),Z4604,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1401,Z5317,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6462,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z183,Z3545,(R Z7652 u94 94),Z183⟩,⟨Z1035,(R Z4829 u90 90),Z1035,Z1035⟩,⟨Z1524,Z5454,Z1524,Z1524⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z6828,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u16 Z358 16),Z3758,Z7758,(R u16 Z358 16)⟩,⟨Z1164,Z4955,Z1164,Z1164⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5599 u90 90),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2604 113),Z7190,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,⟨Z1255,(R Z5205 u124 124),Z1255,Z1255⟩,⟨(R u45 Z1898 45),(R Z5763 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2853 56),Z7426,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,Z7574,(R u1 Z43 1)⟩,⟨Z972,Z4742,Z972,Z972⟩,⟨Z1420,(R Z5347 u90 90),Z1420,Z1420⟩,⟨(R Z2204 u110 110),Z6606,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3585,Z7669,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1072,Z4854,Z1072,Z1072⟩,⟨Z1586,(R Z5482 u102 102),Z1586,Z1586⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6855 u94 94),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z389,Z3818,(R Z7781 u94 94),Z389⟩,⟨Z1185,(R Z4982 u90 90),Z1185,Z1185⟩,⟨(R Z1778 u102 102),(R Z5638 u90 90),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2670,Z7221,Z2670,Z2670⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5226,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2017,(R Z5808 u124 124),Z2017,Z2017⟩,⟨(R u113 Z2921 113),Z7449,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R Z7600 u94 94),(R u1 Z100 1)⟩,⟨Z996,Z4779,Z996,Z996⟩,⟨Z1437,Z5377,Z1437,Z1437⟩,⟨(R u107 Z2234 107),Z6782,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z305,Z3618,Z7694,Z305⟩,⟨Z1104,(R (R Z4880 u102 102) u124 124),Z1104,Z1104⟩,⟨Z1609,(R Z5516 u90 90),Z1609,Z1609⟩,⟨(R u113 Z2515 113),Z7069,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3861,Z7803,(R Z480 u14 14)⟩,⟨Z1201,Z5007,Z1201,Z1201⟩,⟨Z1849,(R Z5681 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z7255,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4388,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1322,(R Z5250 u102 102),Z1322,Z1322⟩,⟨(R Z2048 u111 111),Z6007,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3009 43),Z7470,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z162,Z3496,Z7627,Z162⟩,⟨Z1018,Z4803,Z1018,Z1018⟩,⟨Z1471,Z5424,Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z6801,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z334,Z3675,(R Z7734 u94 94),Z334⟩,⟨(R Z1143 u94 94),Z4932,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1631 16),Z5554,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2551 113),Z7116,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4016,Z7841,(R u107 Z545 107)⟩,⟨Z1228,(R (R Z5033 u102 102) u124 124),Z1228,Z1228⟩,⟨Z1875,Z5720,Z1875,Z1875⟩,⟨(R u127 Z2831 127),Z7403,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4492,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1371,(R Z5277 u102 102),Z1371,Z1371⟩,⟨Z2064,Z6334,Z2064,Z2064⟩,⟨(R u126 Z3195 126),Z7502,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3287 u62 62) u63 63),(R Z7536 u94 94),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4640 u102 102) u124 124),Z941,Z941⟩,⟨Z1408,Z5321,Z1408,Z1408⟩,⟨Z2155,(R Z6498 u94 94),Z2155,Z2155⟩⟩,⟨⟨Z187,Z3555,(R Z7656 u94 94),Z187⟩,⟨Z1039,(R Z4833 u90 90),Z1039,Z1039⟩,⟨(R (R Z1543 u14 14) u62 62),Z5464,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6839 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3762,Z7765,(R u16 Z362 16)⟩,⟨Z1168,Z4959,Z1168,Z1168⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5610 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7194,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4196,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1275,Z5211,Z1275,Z1275⟩,⟨(R u109 Z1936 109),(R Z5771 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2857 56),Z7430,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z7579 u94 94),(R u65 Z63 65)⟩,⟨(R Z983 u81 81),Z4746,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1424,Z5357,Z1424,Z1424⟩,⟨(R u43 Z2213 43),Z6735,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3601,Z7677,(R u65 Z237 65)⟩,⟨Z1083,Z4861,Z1083,Z1083⟩,⟨(R Z1596 u63 63),Z5489,(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u49 Z2495 49),Z6864,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z398,Z3828,(R Z7785 u94 94),Z398⟩,⟨Z1189,(R Z4986 u90 90),Z1189,Z1189⟩,⟨(R Z1782 u102 102),Z5654,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2678 u124 124),Z7226,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4280,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1310,(R Z5235 u90 90),Z1310,Z1310⟩,⟨Z2023,(R (R Z5825 u102 102) u124 124),Z2023,Z2023⟩,⟨Z2946,(R Z7453 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z7604 u94 94),(R u65 Z118 65)⟩,⟨Z1000,(R Z4786 u90 90),Z1000,Z1000⟩,⟨Z1445,(R Z5387 u124 124),Z1445,Z1445⟩,⟨(R (R u107 Z2241 107) u111 111),Z6786,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z320,Z3633,(R Z7698 u94 94),Z320⟩,⟨Z1113,(R Z4895 u124 124),Z1113,Z1113⟩,⟨(R u127 Z1613 127),Z5523,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨Z2522,Z7078,Z2522,Z2522⟩⟩,⟨⟨Z489,Z3866,Z7816,Z489⟩,⟨(R u56 Z1208 56),Z5014,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1856,Z5688,Z1856,Z1856⟩,⟨(R u126 Z2769 126),(R Z7259 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4412 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1326,Z5258,Z1326,Z1326⟩,⟨(R u56 Z2052 56),Z6162,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7477,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨Z166,Z3503,Z7633,Z166⟩,⟨Z1022,(R Z4813 u90 90),Z1022,Z1022⟩,⟨Z1490,(R Z5431 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2275 107),Z6811,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z341,Z3684,(R Z7738 u94 94),Z341⟩,⟨Z1151,(R Z4939 u90 90),Z1151,Z1151⟩,⟨Z1638,Z5567,Z1638,Z1638⟩,⟨(R u113 Z2555 113),(R Z7138 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1233,(R Z5044 u124 124),Z1233,Z1233⟩,⟨Z1880,(R (R Z5729 u102 102) u124 124),Z1880,Z1880⟩,⟨(R u56 Z2841 56),Z7411,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨Z1385,(R Z5282 u124 124),Z1385,Z1385⟩,⟨(R u56 Z2069 56),Z6406,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z7507,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),Z7516,(R u1 Z5 1)⟩,⟨Z906,Z4564,Z906,Z906⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R (R Z2096 u102 102) u120 120),Z6426,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩⟩,⟨⟨Z175,Z3521,(R Z7643 u94 94),Z175⟩,⟨Z1027,Z4819,Z1027,Z1027⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5440 u90 90) u124 124),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u45 Z2300 45),(R Z6820 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z346,Z3710,Z7744,Z346⟩,⟨Z1156,(R Z4944 u102 102),Z1156,Z1156⟩,⟨(R u16 Z1644 16),(R Z5588 u90 90),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2575,(R Z7144 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨Z1244,Z5196,Z1244,Z1244⟩,⟨Z1885,(R Z5753 u102 102),Z1885,Z1885⟩,⟨(R u56 Z2846 56),Z7417,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z7554,(R u65 Z30 65)⟩,⟨Z960,Z4735,Z960,Z960⟩,⟨Z1413,Z5330,Z1413,Z1413⟩,⟨Z2179,(R Z6574 u94 94),Z2179,Z2179⟩⟩,⟨⟨Z192,Z3572,Z7661,Z192⟩,⟨Z1063,(R Z4841 u102 102),Z1063,Z1063⟩,⟨Z1574,(R Z5470 u124 124),Z1574,Z1574⟩,⟨(R u16 Z2454 16),(R Z6848 u94 94),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u16 Z373 16),Z3773,(R Z7773 u94 94),(R u16 Z373 16)⟩,⟨Z1178,Z4969,Z1178,Z1178⟩,⟨Z1748,(R (R Z5622 u90 90) u124 124),Z1748,Z1748⟩,⟨(R u56 Z2639 56),Z7203,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4216,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1292,Z5216,Z1292,Z1292⟩,⟨(R Z1966 u6 6),(R Z5790 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2862 56),Z7438,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,Z7591,(R u70 (R u65 Z68 65) 70)⟩,⟨Z989,(R Z4771 u90 90),Z989,Z989⟩,⟨Z1429,Z5367,Z1429,Z1429⟩,⟨(R u43 Z2225 43),Z6746,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3609,Z7682,(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1094 u81 81),Z4869,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u127 Z1602 127),(R Z5509 u90 90),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2506 113),Z6870,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R Z7790 u94 94),(R u65 Z440 65)⟩,⟨Z1194,Z4996,Z1194,Z1194⟩,⟨(R u107 Z1819 107),(R Z5664 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),(R Z7239 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z732 16),Z4336,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1315,(R Z5240 u90 90),Z1315,Z1315⟩,⟨Z2035,(R Z5854 u124 124),Z2035,Z2035⟩,⟨(R Z2971 u62 62),(R Z7458 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3472,Z7618,(R u65 Z130 65)⟩,⟨Z1005,(R Z4791 u102 102),Z1005,Z1005⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5405 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2246 43),Z6791,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z326,Z3652,(R Z7704 u94 94),Z326⟩,⟨(R u70 Z1127 70),Z4925,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u127 Z1618 127),Z5537,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2528 49),Z7101,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3976,Z7826,(R u78 Z503 78)⟩,⟨(R u56 Z1214 56),Z5022,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1864,(R Z5709 u102 102),Z1864,Z1864⟩,⟨(R u56 Z2791 56),(R Z7264 u94 94),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4444 u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1333,(R Z5265 u124 124),Z1333,Z1333⟩,⟨(R u56 Z2057 56),(R Z6198 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3070,Z7484,Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3262 u111 111) 127),Z7526,(R u1 Z12 1)⟩,⟨Z922,(R Z4592 u102 102),Z922,Z922⟩,⟨Z1395,(R Z5314 u90 90),Z1395,Z1395⟩,⟨(R (R Z2101 u102 102) u120 120),Z6442,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩⟩,⟨⟨Z179,Z3528,Z7647,Z179⟩,⟨Z1032,(R Z4826 u90 90),Z1032,Z1032⟩,⟨(R Z1518 u125 125),Z5448,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z350,Z3719,Z7754,Z350⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨Z1658,(R Z5593 u90 90),Z1658,Z1658⟩,⟨(R u49 Z2588 49),Z7160,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4092 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1252 u120 120),Z5201,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1889,(R Z5758 u124 124),Z1889,Z1889⟩,⟨(R u56 Z2850 56),Z7423,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z7571,(R u1 Z37 1)⟩,⟨Z969,Z4739,Z969,Z969⟩,⟨Z1417,(R Z5341 u90 90),Z1417,Z1417⟩,⟨Z2201,(R Z6590 u94 94),Z2201,Z2201⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3579,Z7666,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1068,Z4849,Z1068,Z1068⟩,⟨Z1580,Z5476,Z1580,Z1580⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z6852 u94 94),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u70 Z383 70),Z3797,(R Z7778 u94 94),(R u70 Z383 70)⟩,⟨Z1182,(R Z4979 u90 90),Z1182,Z1182⟩,⟨Z1756,(R (R (R Z5629 u90 90) u102 102) u124 124),Z1756,Z1756⟩,⟨Z2648,Z7216,Z2648,Z2648⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4232,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5223,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1996,(R Z5799 u124 124),Z1996,Z1996⟩,⟨(R u56 Z2866 56),Z7445,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z7597 u94 94),Z88⟩,⟨Z993,Z4775,Z993,Z993⟩,⟨Z1433,(R Z5374 u102 102),Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z6779,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3615,(R Z7688 u94 94),(R (R u70 Z296 70) u102 102)⟩,⟨Z1099,(R Z4876 u102 102),Z1099,Z1099⟩,⟨Z1606,(R (R Z5513 u90 90) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3858,(R Z7794 u94 94),Z459⟩,⟨Z1198,Z5003,Z1198,Z1198⟩,⟨Z1840,(R Z5669 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4372 u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1319,Z5247,Z1319,Z1319⟩,⟨(R Z2044 u111 111),(R Z5994 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7464,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3491,Z7622,Z159⟩,⟨Z1009,(R Z4800 u90 90),Z1009,Z1009⟩,⟨Z1466,Z5420,Z1466,Z1466⟩,⟨(R u43 Z2250 43),(R Z6797 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z331,Z3671,Z7726,Z331⟩,⟨Z1134,(R Z4929 u102 102),Z1134,Z1134⟩,⟨Z1627,Z5546,Z1627,Z1627⟩,⟨(R u49 Z2532 49),Z7110,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4000 u90 90),Z7836,(R u43 Z522 43)⟩,⟨(R u56 Z1220 56),(R Z5029 u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1870,(R Z5714 u124 124),Z1870,Z1870⟩,⟨(R u127 Z2828 127),Z7399,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4476,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1365,Z5271,Z1365,Z1365⟩,⟨(R u56 Z2061 56),(R Z6314 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3076,Z7496,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3282 56),(R Z7533 u94 94),(R u65 Z19 65)⟩,⟨(R (R Z933 u81 81) u90 90),(R Z4624 u102 102),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1403,Z5318,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6474,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z184,Z3546,(R Z7653 u94 94),Z184⟩,⟨Z1036,(R (R Z4830 u90 90) u102 102),Z1036,Z1036⟩,⟨Z1530,Z5458,Z1530,Z1530⟩,⟨(R u45 Z2330 45),(R Z6830 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z359,Z3759,Z7759,Z359⟩,⟨Z1165,Z4956,Z1165,Z1165⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5603 u90 90),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2605 113),Z7191,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨Z1258,Z5208,Z1258,Z1258⟩,⟨(R u45 Z1899 45),(R (R Z5765 u102 102) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2854 56),Z7427,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z7576,(R u1 Z44 1)⟩,⟨Z979,(R Z4743 u102 102),Z979,Z979⟩,⟨Z1421,(R (R Z5349 u90 90) u124 124),Z1421,Z1421⟩,⟨(R Z2206 u110 110),Z6658,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R u65 Z231 65),Z3589,Z7673,(R u65 Z231 65)⟩,⟨Z1076,(R Z4856 u124 124),Z1076,Z1076⟩,⟨Z1589,(R Z5483 u102 102),Z1589,Z1589⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3823,(R Z7782 u94 94),(R u70 Z391 70)⟩,⟨Z1186,(R (R Z4983 u90 90) u102 102),Z1186,Z1186⟩,⟨(R Z1779 u102 102),(R (R Z5640 u90 90) u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7223,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4244 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1306 u81 81),Z5229,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2018,(R Z5817 u102 102),Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z7450,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7601 u94 94),(R u65 Z115 65)⟩,⟨Z997,(R Z4781 u124 124),Z997,Z997⟩,⟨Z1438,(R Z5379 u124 124),Z1438,Z1438⟩,⟨(R u107 Z2238 107),Z6783,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z308,Z3619,Z7695,Z308⟩,⟨Z1106,Z4884,Z1106,Z1106⟩,⟨Z1610,(R (R Z5518 u90 90) u124 124),Z1610,Z1610⟩,⟨(R u113 Z2516 113),Z7070,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3862,Z7804,(R Z484 u14 14)⟩,⟨Z1203,(R Z5009 u124 124),Z1203,Z1203⟩,⟨Z1850,(R Z5682 u102 102),Z1850,Z1850⟩,⟨(R Z2731 u125 125),Z7256,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4392 u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1323,Z5252,Z1323,Z1323⟩,⟨Z2049,Z6010,Z2049,Z2049⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7474,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3498,Z7628,Z163⟩,⟨Z1019,(R Z4805 u102 102),Z1019,Z1019⟩,⟨Z1477,Z5425,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z6803,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z335,Z3680,(R Z7735 u94 94),Z335⟩,⟨Z1148,(R Z4934 u124 124),Z1148,Z1148⟩,⟨(R u16 Z1633 16),(R Z5560 u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2552 113),Z7117,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4020 u102 102),Z7843,(R u107 Z547 107)⟩,⟨Z1229,Z5036,Z1229,Z1229⟩,⟨Z1876,(R Z5722 u124 124),Z1876,Z1876⟩,⟨Z2832,Z7405,Z2832,Z2832⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1381,Z5278,Z1381,Z1381⟩,⟨(R u56 Z2065 56),Z6350,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7503 u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u126 Z3293 126) 127),(R Z7537 u94 94),(R u65 Z24 65)⟩,⟨Z953,Z4656,Z953,Z953⟩,⟨Z1409,Z5322,Z1409,Z1409⟩,⟨Z2175,Z6510,Z2175,Z2175⟩⟩,⟨⟨Z188,Z3557,(R Z7657 u94 94),Z188⟩,⟨Z1040,(R (R Z4835 u90 90) u124 124),Z1040,Z1040⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5465 u102 102),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6841,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z363,Z3763,Z7767,Z363⟩,⟨Z1172,Z4960,Z1172,Z1172⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5611 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7196,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4200,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1276,Z5212,Z1276,Z1276⟩,⟨(R Z1939 u102 102),Z5774,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2858 56),Z7432,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,Z7582,(R u65 Z64 65)⟩,⟨(R Z984 u81 81),(R Z4748 u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1425,Z5358,Z1425,Z1425⟩,⟨(R u43 Z2214 43),(R Z6739 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3602,Z7678,(R u65 Z239 65)⟩,⟨(R Z1089 u81 81),Z4862,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1597 u63 63),(R Z5491 u124 124),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u49 Z2496 49),Z6865,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3829,(R Z7786 u94 94),(R Z404 u80 80)⟩,⟨Z1190,(R (R Z4988 u90 90) u124 124),Z1190,Z1190⟩,⟨Z1784,Z5657,Z1784,Z1784⟩,⟨(R (R Z2679 u120 120) u124 124),Z7227,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4284 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1311,(R Z5236 u90 90),Z1311,Z1311⟩,⟨Z2025,(R (R Z5829 u102 102) u124 124),Z2025,Z2025⟩,⟨Z2950,(R Z7454 u94 94),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z7608,(R u65 Z125 65)⟩,⟨Z1001,Z4787,Z1001,Z1001⟩,⟨Z1447,(R Z5392 u102 102),Z1447,Z1447⟩,⟨Z2242,Z6787,Z2242,Z2242⟩⟩,⟨⟨Z321,Z3635,(R Z7699 u94 94),Z321⟩,⟨Z1117,Z4921,Z1117,Z1117⟩,⟨(R u127 Z1614 127),Z5526,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2523 49),(R Z7086 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3868,Z7818,(R u78 Z492 78)⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z1858,Z5693,Z1858,Z1858⟩,⟨(R u126 Z2778 126),(R Z7260 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4424 u90 90),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1327,Z5259,Z1327,Z1327⟩,⟨Z2053,Z6174,Z2053,Z2053⟩,⟨(R u107 Z3045 107),Z7478,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z167,Z3505,(R Z7634 u94 94),Z167⟩,⟨Z1023,Z4814,Z1023,Z1023⟩,⟨Z1503,(R Z5432 u90 90),Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z6812,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z342,Z3686,(R Z7739 u94 94),Z342⟩,⟨Z1152,Z4940,Z1152,Z1152⟩,⟨(R u16 Z1639 16),Z5572,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2556 113),(R Z7139 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4064,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1235,(R Z5048 u124 124),Z1235,Z1235⟩,⟨Z1881,Z5733,Z1881,Z1881⟩,⟨(R u56 Z2842 56),Z7413,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z898,(R Z4544 u124 124),Z898,Z898⟩,⟨Z1387,(R Z5286 u102 102),Z1387,Z1387⟩,⟨Z2080,Z6410,Z2080,Z2080⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7509,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7521,(R u1 Z8 1)⟩,⟨Z907,Z4568,Z907,Z907⟩,⟨Z1392,(R Z5300 u124 124),Z1392,Z1392⟩,⟨(R (R Z2098 u102 102) u120 120),Z6430,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩⟩,⟨⟨Z176,Z3522,Z7644,Z176⟩,⟨Z1028,Z4820,Z1028,Z1028⟩,⟨(R (R Z1515 u94 94) u125 125),Z5443,(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u45 Z2303 45),Z6821,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z347,Z3712,Z7745,Z347⟩,⟨Z1158,Z4946,Z1158,Z1158⟩,⟨(R u16 Z1645 16),(R Z5589 u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2576 49),Z7152,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z576 16),Z4085,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1249 u120 120),Z5198,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1886,Z5754,Z1886,Z1886⟩,⟨(R u56 Z2847 56),Z7418,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7568,(R u65 Z32 65)⟩,⟨Z962,Z4736,Z962,Z962⟩,⟨Z1414,Z5335,Z1414,Z1414⟩,⟨Z2195,(R Z6578 u94 94),Z2195,Z2195⟩⟩,⟨⟨Z193,Z3574,Z7662,Z193⟩,⟨Z1064,Z4843,Z1064,Z1064⟩,⟨Z1575,(R Z5473 u102 102),Z1575,Z1575⟩,⟨(R u16 Z2455 16),(R Z6849 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z376 u6 6),Z3774,(R Z7774 u94 94),(R Z376 u6 6)⟩,⟨Z1179,Z4970,Z1179,Z1179⟩,⟨Z1749,(R (R Z5625 u90 90) u102 102),Z1749,Z1749⟩,⟨(R u56 Z2645 56),Z7204,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1293,Z5217,Z1293,Z1293⟩,⟨(R Z1967 u6 6),(R Z5791 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2863 56),Z7442,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,Z7592,(R u65 Z69 65)⟩,⟨Z990,Z4772,Z990,Z990⟩,⟨Z1430,Z5368,Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6747,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u70 Z285 70),Z3610,Z7683,(R u70 Z285 70)⟩,⟨Z1095,Z4870,Z1095,Z1095⟩,⟨Z1603,(R Z5510 u90 90),Z1603,Z1603⟩,⟨(R u113 Z2507 113),Z6871,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R Z7791 u94 94),(R u65 Z446 65)⟩,⟨Z1195,Z4997,Z1195,Z1195⟩,⟨(R u107 Z1828 107),Z5665,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2700 49),Z7240,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z750,Z4348,Z750,Z750⟩,⟨Z1316,(R Z5241 u90 90),Z1316,Z1316⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨(R Z2972 u62 62),(R Z7459 u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3473,Z7619,Z139⟩,⟨Z1006,Z4794,Z1006,Z1006⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5409 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),Z6793,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z328,Z3653,Z7708,Z328⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨Z1619,(R Z5543 u102 102),Z1619,Z1619⟩,⟨(R u49 Z2529 49),Z7103,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3984,Z7828,(R Z509 u90 90)⟩,⟨(R u56 Z1216 56),Z5023,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1866,Z5710,Z1866,Z1866⟩,⟨(R u56 Z2797 56),Z7273,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4448 u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1360,Z5268,Z1360,Z1360⟩,⟨Z2058,Z6298,Z2058,Z2058⟩,⟨Z3073,Z7485,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7528,(R u1 Z14 1)⟩,⟨(R (R Z930 u81 81) u90 90),Z4596,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1397,Z5315,Z1397,Z1397⟩,⟨Z2102,Z6446,Z2102,Z2102⟩⟩,⟨⟨Z181,Z3536,Z7648,Z181⟩,⟨Z1033,(R Z4827 u90 90),Z1033,Z1033⟩,⟨Z1520,Z5449,Z1520,Z1520⟩,⟨(R u109 Z2324 109),Z6825,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z351,Z3722,Z7755,Z351⟩,⟨Z1162,(R Z4953 u90 90),Z1162,Z1162⟩,⟨Z1660,(R (R Z5595 u90 90) u124 124),Z1660,Z1660⟩,⟨(R u113 Z2602 113),Z7166,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z589,Z4096,Z589,Z589⟩,⟨(R Z1253 u120 120),Z5202,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1890,(R Z5761 u102 102),Z1890,Z1890⟩,⟨(R u56 Z2851 56),Z7424,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z7572,(R u1 Z38 1)⟩,⟨Z970,Z4740,Z970,Z970⟩,⟨Z1418,(R Z5342 u90 90),Z1418,Z1418⟩,⟨(R Z2202 u110 110),(R Z6594 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3581,Z7667,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1070,Z4850,Z1070,Z1070⟩,⟨Z1583,(R Z5478 u124 124),Z1583,Z1583⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z6853 u94 94),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z385,Z3799,(R Z7779 u94 94),Z385⟩,⟨Z1183,(R Z4980 u90 90),Z1183,Z1183⟩,⟨Z1771,(R Z5633 u90 90),Z1771,Z1771⟩,⟨Z2652,(R Z7218 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4233,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5224,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2006,Z5802,Z2006,Z2006⟩,⟨Z2893,Z7447,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R Z7598 u94 94),(R u1 Z89 1)⟩,⟨Z994,(R Z4776 u102 102),Z994,Z994⟩,⟨Z1434,Z5375,Z1434,Z1434⟩,⟨(R u107 Z2232 107),Z6780,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z300,Z3616,Z7689,Z300⟩,⟨Z1100,(R Z4877 u102 102),Z1100,Z1100⟩,⟨(R u127 Z1607 127),(R Z5514 u90 90),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2512 113),Z6877,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z469,Z3859,(R Z7795 u94 94),Z469⟩,⟨Z1199,(R Z5004 u102 102),Z1199,Z1199⟩,⟨Z1841,Z5675,Z1841,Z1841⟩,⟨(R u113 Z2719 113),Z7247,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4383,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1320,Z5248,Z1320,Z1320⟩,⟨(R Z2046 u111 111),Z6005,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2999,Z7468,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z160,Z3493,Z7623,Z160⟩,⟨Z1016,Z4801,Z1016,Z1016⟩,⟨Z1467,Z5422,Z1467,Z1467⟩,⟨(R u43 Z2251 43),Z6798,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z332,Z3672,Z7731,Z332⟩,⟨(R u70 Z1137 70),Z4930,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u16 Z1628 16),(R Z5548 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2549 113),Z7113,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4008,Z7837,(R u43 Z531 43)⟩,⟨(R u56 Z1221 56),(R Z5030 u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1873,(R Z5717 u102 102),Z1873,Z1873⟩,⟨Z2829,Z7401,Z2829,Z2829⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4480,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨Z2062,Z6326,Z2062,Z2062⟩,⟨Z3077,Z7500,Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3283,(R Z7534 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z4628 u102 102),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1404,(R Z5319 u102 102),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6478,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z185,Z3547,(R Z7654 u94 94),Z185⟩,⟨Z1037,(R Z4831 u90 90),Z1037,Z1037⟩,⟨(R Z1540 u14 14),Z5459,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2331 45),Z6833,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z360,Z3760,Z7762,Z360⟩,⟨Z1166,Z4957,Z1166,Z1166⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5608 u90 90),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2612 113),Z7192,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z607,(R Z4112 u124 124),Z607,Z607⟩,⟨Z1261,(R Z5209 u90 90),Z1261,Z1261⟩,⟨(R u109 Z1930 109),Z5768,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2855 56),Z7428,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7577,(R u1 Z45 1)⟩,⟨Z980,Z4744,Z980,Z980⟩,⟨Z1422,Z5353,Z1422,Z1422⟩,⟨(R u43 Z2211 43),Z6694,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,Z7674,(R u65 Z232 65)⟩,⟨Z1077,Z4859,Z1077,Z1077⟩,⟨Z1593,(R (R Z5485 u102 102) u124 124),Z1593,Z1593⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3826,(R Z7783 u94 94),(R u70 Z392 70)⟩,⟨Z1187,(R Z4984 u90 90),Z1187,Z1187⟩,⟨(R Z1780 u102 102),(R (R Z5644 u90 90) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7224,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4256,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1308,Z5230,Z1308,Z1308⟩,⟨Z2020,(R Z5818 u102 102),Z2020,Z2020⟩,⟨(R u113 Z2934 113),Z7451,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R Z7602 u94 94),(R u65 Z116 65)⟩,⟨Z998,Z4784,Z998,Z998⟩,⟨Z1439,(R Z5382 u102 102),Z1439,Z1439⟩,⟨(R u107 Z2239 107),(R Z6784 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z309,Z3620,Z7696,Z309⟩,⟨Z1108,Z4889,Z1108,Z1108⟩,⟨(R u127 Z1611 127),Z5521,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),(R Z7073 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3863,Z7805,(R Z485 u14 14)⟩,⟨(R u56 Z1205 56),Z5012,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1851,(R (R Z5684 u102 102) u124 124),Z1851,Z1851⟩,⟨Z2734,(R Z7257 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z782 16),Z4400,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1324,Z5253,Z1324,Z1324⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨(R u107 Z3041 107),Z7475,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z164,Z3500,Z7629,Z164⟩,⟨Z1020,Z4808,Z1020,Z1020⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z6806,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z336,Z3682,(R Z7736 u94 94),Z336⟩,⟨Z1149,Z4937,Z1149,Z1149⟩,⟨Z1636,(R Z5561 u102 102),Z1636,Z1636⟩,⟨(R u113 Z2553 113),Z7122,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4032,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1230,Z5037,Z1230,Z1230⟩,⟨Z1877,(R Z5726 u102 102),Z1877,Z1877⟩,⟨(R u127 Z2833 127),Z7406,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4504 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨(R u56 Z2066 56),(R Z6366 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7504,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u126 Z3294 126) 127),(R Z7538 u94 94),(R u65 Z25 65)⟩,⟨Z957,Z4676,Z957,Z957⟩,⟨Z1410,(R Z5324 u124 124),Z1410,Z1410⟩,⟨Z2176,(R Z6534 u94 94),Z2176,Z2176⟩⟩,⟨⟨Z189,Z3559,(R Z7658 u94 94),Z189⟩,⟨Z1041,Z4838,Z1041,Z1041⟩,⟨(R (R Z1545 u14 14) u62 62),Z5466,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6842,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3765,(R Z7769 u94 94),(R u16 Z370 16)⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5612 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7199,Z2626,Z2626⟩⟩,⟨⟨(R Z614 u80 80),(R Z4204 u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1278,Z5213,Z1278,Z1278⟩,⟨Z1955,(R Z5776 u124 124),Z1955,Z1955⟩,⟨(R u56 Z2859 56),Z7433,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,Z7584,(R u65 Z65 65)⟩,⟨(R Z985 u81 81),Z4768,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1426,(R Z5360 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2222 43),Z6741,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3603,Z7679,(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1090 u81 81),Z4863,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1599,Z5494,Z1599,Z1599⟩,⟨(R u49 Z2497 49),Z6866,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z406,Z3830,(R Z7787 u94 94),Z406⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R u43 Z1789 43),Z5658,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7229 u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4296,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1312,(R Z5237 u90 90),Z1312,Z1312⟩,⟨Z2026,Z5838,Z2026,Z2026⟩,⟨Z2956,(R Z7455 u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z7612,(R u65 Z126 65)⟩,⟨Z1002,Z4788,Z1002,Z1002⟩,⟨Z1456,(R (R Z5394 u102 102) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2243 43),Z6788,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z323,Z3637,(R Z7701 u94 94),Z323⟩,⟨Z1122,Z4922,Z1122,Z1122⟩,⟨Z1615,Z5527,Z1615,Z1615⟩,⟨(R u49 Z2524 49),Z7089,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3875,Z7819,(R u78 Z496 78)⟩,⟨(R u56 Z1210 56),Z5016,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1859,(R Z5695 u124 124),Z1859,Z1859⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7261 u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4432 u90 90),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1328,(R Z5260 u102 102),Z1328,Z1328⟩,⟨Z2054,Z6182,Z2054,Z2054⟩,⟨Z3063,Z7479,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z172,Z3506,Z7637,Z172⟩,⟨Z1024,Z4815,Z1024,Z1024⟩,⟨Z1504,(R Z5433 u90 90),Z1504,Z1504⟩,⟨(R Z2294 u124 124),Z6813,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z343,Z3688,(R Z7740 u94 94),Z343⟩,⟨Z1153,Z4941,Z1153,Z1153⟩,⟨Z1640,(R Z5574 u124 124),Z1640,Z1640⟩,⟨(R u113 Z2557 113),(R Z7140 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4068,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1238,Z5193,Z1238,Z1238⟩,⟨Z1882,Z5738,Z1882,Z1882⟩,⟨(R u56 Z2843 56),(R Z7414 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z900,Z4556,Z900,Z900⟩,⟨Z1388,(R Z5287 u102 102),Z1388,Z1388⟩,⟨Z2082,(R Z6414 u94 94),Z2082,Z2082⟩,⟨(R u127 Z3242 127),Z7510,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40772 ok40772)
