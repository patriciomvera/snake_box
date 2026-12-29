import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 209221) (lf 9733) (lf 9733)) (node (lf 7931189803) (lf 11840967949340) (lf 7931189803) (lf 7931189803)) (node (lf 35395) (lf 8954172816291898) (lf 35395) (lf 35395)) (node (lf 33885115564) (lf 16793084132408) (lf 33885115564) (lf 33885115564))) (node (node (lf 52769417) (lf 11979106311192) (lf 52769417) (lf 52769417)) (node (lf 23802500775) (lf 17488066179100) (lf 23802500775) (lf 23802500775)) (node (lf 32132402831) (lf 55409726) (lf 32132402831) (lf 32132402831)) (lf 32943483573)) (node (node (lf 39660179) (lf 17343528368182) (lf 39660179) (lf 39660179)) (node (lf 7664323093) (lf 24204306476) (lf 7664323093) (lf 7664323093)) (node (lf 47699) (lf 22317386766) (lf 47699) (lf 47699)) (lf 17626208790764)) (node (node (lf 9998687764228108) (lf 6133920906631192) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17205419660442) (lf 8954171205679150) (lf 17205419660442) (lf 17205419660442)) (node (lf 30722597) (lf 23934297126) (lf 30722597) (lf 30722597)) (lf 204047))) (node (node (node (lf 6836920372497540) (lf 218455) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245948290253962) (lf 12392873352220) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 101959) (lf 8954173621598272) (lf 101959) (lf 101959)) (node (lf 17486886575278) (lf 34411184196) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 53302923) (lf 17480959458328) (lf 53302923) (lf 53302923)) (node (lf 32123997839) (lf 8737702704864286) (lf 32123997839) (lf 32123997839)) (node (lf 108227) (lf 6905775927597064) (lf 108227) (lf 108227)) (lf 66973427)) (node (node (lf 28628560517) (lf 17068653080640) (lf 28628560517) (lf 28628560517)) (node (lf 16791892478100) (lf 33868019756) (lf 16791892478100) (lf 16791892478100)) (node (lf 128715) (lf 6204151675507732) (lf 128715) (lf 128715)) (lf 34291445439)) (node (node (lf 20003) (lf 7471064494922776) (lf 20003) (lf 20003)) (node (lf 17062196791) (lf 8879680097648692) (lf 17062196791) (lf 17062196791)) (node (lf 27037223) (lf 23935345706) (lf 27037223) (lf 27037223)) (lf 198949))) (node (node (node (lf 39131781) (lf 216433) (lf 39131781) (lf 39131781)) (node (lf 31855040165) (lf 17341499861020) (lf 31855040165) (lf 31855040165)) (node (lf 5912387393181747208) (lf 8954181137791096) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 27566641) (lf 9023992342046782) (lf 27566641) (lf 27566641))) (node (node (lf 9505146765057542) (lf 12391424747550) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 50684591) (lf 8738252460682270) (lf 50684591) (lf 50684591)) (node (lf 48729) (lf 31711090696) (lf 48729) (lf 48729)) (lf 9024343486091480)) (node (node (lf 48050839) (lf 66684542) (lf 48050839) (lf 48050839)) (node (lf 16930540709014) (lf 24473267246) (lf 16930540709014) (lf 16930540709014)) (node (lf 34417520848) (lf 34398601236) (lf 34417520848) (lf 34417520848)) (lf 33880641)) (node (node (lf 24338844293) (lf 7260508016634904) (lf 24338844293) (lf 24338844293)) (node (lf 25954180767) (lf 8949636793922614) (lf 25954180767) (lf 25954180767)) (node (lf 12674634408839240) (lf 25547537456) (lf 12674634408839240) (lf 12674634408839240)) (lf 216367))) (node (node (node (lf 52240007) (lf 213919) (lf 52240007) (lf 52240007)) (node (lf 8468586023) (lf 14594320924700) (lf 8468586023) (lf 8468586023)) (node (lf 104011) (lf 15971281588260) (lf 104011) (lf 104011)) (lf 16271074869)) (node (node (lf 54861453) (lf 14594747181102) (lf 54861453) (lf 54861453)) (node (lf 25146254995) (lf 8879677144858654) (lf 25146254995) (lf 25146254995)) (node (lf 16934037458070) (lf 6204150601765900) (lf 16934037458070) (lf 16934037458070)) (lf 66975467)) (node (node (lf 29031214228) (lf 17062862796824) (lf 29031214228) (lf 29031214228)) (node (lf 10985778093516824) (lf 7472854154121262) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 124647) (lf 9019453366887460) (lf 124647) (lf 124647)) (lf 209815)) (node (node (lf 43862665) (lf 8738938850148376) (lf 43862665) (lf 43862665)) (node (lf 8950050334530718) (lf 8954172279420982) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 62248619) (lf 32795846706) (lf 62248619) (lf 62248619)) (lf 210235)))) (node (node (node (node (lf 71301) (lf 210255) (lf 71301) (lf 71301)) (node (lf 5372023466279846922) (lf 13215362726940) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 104131) (lf 27699223616) (lf 104131) (lf 104131)) (node (lf 29150799) (lf 17624163474488) (lf 29150799) (lf 29150799))) (node (node (lf 3938827) (lf 13425302336536) (lf 3938827) (lf 3938827)) (node (lf 25682075303) (lf 6556134180149278) (lf 25682075303) (lf 25682075303)) (node (lf 16383207115918) (lf 62446675) (lf 16383207115918) (lf 16383207115918)) (lf 8742593090398388)) (node (node (lf 76309) (lf 13768902611002) (lf 76309) (lf 76309)) (node (lf 10844765592773668) (lf 24472742956) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 42571) (lf 37253134) (lf 42571) (lf 42571)) (lf 17626207213788)) (node (node (lf 25677346447) (lf 23125317656) (lf 25677346447) (lf 25677346447)) (node (lf 8740697655) (lf 8738255413472308) (lf 8740697655) (lf 8740697655)) (node (lf 61196997) (lf 27960844326) (lf 61196997) (lf 61196997)) (lf 202005))) (node (node (node (lf 9703941) (lf 207763) (lf 9703941) (lf 9703941)) (node (lf 14642600491) (lf 45636636) (lf 14642600491) (lf 14642600491)) (node (lf 54365831) (lf 34143796296) (lf 54365831) (lf 54365831)) (node (lf 29153841) (lf 31736256616) (lf 29153841) (lf 29153841))) (node (node (lf 9432439138292740) (lf 26221245468) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 8385998717799566) (lf 6556683935967262) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15725791765) (lf 6907425195051016) (lf 15725791765) (lf 15725791765)) (lf 8953906156129462)) (node (node (lf 14588969297028) (lf 17480969944128) (lf 14588969297028) (lf 14588969297028)) (node (lf 8470687271) (lf 8740315924047916) (lf 8470687271) (lf 8470687271)) (node (lf 113245) (lf 12251945788436) (lf 113245) (lf 113245)) (lf 17626477223102)) (node (node (lf 85667) (lf 6415945641256984) (lf 85667) (lf 85667)) (node (lf 8470158879) (lf 28501387316) (lf 8470158879) (lf 8470158879)) (node (lf 61197991) (lf 27961892906) (lf 61197991) (lf 61197991)) (lf 208165))) (node (node (node (lf 51718789) (lf 200053) (lf 51718789) (lf 51718789)) (node (lf 31855037069) (lf 47737884) (lf 31855037069) (lf 31855037069)) (node (lf 28104298121) (lf 28355620872) (lf 28104298121) (lf 28104298121)) (node (lf 12956659814015024) (lf 9023997979191400) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 41754247) (lf 51199006) (lf 41754247) (lf 41754247)) (node (lf 98993) (lf 7049677465744414) (lf 98993) (lf 98993)) (node (lf 60951) (lf 6909211901459464) (lf 60951) (lf 60951)) (lf 17625670865112)) (node (node (lf 48053911) (lf 17488075881592) (lf 48053911) (lf 48053911)) (node (lf 8739122741) (lf 8949360842271790) (lf 8739122741) (lf 8739122741)) (node (lf 67219664) (lf 9023162071175188) (lf 67219664) (lf 67219664)) (lf 67501817)) (node (node (lf 10347922430116870) (lf 8949357889481752) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 25684700831) (lf 8738942876680246) (lf 25684700831) (lf 25684700831)) (node (lf 65393381) (lf 31721576496) (lf 65393381) (lf 65393381)) (lf 197939))) (node (node (node (lf 70153) (lf 221565) (lf 70153) (lf 70153)) (node (lf 14914708015) (lf 52465692) (lf 14914708015) (lf 14914708015)) (node (lf 16108059722890) (lf 55397414) (lf 16108059722890) (lf 16108059722890)) (lf 16807930421)) (node (node (lf 46471817) (lf 12806024623156) (lf 46471817) (lf 46471817)) (node (lf 6556824359486610) (lf 27690310686) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 23374361) (lf 8315625259687948) (lf 23374361) (lf 23374361)) (lf 8954181570909370)) (node (node (lf 79387) (lf 6132958833949720) (lf 79387) (lf 79387)) (node (lf 11056284949046298) (lf 27694505006) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 120515) (lf 25544391716) (lf 120515) (lf 120515)) (lf 201993)) (node (node (lf 61165193) (lf 8950594840072216) (lf 61165193) (lf 61165193)) (node (lf 17071673) (lf 7472306008916026) (lf 17071673) (lf 17071673)) (node (lf 65918635) (lf 9023990731434034) (lf 65918635) (lf 65918635)) (lf 220475)))) (node (node (node (node (lf 71303) (lf 211285) (lf 71303) (lf 71303)) (node (lf 23533541003) (lf 14589757504540) (lf 23533541003) (lf 23533541003)) (node (lf 5840189336398889988) (lf 34141699136) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17074789935) (lf 31725246526) (lf 17074789935) (lf 17074789935))) (node (node (lf 37558923) (lf 42807320) (lf 37558923) (lf 37558923)) (node (lf 25681548967) (lf 8737565265909790) (lf 25681548967) (lf 25681548967)) (node (lf 54894281) (lf 15971288404030) (lf 54894281) (lf 54894281)) (lf 33354359)) (node (node (lf 11422413333) (lf 17343529416762) (lf 11422413333) (lf 11422413333)) (node (lf 24340417173) (lf 7260785578898476) (lf 24340417173) (lf 24340417173)) (node (lf 6237280849675981850) (lf 31712663566) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6886012574026480702)) (node (node (lf 25543126158) (lf 8878301950007320) (lf 25543126158) (lf 25543126158)) (node (lf 8740695599) (lf 25011713076) (lf 8740695599) (lf 8740695599)) (node (lf 62245541) (lf 34403319846) (lf 62245541) (lf 62245541)) (lf 212253))) (node (node (node (lf 18094597) (lf 202083) (lf 18094597) (lf 18094597)) (node (lf 6588484109) (lf 17340694551580) (lf 6588484109) (lf 6588484109)) (node (lf 9816541705) (lf 33341632596) (lf 9816541705) (lf 9816541705)) (node (lf 33873457) (lf 32811051116) (lf 33873457) (lf 33873457))) (node (node (lf 45423243) (lf 83484) (lf 45423243) (lf 45423243)) (node (lf 17064495) (lf 8738115021727774) (lf 17064495) (lf 17064495)) (node (lf 6128983214008076308) (lf 9019312169836552) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 6777925770117435448)) (node (node (lf 77335) (lf 17481641819208) (lf 77335) (lf 77335)) (node (lf 5588619561984091158) (lf 6556686083450926) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113365) (lf 16787446984724) (lf 113365) (lf 113365)) (lf 17347443321)) (node (node (lf 13569907237) (lf 7260370577680408) (lf 13569907237) (lf 13569907237)) (node (lf 5733016363415919646) (lf 8739904680926260) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 64868007) (lf 32793749546) (lf 64868007) (lf 64868007)) (lf 204071))) (node (node (node (lf 10231303) (lf 214393) (lf 10231303) (lf 10231303)) (node (lf 16241464267916) (lf 13219120837660) (lf 16241464267916) (lf 16241464267916)) (node (lf 31325522569) (lf 14521860114452) (lf 31325522569) (lf 31325522569)) (lf 6669628066400871474)) (node (node (lf 54353551) (lf 17343522076702) (lf 54353551) (lf 54353551)) (node (lf 15449483827) (lf 8738527338591262) (lf 15449483827) (lf 15449483827)) (node (lf 126681) (lf 19095624716) (lf 126681) (lf 126681)) (lf 32831091)) (node (node (lf 6564361) (lf 11840162641944) (lf 6564361) (lf 6564361)) (node (lf 16257413687) (lf 7471892081439790) (lf 16257413687) (lf 16257413687)) (node (lf 58987) (lf 9023986704902164) (lf 58987) (lf 58987)) (lf 67500737)) (node (node (lf 5299825684776764422) (lf 7260782894543896) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34275686047) (lf 8739492632498230) (lf 34275686047) (lf 34275686047)) (node (lf 29153899) (lf 8316592164207664) (lf 29153899) (lf 29153899)) (lf 219445))) (node (node (node (lf 40178311) (lf 215423) (lf 40178311) (lf 40178311)) (node (lf 14910510631) (lf 65073180) (lf 14910510631) (lf 14910510631)) (node (lf 10622897679) (lf 55403570) (lf 10622897679) (lf 10622897679)) (lf 34021435093)) (node (node (lf 23659616392) (lf 17478949076020) (lf 23659616392) (lf 23659616392)) (node (lf 8527424342803602) (lf 34132786206) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111317) (lf 26343409676) (lf 111317) (lf 111317)) (lf 13378874296035420)) (node (node (lf 15482395) (lf 6766277536267288) (lf 15482395) (lf 15482395)) (node (lf 25684698795) (lf 34136980526) (lf 25684698795) (lf 25684698795)) (node (lf 8530729332999330) (lf 31718430756) (lf 8530729332999330) (lf 8530729332999330)) (lf 198925)) (node (node (lf 61170313) (lf 33862776856) (lf 61170313) (lf 61170313)) (node (lf 33849913) (lf 8739493169369146) (lf 33849913) (lf 33849913)) (node (lf 32823909) (lf 60870712) (lf 32823909) (lf 32823909)) (lf 213313)))) (node (node (node (node (lf 83595) (lf 221525) (lf 83595) (lf 83595)) (node (lf 6556273527833738) (lf 12530044393500) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14595424355460) (lf 8881056097806400) (lf 14595424355460) (lf 14595424355460)) (node (lf 34288279215) (lf 27968708676) (lf 34288279215) (lf 34288279215))) (node (node (lf 40705675) (lf 14594741413912) (lf 40705675) (lf 40705675)) (node (lf 32128196267) (lf 6415534129699870) (lf 32128196267) (lf 32128196267)) (node (lf 43603) (lf 17623358165075) (lf 43603) (lf 43603)) (lf 65400563)) (node (node (lf 24333593235) (lf 51216448) (lf 24333593235) (lf 24333593235)) (node (lf 24340154516) (lf 26888671276) (lf 24340154516) (lf 24340154516)) (node (lf 113307) (lf 9023985899595790) (lf 113307) (lf 113307)) (lf 34560931519)) (node (node (lf 17055257) (lf 6556270813797400) (lf 17055257) (lf 17055257)) (node (lf 17062723119) (lf 25817022516) (lf 17062723119) (lf 17062723119)) (node (lf 118375) (lf 23666909226) (lf 118375) (lf 118375)) (lf 210207))) (node (node (node (lf 37032581) (lf 209257) (lf 37032581) (lf 37032581)) (node (lf 23801976485) (lf 13218315528220) (lf 23801976485) (lf 23801976485)) (node (lf 11964549641) (lf 34156379256) (lf 11964549641) (lf 11964549641)) (node (lf 28627505) (lf 7331843934292030) (lf 28627505) (lf 28627505))) (node (node (lf 10615528967) (lf 28505319452) (lf 10615528967) (lf 10615528967)) (node (lf 25950510765) (lf 6767927609027614) (lf 25950510765) (lf 25950510765)) (node (lf 7755433910044820) (lf 25537051656) (lf 7755433910044820) (lf 7755433910044820)) (lf 33485089513)) (node (node (lf 14433815) (lf 65111672) (lf 14433815) (lf 14433815)) (node (lf 25683644055) (lf 8738117169211438) (lf 25683644055) (lf 25683644055)) (node (lf 65119) (lf 31177363476) (lf 65119) (lf 65119)) (lf 17347441217)) (node (node (lf 47536805) (lf 6556820569615384) (lf 47536805) (lf 47536805)) (node (lf 34276212411) (lf 6768205708162102) (lf 34276212411) (lf 34276212411)) (node (lf 31773287) (lf 23936918576) (lf 31773287) (lf 31773287)) (lf 199979))) (node (node (node (lf 43848327) (lf 199555) (lf 43848327) (lf 43848327)) (node (lf 6589011495) (lf 17067426214940) (lf 6589011495) (lf 6589011495)) (node (lf 8177095005538440) (lf 14523743364132) (lf 8177095005538440) (lf 8177095005538440)) (lf 65922739)) (node (node (lf 27824823943) (lf 51206188) (lf 27824823943) (lf 27824823943)) (node (lf 5516420955310679586) (lf 25811255326) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108183) (lf 22048425996) (lf 108183) (lf 108183)) (lf 66451187)) (node (node (lf 5047131659050690568) (lf 12802238986264) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16255314457) (lf 8738941802938414) (lf 16255314457) (lf 16255314457)) (node (lf 124645) (lf 8315216164049956) (lf 124645) (lf 124645)) (lf 199939)) (node (node (lf 48057991) (lf 8949632767390744) (lf 48057991) (lf 48057991)) (node (lf 34275679903) (lf 33333768246) (lf 34275679903) (lf 34275679903)) (node (lf 28087851) (lf 17616110383154) (lf 28087851) (lf 28087851)) (lf 219447))) (node (node (node (lf 70277) (lf 20418672664) (lf 70277) (lf 70277)) (node (lf 14914706983) (lf 17344989535260) (lf 14914706983) (lf 14914706983)) (node (lf 28105873039) (lf 48696) (lf 28105873039) (lf 28105873039)) (lf 33484556981)) (node (node (lf 27963496584) (lf 13770115551286) (lf 27963496584) (lf 27963496584)) (node (lf 15718443571) (lf 8953894180286494) (lf 15718443571) (lf 15718443571)) (node (lf 127705) (lf 31980575756) (lf 127705) (lf 127705)) (lf 34560407277)) (node (node (lf 49100435) (lf 7469964983286808) (lf 49100435) (lf 49100435)) (node (lf 33737762475) (lf 8740316192483374) (lf 33737762475) (lf 33737762475)) (node (lf 27576869) (lf 9023439096567844) (lf 27576869) (lf 27576869)) (lf 208141)) (node (node (lf 31182112904) (lf 8881050729097240) (lf 31182112904) (lf 31182112904)) (node (lf 50691248) (lf 34140126266) (lf 50691248) (lf 50691248)) (node (lf 34019330733) (lf 67174456) (lf 34019330733) (lf 34019330733)) (lf 222127))))) (node (node (node (node (node (lf 5639) (lf 211273) (lf 5639) (lf 5639)) (node (lf 14376786475) (lf 12390725860380) (lf 14376786475) (lf 14376786475)) (node (lf 38467) (lf 26893914176) (lf 38467) (lf 38467)) (node (lf 17349179197612) (lf 17618526308408) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 103049) (lf 12391423174680) (lf 103049) (lf 103049)) (node (lf 25682075307) (lf 17488603052060) (lf 25682075307) (lf 25682075307)) (node (lf 16383207118022) (lf 55412804) (lf 16383207118022) (lf 16383207118022)) (lf 8883537143515348)) (node (node (lf 40708755) (lf 17480967322678) (lf 40708755) (lf 40708755)) (node (lf 15718443557) (lf 7471479496140844) (lf 15718443557) (lf 15718443557)) (node (lf 47691) (lf 22854259726) (lf 47691) (lf 47691)) (lf 17626208790748)) (node (node (lf 81439) (lf 6345027140737048) (lf 81439) (lf 81439)) (node (lf 17205014647962) (lf 6556824327711796) (lf 17205014647962) (lf 17205014647962)) (node (lf 26511909) (lf 43544614) (lf 26511909) (lf 26511909)) (lf 206095))) (node (node (node (lf 68101) (lf 210267) (lf 68101) (lf 68101)) (node (lf 88621) (lf 12530312829980) (lf 88621) (lf 88621)) (node (lf 20746823) (lf 28506630216) (lf 20746823) (lf 20746823)) (node (lf 17486885526702) (lf 31193092176) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 7118946179815563) (lf 26213891100) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32128196239) (lf 8878440194268190) (lf 32128196239) (lf 32128196239)) (node (lf 124627) (lf 19094576136) (lf 124627) (lf 124627)) (lf 64874167)) (node (node (lf 28635902613) (lf 17343120734272) (lf 28635902613) (lf 28635902613)) (node (lf 32796657812) (lf 34136456236) (lf 32796657812) (lf 32796657812)) (node (lf 104091) (lf 22855832596) (lf 104091) (lf 104091)) (lf 34291441343)) (node (node (lf 22051) (lf 8737701899557912) (lf 22051) (lf 22051)) (node (lf 8471207455) (lf 8950048842350644) (lf 8471207455) (lf 8471207455)) (node (lf 62771943) (lf 44593194) (lf 62771943) (lf 62771943)) (lf 199973))) (node (node (node (lf 43326085) (lf 218023) (lf 43326085) (lf 43326085)) (node (lf 31855040141) (lf 17478939338780) (lf 31855040141) (lf 31855040141)) (node (lf 5912387943877872648) (lf 14519709476872) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33858097) (lf 8601230923323460) (lf 33858097) (lf 33858097))) (node (node (lf 41754251) (lf 12528863702046) (lf 41754251) (lf 41754251)) (node (lf 50684589) (lf 8878989950086174) (lf 50684589) (lf 50684589)) (node (lf 61017) (lf 31979527176) (lf 61017) (lf 61017)) (lf 17625670871272)) (node (node (lf 41758355) (lf 17345813477460) (lf 41758355) (lf 41758355)) (node (lf 16929599868054) (lf 7260510969424942) (lf 16929599868054) (lf 16929599868054)) (node (lf 57782480) (lf 8386957150813204) (lf 57782480) (lf 57782480)) (lf 33878593)) (node (node (lf 8034429470852228) (lf 7471614250740760) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34276212399) (lf 7050093003833398) (lf 34276212399) (lf 34276212399)) (node (lf 33481412297) (lf 26352846896) (lf 33481412297) (lf 33481412297)) (lf 198961))) (node (node (node (lf 43855495) (lf 215421) (lf 43855495) (lf 43855495)) (node (lf 6589009423) (lf 17068231524380) (lf 6589009423) (lf 6589009423)) (node (lf 28089931) (lf 16246159497252) (lf 28089931) (lf 28089931)) (lf 16808995413)) (node (node (lf 46472841) (lf 17340704815150) (lf 46472841) (lf 46472841)) (node (lf 32664021683) (lf 8950045889560606) (lf 32664021683) (lf 32664021683)) (node (lf 111193) (lf 22853735436) (lf 111193) (lf 111193)) (lf 66975419)) (node (node (lf 14863981684872) (lf 17337741752344) (lf 14863981684872) (lf 14863981684872)) (node (lf 10985779033827352) (lf 8739491558756398) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 118467) (lf 43020324) (lf 118467) (lf 118467)) (lf 220075)) (node (node (lf 61165221) (lf 8879676339552280) (lf 61165221) (lf 61165221)) (node (lf 8950050333482142) (lf 7050093540704314) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 65920747) (lf 34406465586) (lf 65920747) (lf 65920747)) (lf 212283)))) (node (node (node (node (lf 75397) (lf 215375) (lf 75397) (lf 75397)) (node (lf 5372024290913567754) (lf 13765120637980) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 100933) (lf 28504533056) (lf 100933) (lf 100933)) (node (lf 33349199) (lf 17624968783928) (lf 33349199) (lf 33349199))) (node (node (lf 11278859) (lf 13426107645976) (lf 11278859) (lf 11278859)) (node (lf 23802498703) (lf 7048715393062942) (lf 23802498703) (lf 23802498703)) (node (lf 16383071587470) (lf 62498414) (lf 16383071587470) (lf 16383071587470)) (lf 8883330578753716)) (node (node (lf 11416119827) (lf 51213370) (lf 11416119827) (lf 11416119827)) (node (lf 10844765592773652) (lf 8738254339730476) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 63059) (lf 26343933966) (lf 63059) (lf 63059)) (lf 130687)) (node (node (lf 21381065870) (lf 7259820821862424) (lf 21381065870) (lf 21381065870)) (node (lf 8740697647) (lf 8878992902876212) (lf 8740697647) (lf 8740697647)) (node (lf 61196965) (lf 31182082086) (lf 61196965) (lf 61196965)) (lf 214297))) (node (node (node (lf 18092549) (lf 220075) (lf 18092549) (lf 18092549)) (node (lf 6051088909) (lf 14179586563100) (lf 6051088909) (lf 6051088909)) (node (lf 8106588688450694) (lf 8954174695340104) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33873513) (lf 32004693096) (lf 33873513) (lf 33873513))) (node (node (lf 18420581274628) (lf 26222821404) (lf 18420581274628) (lf 18420581274628)) (node (lf 8386960926004366) (lf 6767790170073118) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6128983214411523140) (lf 22315813896) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 127609)) (node (node (lf 14592728181394) (lf 52528712) (lf 14592728181394) (lf 14592728181394)) (node (lf 8470160935) (lf 8953896059334700) (lf 8470160935) (lf 8470160935)) (node (lf 32815701) (lf 23929578516) (lf 32815701) (lf 32815701)) (lf 17626476174526)) (node (node (lf 87715) (lf 6556683130660888) (lf 87715) (lf 87715)) (node (lf 17062194735) (lf 33333243956) (lf 17062194735) (lf 17062194735)) (node (lf 64872167) (lf 31183130666) (lf 64872167) (lf 64872167)) (lf 197927))) (node (node (node (lf 51726981) (lf 203659) (lf 51726981) (lf 51726981)) (node (lf 12117892221068) (lf 17066889341980) (lf 12117892221068) (lf 12117892221068)) (node (lf 31325523593) (lf 55382024) (lf 31325523593) (lf 31325523593)) (node (lf 12956659812966448) (lf 9023998516062316) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 45948551) (lf 14594742986782) (lf 45948551) (lf 45948551)) (node (lf 91699) (lf 25005945886) (lf 91699) (lf 91699)) (node (lf 6165082517612825622) (lf 7331424369671176) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17625670340824)) (node (node (lf 6414433838244998) (lf 17488612752508) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664855577) (lf 6768204634420270) (lf 7664855577) (lf 7664855577)) (node (lf 52837) (lf 8601224480872468) (lf 52837) (lf 52837)) (lf 34560930497)) (node (node (lf 10351222040579618) (lf 6768201681630232) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 34275686071) (lf 8879680366084150) (lf 34275686071) (lf 34275686071)) (node (lf 65393353) (lf 31990012976) (lf 65393353) (lf 65393353)) (lf 199987))) (node (node (node (lf 18145165446148) (lf 210303) (lf 18145165446148) (lf 18145165446148)) (node (lf 14911036943) (lf 17069305270300) (lf 14911036943) (lf 14911036943)) (node (lf 106063) (lf 16383598976038) (lf 106063) (lf 106063)) (lf 6705586425683814452)) (node (node (lf 54860425) (lf 13218341486644) (lf 54860425) (lf 54860425)) (node (lf 8527424343074466) (lf 28495620126) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 31765065) (lf 23927481356) (lf 31765065) (lf 31765065)) (lf 129661)) (node (node (lf 8141339) (lf 6344065068055576) (lf 8141339) (lf 8141339)) (node (lf 11056284949042202) (lf 28499814446) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 120483) (lf 26349701156) (lf 120483) (lf 120483)) (lf 204041)) (node (node (lf 46484105) (lf 27688737816) (lf 46484105) (lf 46484105)) (node (lf 17071665) (lf 8738943413551162) (lf 17071665) (lf 17071665)) (node (lf 61707947) (lf 49839160) (lf 61707947) (lf 61707947)) (lf 197951)))) (node (node (node (node (lf 75399) (lf 212309) (lf 75399) (lf 75399)) (node (lf 31587130027) (lf 17063668104220) (lf 31587130027) (lf 31587130027)) (node (lf 11406619796866052) (lf 8880643780942912) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 34288293583) (lf 31993683006) (lf 34288293583) (lf 34288293583))) (node (node (lf 40704651) (lf 39880216) (lf 40704651) (lf 40704651)) (node (lf 23533014671) (lf 8878302755313694) (lf 23533014671) (lf 23533014671)) (node (lf 54894281) (lf 16383605267518) (lf 54894281) (lf 54894281)) (lf 31780407)) (node (node (lf 11416119813) (lf 17479754382394) (lf 11416119813) (lf 11416119813)) (node (lf 32930883237) (lf 8738529217639468) (lf 32930883237) (lf 32930883237)) (node (lf 113363) (lf 31981100046) (lf 113363) (lf 113363)) (lf 6886012573489609790)) (node (node (lf 13078081645710) (lf 8948670694709272) (lf 13078081645710) (lf 13078081645710)) (node (lf 8740695583) (lf 8879267780785204) (lf 8740695583) (lf 8740695583)) (node (lf 64342725) (lf 8386959566732326) (lf 64342725) (lf 64342725)) (lf 215325))) (node (node (node (lf 9710085) (lf 207203) (lf 9710085) (lf 9710085)) (node (lf 14642600485) (lf 17478134029340) (lf 14642600485) (lf 14642600485)) (node (lf 14114132551) (lf 33878505556) (lf 14114132551) (lf 14114132551)) (node (lf 29139505) (lf 34421669996) (lf 29139505) (lf 29139505))) (node (node (lf 45423237) (lf 34332) (lf 45423237) (lf 45423237)) (node (lf 17064493) (lf 8878852511131678) (lf 17064493) (lf 17064493)) (node (lf 29718055573) (lf 23926432776) (lf 29718055573) (lf 29718055573)) (lf 6777925770117427256)) (node (node (lf 8139287) (lf 54101582) (lf 8139287) (lf 8139287)) (node (lf 5588619149531696150) (lf 6767792317556782) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 129757) (lf 17612083851284) (lf 129757) (lf 129757)) (lf 33881725)) (node (node (lf 10277415978025988) (lf 8738114216421400) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 25954186935) (lf 8883528388374580) (lf 25954186935) (lf 25954186935)) (node (lf 60657319) (lf 34404368426) (lf 60657319) (lf 60657319)) (lf 207143))) (node (node (node (lf 18632199) (lf 215971) (lf 18632199) (lf 18632199)) (node (lf 16241060825228) (lf 48788508) (lf 16241060825228) (lf 16241060825228)) (node (lf 31329723081) (lf 14522128550932) (lf 31329723081) (lf 31329723081)) (lf 64875251)) (node (node (lf 23529856651) (lf 17475986540062) (lf 23529856651) (lf 23529856651)) (node (lf 7933290003) (lf 8879264827995166) (lf 7933290003) (lf 7933290003)) (node (lf 111255) (lf 19900934156) (lf 111255) (lf 111255)) (lf 32831035)) (node (node (lf 14955029) (lf 11977602119704) (lf 14955029) (lf 14955029)) (node (lf 16255315481) (lf 8738529486074926) (lf 16255315481) (lf 16255315481)) (node (lf 6381115388755739682) (lf 22323153956) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 67498689)) (node (node (lf 48062119) (lf 7471889128649752) (lf 48062119) (lf 48062119)) (node (lf 25683648159) (lf 8880230121902134) (lf 25683648159) (lf 25683648159)) (node (lf 28628523) (lf 9020691928090672) (lf 28628523) (lf 28628523)) (lf 210231))) (node (node (node (lf 70279) (lf 217471) (lf 70279) (lf 70279)) (node (lf 14914706987) (lf 66123804) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485732934) (lf 16383602121778) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32947153589)) (node (node (lf 27954583688) (lf 13425310200886) (lf 27954583688) (lf 27954583688)) (node (lf 92725) (lf 8740314044999710) (lf 92725) (lf 92725)) (node (lf 65385173) (lf 27954028556) (lf 65385173) (lf 65385173)) (lf 13378874296031324)) (node (node (lf 41760403) (lf 7047752515075096) (lf 41760403) (lf 41760403)) (node (lf 25684694683) (lf 8739903875619886) (lf 25684694683) (lf 25684694683)) (node (lf 28627557) (lf 31986867236) (lf 28627557) (lf 28627557)) (lf 199949)) (node (node (lf 23665920136) (lf 34131213336) (lf 23665920136) (lf 23665920136)) (node (lf 33849905) (lf 28502960186) (lf 33849905) (lf 33849905)) (node (lf 28625453) (lf 61921336) (lf 28625453) (lf 28625453)) (lf 215361)))) (node (node (node (node (lf 99979) (lf 210263) (lf 99979) (lf 99979)) (node (lf 8245948290520738) (lf 45111324) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 15694935983236) (lf 8951424842508352) (lf 15694935983236) (lf 15694935983236)) (node (lf 17486886587598) (lf 31189946436) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 44899979) (lf 17068642594840) (lf 44899979) (lf 44899979)) (node (lf 32123999887) (lf 6556271619103774) (lf 32123999887) (lf 32123999887)) (node (lf 58963) (lf 16386966215788) (lf 58963) (lf 58963)) (lf 66974455)) (node (node (lf 28628560531) (lf 14182024780864) (lf 28628560531) (lf 28628560531)) (node (lf 32796664996) (lf 27693980716) (lf 32796664996) (lf 32796664996)) (node (lf 108235) (lf 22050523156) (lf 108235) (lf 108235)) (lf 34560929519)) (node (node (lf 17054233) (lf 6767377047903256) (lf 17054233) (lf 17054233)) (node (lf 17062723103) (lf 7261198969503796) (lf 17062723103) (lf 17062723103)) (node (lf 29151847) (lf 8174891796815914) (lf 29151847) (lf 29151847)) (lf 217375))) (node (node (node (lf 39129733) (lf 205711) (lf 39129733) (lf 39129733)) (node (lf 23801976461) (lf 47212572) (lf 23801976461) (lf 23801976461)) (node (lf 14112033289) (lf 34157427836) (lf 14112033289) (lf 14112033289)) (node (lf 33872433) (lf 8176268870715454) (lf 33872433) (lf 33872433))) (node (node (lf 10615537167) (lf 33337176092) (lf 10615537167) (lf 10615537167)) (node (lf 46489261) (lf 7049402587835422) (lf 46489261) (lf 46489261)) (node (lf 8600134121530516) (lf 26342361096) (lf 8600134121530516) (lf 8600134121530516)) (lf 34559356649)) (node (node (lf 40185491) (lf 66143868) (lf 40185491) (lf 40185491)) (node (lf 33201942183) (lf 8878854658615342) (lf 33201942183) (lf 33201942183)) (node (lf 48671) (lf 31714236436) (lf 48671) (lf 48671)) (lf 33881665)) (node (node (lf 45435525) (lf 6767926803721240) (lf 45435525) (lf 45435525)) (node (lf 25954184879) (lf 25012237366) (lf 25954184879) (lf 25954184879)) (node (lf 27577929) (lf 46166064) (lf 27577929) (lf 27577929)) (lf 203051))) (node (node (node (lf 52236935) (lf 201607) (lf 52236935) (lf 52236935)) (node (lf 8468586027) (lf 17342305170460) (lf 8468586027) (lf 8468586027)) (node (lf 8177644761352328) (lf 43034148) (lf 8177644761352328) (lf 8177644761352328)) (lf 8813030826419378)) (node (node (lf 27829026447) (lf 12392902453294) (lf 27829026447) (lf 27829026447)) (node (lf 5516420680164066322) (lf 7261196016713758) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126663) (lf 6907425731921932) (lf 126663) (lf 126663)) (lf 66451179)) (node (node (lf 20574972553) (lf 13214557419544) (lf 20574972553) (lf 20574972553)) (node (lf 16257413657) (lf 8879679292342318) (lf 16257413657) (lf 16257413657)) (node (lf 117443) (lf 23665336356) (lf 117443) (lf 117443)) (lf 201987)) (node (node (lf 60649127) (lf 25809682456) (lf 60649127) (lf 60649127)) (node (lf 6768549873409182) (lf 33870641206) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 62773995) (lf 25548061746) (lf 62773995) (lf 62773995)) (lf 220471))) (node (node (node (lf 40178309) (lf 26212317208) (lf 40178309) (lf 40178309)) (node (lf 14910508559) (lf 17482429013020) (lf 14910508559) (lf 14910508559)) (node (lf 32132931271) (lf 25523158072) (lf 32132931271) (lf 32132931271)) (lf 33484548789)) (node (node (lf 75283) (lf 51211318) (lf 75283) (lf 75283)) (node (lf 7126927893) (lf 8954169058195486) (lf 7126927893) (lf 7126927893)) (node (lf 111257) (lf 32785885196) (lf 111257) (lf 111257)) (lf 34560404205)) (node (node (lf 49100427) (lf 8736602387921944) (lf 49100427) (lf 49100427)) (node (lf 13081846043802) (lf 8951422426589230) (lf 13081846043802) (lf 13081846043802)) (node (lf 28625477) (lf 9023988852385828) (lf 28625477) (lf 28625477)) (lf 197903)) (node (node (lf 31184735368) (lf 8883524630278168) (lf 31184735368) (lf 31184735368)) (node (lf 67207870) (lf 8740317803096122) (lf 67207870) (lf 67207870)) (node (lf 33885115620) (lf 13494536666168) (lf 33885115620) (lf 33885115620)) (lf 200005))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214345) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5370334616419582986) (lf 12528165338140) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101059) (lf 8739493974675520) (lf 101059) (lf 101059)) (node (lf 33885112492) (lf 17623358165048) (lf 33885112492) (lf 33885112492))) (node (node (lf 52769417) (lf 12528862129176) (lf 52769417) (lf 52769417)) (node (lf 23802500751) (lf 6345027946043422) (lf 23802500751) (lf 23802500751)) (node (lf 14321487285390) (lf 60925544) (lf 14321487285390) (lf 14321487285390)) (lf 8883537143515316)) (node (node (lf 47000211) (lf 13219146793018) (lf 47000211) (lf 47000211)) (node (lf 15718443541) (lf 8738116900775980) (lf 15718443541) (lf 15718443541)) (node (lf 63069) (lf 23659569166) (lf 63069) (lf 63069)) (lf 17626208786652)) (node (node (lf 16530959) (lf 6415395885439000) (lf 16530959) (lf 16530959)) (node (lf 8809174868251802) (lf 24474840116) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 62247653) (lf 25544916006) (lf 62247653) (lf 62247653)) (lf 212243))) (node (node (node (lf 3412485) (lf 212315) (lf 3412485) (lf 3412485)) (node (lf 6588487205) (lf 12805191785500) (lf 6588487205) (lf 6588487205)) (node (lf 54366919) (lf 33338486856) (lf 54366919) (lf 54366919)) (node (lf 29153897) (lf 31729965136) (lf 29153897) (lf 29153897))) (node (node (lf 72205) (lf 24470383644) (lf 72205) (lf 72205)) (node (lf 6697148857535630) (lf 8948808938970142) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 108179) (lf 19899885576) (lf 108179) (lf 108179)) (lf 66973415)) (node (node (lf 28635900549) (lf 17343530989632) (lf 28635900549) (lf 28635900549)) (node (lf 93751) (lf 8739903607184428) (lf 93751) (lf 93751)) (node (lf 128667) (lf 23661142036) (lf 128667) (lf 128667)) (lf 17626477227246)) (node (node (lf 26147) (lf 8878439388961816) (lf 26147) (lf 26147)) (node (lf 17062196783) (lf 26890768436) (lf 17062196783) (lf 17062196783)) (node (lf 64869095) (lf 25545964586) (lf 64869095) (lf 64869095)) (lf 202021))) (node (node (node (lf 51714693) (lf 219505) (lf 51714693) (lf 51714693)) (node (lf 23801973389) (lf 12806265531420) (lf 23801973389) (lf 23801973389)) (node (lf 5912387943877871624) (lf 14522125405192) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12956659814027344) (lf 8389851421921360) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 45948555) (lf 13424767036446) (lf 45948555) (lf 45948555)) (node (lf 90797) (lf 8949358694788126) (lf 90797) (lf 90797)) (node (lf 45591) (lf 32784836616) (lf 45591) (lf 45591)) (lf 17625670871256)) (node (node (lf 48049811) (lf 17483252431956) (lf 48049811) (lf 48049811)) (node (lf 16930540702870) (lf 8738254608165934) (lf 16930540702870) (lf 16930540702870)) (node (lf 67221720) (lf 8598063384919060) (lf 67221720) (lf 67221720)) (lf 67501821)) (node (node (lf 85543) (lf 8738251655375896) (lf 85543) (lf 85543)) (node (lf 34276212383) (lf 25817546806) (lf 34276212383) (lf 34276212383)) (node (lf 65393383) (lf 27963465776) (lf 65393383) (lf 65393383)) (lf 201009))) (node (node (node (lf 52252295) (lf 217469) (lf 52252295) (lf 52252295)) (node (lf 14911036967) (lf 17343110479900) (lf 14911036967) (lf 14911036967)) (node (lf 20747787) (lf 16383598451748) (lf 20747787) (lf 20747787)) (lf 16808995381)) (node (node (lf 54861449) (lf 17343526271022) (lf 54861449) (lf 54861449)) (node (lf 25146779283) (lf 26885001246) (lf 25146779283) (lf 25146779283)) (node (lf 23374409) (lf 8315212942824460) (lf 23374409) (lf 23374409)) (lf 65922747)) (node (node (lf 29031214216) (lf 17475181230104) (lf 29031214216) (lf 29031214216)) (node (lf 95803) (lf 8880229048160302) (lf 95803) (lf 95803)) (node (lf 118435) (lf 16377276035108) (lf 118435) (lf 118435)) (lf 198921)) (node (node (lf 46485129) (lf 8950045084254232) (lf 46485129) (lf 46485129)) (node (lf 8949980942916766) (lf 25818595386) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62772939) (lf 8386961177345074) (lf 62772939) (lf 62772939)) (lf 215355)))) (node (node (node (node (lf 83589) (lf 216399) (lf 83589) (lf 83589)) (node (lf 5372024291182003210) (lf 41434140) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 13578310213) (lf 33336389696) (lf 13578310213) (lf 13578310213)) (node (lf 33349167) (lf 26356516926) (lf 33349167) (lf 33349167))) (node (node (lf 11279883) (lf 13770107686936) (lf 11279883) (lf 11279883)) (node (lf 32128197295) (lf 23126890526) (lf 32128197295) (lf 32128197295)) (node (lf 107089) (lf 64071284) (lf 107089) (lf 107089)) (lf 8883537139837108)) (node (node (lf 7121154581) (lf 14594750326842) (lf 7121154581) (lf 7121154581)) (node (lf 10844765189326868) (lf 8949360573836332) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 63051) (lf 27954552846) (lf 63051) (lf 63051)) (lf 6886012574028586078)) (node (node (lf 25543128214) (lf 7470927055968280) (lf 25543128214) (lf 25543128214)) (node (lf 8740697631) (lf 8949361647578164) (lf 8740697631) (lf 8740697631)) (node (lf 64346853) (lf 31718955046) (lf 64346853) (lf 64346853)) (lf 217369))) (node (node (node (lf 5511685) (lf 197987) (lf 5511685) (lf 5511685)) (node (lf 14641550885) (lf 14591904996380) (lf 14641550885) (lf 14641550885)) (node (lf 102985) (lf 28508203086) (lf 102985) (lf 102985)) (node (lf 29151825) (lf 34420621416) (lf 29151825) (lf 29151825))) (node (node (lf 18422728758276) (lf 26894700572) (lf 18422728758276) (lf 18422728758276)) (node (lf 90673) (lf 24200636446) (lf 90673) (lf 90673)) (node (lf 6128138514200037396) (lf 22852686856) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 16271069753)) (node (node (lf 14592727393412) (lf 14595423774792) (lf 14592727393412) (lf 14592727393412)) (node (lf 5586648824694721558) (lf 8954170937243692) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 24422941) (lf 8597238751192084) (lf 24422941) (lf 24422941)) (lf 17557085609150)) (node (node (lf 91811) (lf 6767789364766744) (lf 91811) (lf 91811)) (node (lf 17062194719) (lf 33870116916) (lf 17062194719) (lf 17062194719)) (node (lf 62770887) (lf 31720003626) (lf 62770887) (lf 62770887)) (lf 200999))) (node (node (node (lf 3936775) (lf 211321) (lf 3936775) (lf 3936775)) (node (lf 16241464267940) (lf 17341768297500) (lf 16241464267940) (lf 16241464267940)) (node (lf 31327621829) (lf 55384076) (lf 31327621829) (lf 31327621829)) (lf 12956659544530992)) (node (node (lf 45956751) (lf 17068644167710) (lf 45956751) (lf 45956751)) (node (lf 7933291059) (lf 7260783699850270) (lf 7933291059) (lf 7933291059)) (node (lf 111315) (lf 8175849306094600) (lf 111315) (lf 111315)) (lf 128635)) (node (node (lf 78361) (lf 17488621141116) (lf 78361) (lf 78361)) (node (lf 16255315509) (lf 7049679613228078) (lf 16255315509) (lf 16255315509)) (node (lf 54887) (lf 9023436949084180) (lf 54887) (lf 54887)) (lf 67501761)) (node (node (lf 10351220965000198) (lf 7049676660438040) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25684696735) (lf 8950049110786102) (lf 25684696735) (lf 25684696735)) (node (lf 17073763371208) (lf 32795322416) (lf 17073763371208) (lf 17073763371208)) (lf 212277))) (node (node (node (lf 9293625257364484) (lf 211867) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8468059687) (lf 54041628) (lf 8468059687) (lf 8468059687)) (node (lf 10892383759) (lf 55399466) (lf 10892383759) (lf 10892383759)) (lf 34022484723)) (node (node (lf 54878861) (lf 17066632212532) (lf 54878861) (lf 54878861)) (node (lf 8527149196461202) (lf 33327476766) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 23368217) (lf 36728844) (lf 23368217) (lf 23368217)) (lf 6849983639570143324)) (node (node (lf 7616019) (lf 6414433812757528) (lf 7616019) (lf 7616019)) (node (lf 11056284544029722) (lf 33331671086) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 124611) (lf 27960320036) (lf 124611) (lf 124611)) (lf 206089)) (node (node (lf 61170341) (lf 28494047256) (lf 61170341) (lf 61170341)) (node (lf 33849919) (lf 8879680902955066) (lf 33849919) (lf 33849919)) (node (lf 121453) (lf 51415096) (lf 121453) (lf 121453)) (lf 209815)))) (node (node (node (node (lf 99975) (lf 214357) (lf 99975) (lf 99975)) (node (lf 25144153739) (lf 17338547059740) (lf 25144153739) (lf 25144153739)) (node (lf 30791799493) (lf 8951012525644864) (lf 30791799493) (lf 30791799493)) (node (lf 34288293551) (lf 32798992446) (lf 34288293551) (lf 34288293551))) (node (node (lf 44898955) (lf 51195928) (lf 44898955) (lf 44898955)) (node (lf 32123999911) (lf 8948671500015646) (lf 32123999911) (lf 32123999911)) (node (lf 107215) (lf 16386402865235) (lf 107215) (lf 107215)) (lf 31254071)) (node (node (lf 11422415381) (lf 17480968371258) (lf 11422415381) (lf 11422415381)) (node (lf 32930883221) (lf 8949635451745324) (lf 32930883221) (lf 32930883221)) (node (lf 113355) (lf 32786409486) (lf 113355) (lf 113355)) (lf 34560931575)) (node (node (lf 8141337) (lf 6345164579691544) (lf 8141337) (lf 8141337)) (node (lf 17062723127) (lf 8949636525487156) (lf 17062723127) (lf 17062723127)) (node (lf 64342693) (lf 9023576803957798) (lf 64342693) (lf 64342693)) (lf 218397))) (node (node (node (lf 18098693) (lf 209251) (lf 18098693) (lf 18098693)) (node (lf 14642600461) (lf 12531118139420) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 34146942036) (lf 14114132549) (lf 14114132549)) (node (lf 33872489) (lf 34422194286) (lf 33872489) (lf 33872489))) (node (node (lf 23122482308) (lf 99868) (lf 23122482308) (lf 23122482308)) (node (lf 20899323730988) (lf 8949221255833630) (lf 20899323730988) (lf 20899323730988)) (node (lf 32939281045) (lf 35680264) (lf 32939281045) (lf 32939281045)) (lf 6777925770114281528)) (node (node (lf 14430743) (lf 55658068) (lf 14430743) (lf 14430743)) (node (lf 5588619561984085014) (lf 7049267296364590) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 66435797) (lf 25540197396) (lf 66435797) (lf 66435797)) (lf 17347443265)) (node (node (lf 10280714512909316) (lf 8878851705825304) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954186927) (lf 8953897133076532) (lf 25954186927) (lf 25954186927)) (node (lf 8671741968485542) (lf 8386960103603242) (lf 8671741968485542) (lf 8671741968485542)) (lf 208167))) (node (node (node (lf 37556871) (lf 219513) (lf 37556871) (lf 37556871)) (node (lf 16241464264844) (lf 14181197181980) (lf 16241464264844) (lf 16241464264844)) (node (lf 8177645701663940) (lf 14523739169812) (lf 8177645701663940) (lf 8177645701663940)) (lf 65923827)) (node (node (lf 27824823947) (lf 17475986556446) (lf 27824823947) (lf 27824823947)) (node (lf 15450533427) (lf 8949633572697118) (lf 15450533427) (lf 15450533427)) (node (lf 108231) (lf 5992632050796556) (lf 108231) (lf 108231)) (lf 33355323)) (node (node (lf 7656974857) (lf 12389920552984) (lf 7656974857) (lf 7656974857)) (node (lf 8739121689) (lf 25815449646) (lf 8739121689) (lf 8739121689)) (node (lf 118501) (lf 6204153822991396) (lf 118501) (lf 118501)) (lf 17695063011520)) (node (node (lf 45960839) (lf 8738526533284888) (lf 45960839) (lf 45960839)) (node (lf 34275684015) (lf 8950598866604086) (lf 34275684015) (lf 34275684015)) (node (lf 29152811) (lf 9023578146135088) (lf 29152811) (lf 29152811)) (lf 213303))) (node (node (node (lf 40178311) (lf 219519) (lf 40178311) (lf 40178311)) (node (lf 14910510607) (lf 66649116) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732878) (lf 42552) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34022484693)) (node (node (lf 27963497612) (lf 13218609922102) (lf 27963497612) (lf 27963497612)) (node (lf 7664330277) (lf 8881051534403614) (lf 7664330277) (lf 7664330277)) (node (lf 56994457) (lf 31175266316) (lf 56994457) (lf 56994457)) (lf 13378667733375068)) (node (node (lf 41760395) (lf 21246262296) (lf 41760395) (lf 41760395)) (node (lf 33738815147) (lf 8880641365023790) (lf 33738815147) (lf 33738815147)) (node (lf 30724709) (lf 32792176676) (lf 30724709) (lf 30724709)) (lf 203021)) (node (node (lf 31184735396) (lf 8880638412233752) (lf 31184735396) (lf 31184735396)) (node (lf 11267803901882416) (lf 33334816826) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 32823853) (lf 62446648) (lf 32823853) (lf 32823853)) (lf 217409)))) (node (node (node (node (lf 83603) (lf 213335) (lf 83603) (lf 83603)) (node (lf 8245123388097674) (lf 17065547159580) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632260609156) (lf 8883529998987328) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 17486886587566) (lf 31726819396) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 53288587) (lf 17343520503832) (lf 53288587) (lf 53288587)) (node (lf 25681546895) (lf 6767377853209630) (lf 25681546895) (lf 25681546895)) (node (lf 42515) (lf 17624163474515) (lf 42515) (lf 42515)) (lf 65400551)) (node (node (lf 28635900563) (lf 14594751899712) (lf 28635900563) (lf 28635900563)) (node (lf 32796664980) (lf 28499290156) (lf 32796664980) (lf 32796664980)) (node (lf 128723) (lf 9018489146722324) (lf 128723) (lf 128723)) (lf 34560929471)) (node (node (lf 38671498264) (lf 23393754136) (lf 38671498264) (lf 38671498264)) (node (lf 8471211567) (lf 7472305203609652) (lf 8471211567) (lf 8471211567)) (node (lf 27577895) (lf 8315629286219818) (lf 27577895) (lf 27577895)) (lf 218399))) (node (node (node (lf 43324037) (lf 211313) (lf 43324037) (lf 43324037)) (node (lf 31856089771) (lf 14592710305820) (lf 31856089771) (lf 31856089771)) (node (lf 14114132489) (lf 8883531878035534) (lf 14114132489) (lf 14114132489)) (node (lf 28615217) (lf 8177093504442430) (lf 28615217) (lf 28615217))) (node (node (lf 9502945590383622) (lf 33874049052) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 50684591) (lf 24469072926) (lf 50684591) (lf 50684591)) (node (lf 8599858840176788) (lf 27952979976) (lf 8599858840176788) (lf 8599858840176788)) (lf 34559355625)) (node (node (lf 41759383) (lf 66160252) (lf 41759383) (lf 41759383)) (node (lf 13081309170838) (lf 6556823522405422) (lf 13081309170838) (lf 13081309170838)) (node (lf 67484369) (lf 31982672916) (lf 67484369) (lf 67484369)) (lf 33880697)) (node (node (lf 47532677) (lf 7049401782529048) (lf 47532677) (lf 47532677)) (node (lf 25954184863) (lf 8738530559816758) (lf 25954184863) (lf 25954184863)) (node (lf 31773285) (lf 16241447170096) (lf 31773285) (lf 31773285)) (lf 207147))) (node (node (node (lf 39657095) (lf 211325) (lf 39657095) (lf 39657095)) (node (lf 6589011471) (lf 17479744648220) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663880) (lf 55396388) (lf 8177645701663880) (lf 8177645701663880)) (lf 125557)) (node (node (lf 37558921) (lf 12805219316782) (lf 37558921) (lf 37558921)) (node (lf 25146780339) (lf 7472302250819614) (lf 25146780339) (lf 25146780339)) (node (lf 102039) (lf 8314800625960972) (lf 102039) (lf 102039)) (lf 66451131)) (node (node (lf 20574709896) (lf 39860248) (lf 20574709896) (lf 20574709896)) (node (lf 10981929802819608) (lf 8950048037044270) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 117411) (lf 8315628480913444) (lf 117411) (lf 117411)) (lf 203659)) (node (node (lf 8104935922943110) (lf 7261195211407384) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8950050334534830) (lf 34139077686) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 65919723) (lf 31722100786) (lf 65919723) (lf 65919723)) (lf 198969))) (node (node (node (lf 52761221) (lf 11222520970264) (lf 52761221) (lf 52761221)) (node (lf 5444222897855681550) (lf 17070915889180) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32132931215) (lf 31730751544) (lf 32132931215) (lf 32132931215)) (lf 34021427925)) (node (node (lf 13380115) (lf 14592999467062) (lf 13380115) (lf 13380115)) (node (lf 15717393957) (lf 23398997036) (lf 15717393957) (lf 15717393957)) (node (lf 56988313) (lf 34396504076) (lf 56988313) (lf 56988313)) (lf 34560400093)) (node (node (lf 12803069781130) (lf 8877339877325848) (lf 12803069781130) (lf 12803069781130)) (node (lf 17205419664554) (lf 8883527583068206) (lf 17205419664554) (lf 17205419664554)) (node (lf 28625445) (lf 22860551206) (lf 28625445) (lf 28625445)) (lf 200975)) (node (node (lf 31184734344) (lf 8953893374980120) (lf 31184734344) (lf 31184734344)) (node (lf 34410429616) (lf 8883529193680954) (lf 34410429616) (lf 34410429616)) (node (lf 17349179197612) (lf 16243326221368) (lf 17349179197612) (lf 17349179197612)) (lf 202053))))) (node (node (node (node (node (lf 69253) (lf 216393) (lf 69253) (lf 69253)) (node (lf 5372024291182269986) (lf 12803044293660) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102083) (lf 8950600208781376) (lf 102083) (lf 102083)) (node (lf 122479) (lf 17623895038008) (lf 122479) (lf 122479))) (node (node (lf 71179) (lf 13424765463576) (lf 71179) (lf 71179)) (node (lf 32124526251) (lf 6415396690745374) (lf 32124526251) (lf 32124526251)) (node (lf 16383207117966) (lf 61974124) (lf 16383207117966) (lf 16383207117966)) (lf 8883537143507124)) (node (node (lf 7400970914441363) (lf 13426116558906) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717386773) (lf 6556823253969964) (lf 15717386773) (lf 15717386773)) (node (lf 47643) (lf 23928005646) (lf 47643) (lf 47643)) (lf 17419646130396)) (node (node (lf 5155429569463331854) (lf 6556133374842904) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 97855) (lf 7260511774731316) (lf 97855) (lf 97855)) (node (lf 64344805) (lf 26350225446) (lf 64344805) (lf 64344805)) (lf 198933))) (node (node (node (lf 5509637) (lf 218459) (lf 5509637) (lf 5509637)) (node (lf 6588487181) (lf 13767268129820) (lf 6588487181) (lf 6588487181)) (node (lf 60661447) (lf 33875359816) (lf 60661447) (lf 60661447)) (node (lf 29153873) (lf 31998401616) (lf 29153873) (lf 29153873))) (node (node (lf 6047406597) (lf 26220194844) (lf 6047406597) (lf 6047406597)) (node (lf 8386960926004390) (lf 6415946446563358) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 109141) (lf 22047377416) (lf 109141) (lf 109141)) (lf 66973367)) (node (node (lf 12389946041476) (lf 17480559688768) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664854567) (lf 8951009841290284) (lf 7664854567) (lf 7664854567)) (node (lf 17209452237978) (lf 8597101312237588) (lf 17209452237978) (lf 17209452237978)) (lf 17626477227198)) (node (node (lf 84643) (lf 8948808133663768) (lf 84643) (lf 84643)) (node (lf 17062196767) (lf 8739492364062772) (lf 17062196767) (lf 17062196767)) (node (lf 61198023) (lf 26351274026) (lf 61198023) (lf 61198023)) (lf 207141))) (node (node (node (lf 43330181) (lf 210291) (lf 43330181) (lf 43330181)) (node (lf 31856089765) (lf 13218583964700) (lf 31856089765) (lf 31856089765)) (node (lf 31327621831) (lf 14523736024072) (lf 31327621831) (lf 31327621831)) (node (lf 12956659814027312) (lf 9023585662327912) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 54337163) (lf 41453086) (lf 54337163) (lf 54337163)) (node (lf 50684589) (lf 6768202486936606) (lf 50684589) (lf 50684589)) (node (lf 60999) (lf 34395455496) (lf 60999) (lf 60999)) (lf 17144231350488)) (node (node (lf 41758343) (lf 17350645315704) (lf 41758343) (lf 41758343)) (node (lf 8668436843023510) (lf 8878992097569838) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 67221712) (lf 8600949602963476) (lf 67221712) (lf 67221712)) (lf 34560932545)) (node (node (lf 13838868007) (lf 8878989144779800) (lf 13838868007) (lf 13838868007)) (node (lf 25684700847) (lf 7261199237939254) (lf 25684700847) (lf 25684700847)) (node (lf 61198025) (lf 31184703536) (lf 61198025) (lf 61198025)) (lf 203057))) (node (node (node (lf 6977933276680327) (lf 219517) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8468585999) (lf 17480549957660) (lf 8468585999) (lf 8468585999)) (node (lf 54367883) (lf 28363485222) (lf 54367883) (lf 54367883)) (lf 16271059509)) (node (node (lf 54878863) (lf 17478143769646) (lf 54878863) (lf 54878863)) (node (lf 32664022707) (lf 8880226900676638) (lf 32664022707) (lf 32664022707)) (node (lf 31765077) (lf 23659044876) (lf 31765077) (lf 31765077)) (lf 65918651)) (node (node (lf 29031213192) (lf 6062590089247768) (lf 29031213192) (lf 29031213192)) (node (lf 8471209515) (lf 8950597792862254) (lf 8471209515) (lf 8471209515)) (node (lf 124651) (lf 17614231334948) (lf 124651) (lf 124651)) (lf 200969)) (node (node (lf 61170343) (lf 26883428376) (lf 61170343) (lf 61170343)) (node (lf 98881) (lf 7261199774810170) (lf 98881) (lf 98881)) (node (lf 62772907) (lf 9023440975616050) (lf 62772907) (lf 62772907)) (lf 219451)))) (node (node (node (node (lf 99973) (lf 218447) (lf 99973) (lf 99973)) (node (lf 25144679083) (lf 14177439071260) (lf 25144679083) (lf 25144679083)) (node (lf 11406618186253316) (lf 33873262656) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 29138479) (lf 31188373566) (lf 29138479) (lf 29138479))) (node (node (lf 19682827) (lf 39863832) (lf 19682827) (lf 19682827)) (node (lf 32124526223) (lf 7470927861274654) (lf 32124526223) (lf 32124526223)) (node (lf 21274185) (lf 67217024) (lf 21274185) (lf 21274185)) (lf 126583)) (node (node (lf 11416121877) (lf 17067426214947) (lf 11416121877) (lf 11416121877)) (node (lf 10844765592766484) (lf 25009615916) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 63003) (lf 31175790606) (lf 63003) (lf 63003)) (lf 6886012574028577854)) (node (node (lf 25543128206) (lf 8737564460603416) (lf 25543128206) (lf 25543128206)) (node (lf 17062723131) (lf 6768205439726644) (lf 17062723131) (lf 17062723131)) (node (lf 62245573) (lf 31987391526) (lf 62245573) (lf 62245573)) (lf 211229))) (node (node (node (lf 9705989) (lf 200035) (lf 9705989) (lf 9705989)) (node (lf 14641550861) (lf 17065815596060) (lf 14641550861) (lf 14641550861)) (node (lf 14112034373) (lf 33876932686) (lf 14112034373) (lf 14112034373)) (node (lf 29151793) (lf 32005741676) (lf 29151793) (lf 29151793))) (node (node (lf 9432439138292740) (lf 17948) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 12869165) (lf 7471477617092638) (lf 12869165) (lf 12869165)) (node (lf 6128983214411523092) (lf 23657996296) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 6777925770117435480)) (node (node (lf 14592728181380) (lf 17344202864712) (lf 14592728181380) (lf 14592728181380)) (node (lf 5588619561984091174) (lf 6415948594047022) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32815645) (lf 38826004) (lf 32815645) (lf 32815645)) (lf 131713)) (node (node (lf 84517) (lf 24199063576) (lf 84517) (lf 84517)) (node (lf 17062190623) (lf 34138553396) (lf 17062190623) (lf 17062190623)) (node (lf 62770855) (lf 31988440106) (lf 62770855) (lf 62770855)) (lf 202023))) (node (node (node (lf 10228231) (lf 213369) (lf 10228231) (lf 10228231)) (node (lf 8315629705185420) (lf 17479207775260) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 28104297097) (lf 55385102) (lf 28104297097) (lf 28104297097)) (lf 30729779)) (node (node (lf 54345359) (lf 17339227109406) (lf 54345359) (lf 54345359)) (node (lf 7395894803) (lf 7471889933956126) (lf 7395894803) (lf 7395894803)) (node (lf 111303) (lf 9023572777425928) (lf 111303) (lf 111303)) (lf 33356411)) (node (node (lf 6565385) (lf 10878086297624) (lf 6565385) (lf 6565385)) (node (lf 8739122713) (lf 25010140206) (lf 8739122713) (lf 8739122713)) (node (lf 58983) (lf 9023574388038676) (lf 58983) (lf 58983)) (lf 67500793)) (node (node (lf 10351222038742022) (lf 25004373016) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 34275686063) (lf 26891292726) (lf 34275686063) (lf 34275686063)) (node (lf 120427) (lf 34405941296) (lf 120427) (lf 120427)) (lf 214325))) (node (node (node (lf 18151607897092) (lf 213375) (lf 18151607897092) (lf 18151607897092)) (node (lf 6319525391) (lf 55617564) (lf 6319525391) (lf 6319525391)) (node (lf 14919441935) (lf 55402544) (lf 14919441935) (lf 14919441935)) (lf 33484564149)) (node (node (lf 54878857) (lf 17341510121524) (lf 54878857) (lf 54878857)) (node (lf 8527424074368146) (lf 33864349726) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 31765017) (lf 25538100236) (lf 31765017) (lf 31765017)) (lf 13378874296035436)) (node (node (lf 15481371) (lf 6555171302161432) (lf 15481371) (lf 15481371)) (node (lf 5660817893911712794) (lf 33868544046) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 124579) (lf 31181557796) (lf 124579) (lf 124579)) (lf 208137)) (node (node (lf 61164169) (lf 33325903896) (lf 61164169) (lf 61164169)) (node (lf 17068593) (lf 8950049647657018) (lf 17068593) (lf 17068593)) (node (lf 32823915) (lf 54566968) (lf 32823915) (lf 32823915)) (lf 211265)))) (node (node (node (node (lf 75403) (lf 218453) (lf 75403) (lf 75403)) (node (lf 31590274699) (lf 17475986537500) (lf 31590274699) (lf 31590274699)) (node (lf 15696547384002) (lf 8740318608402496) (lf 15696547384002) (lf 15696547384002)) (node (lf 34288291503) (lf 34409611326) (lf 34288291503) (lf 34288291503))) (node (node (lf 53287563) (lf 14590446446616) (lf 53287563) (lf 53287563)) (node (lf 25681548943) (lf 6345165384997918) (lf 25681548943) (lf 25681548943)) (node (lf 107209) (lf 16386429344872) (lf 107209) (lf 107209)) (lf 33353271)) (node (node (lf 4973805503337735172) (lf 50415168) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32930876053) (lf 25814925356) (lf 32930876053) (lf 32930876053)) (node (lf 128733) (lf 34397028366) (lf 128733) (lf 128733)) (lf 34560931567)) (node (node (lf 17055261) (lf 6415533324393496) (lf 17055261) (lf 17055261)) (node (lf 8740691487) (lf 7050092735397940) (lf 8740691487) (lf 8740691487)) (node (lf 60132005) (lf 12117459623978) (lf 60132005) (lf 60132005)) (lf 220445))) (node (node (node (lf 18106885) (lf 201065) (lf 18106885) (lf 18106885)) (node (lf 14641547789) (lf 12805997094940) (lf 14641547789) (lf 14641547789)) (node (lf 10890807817) (lf 33887942776) (lf 10890807817) (lf 10890807817)) (node (lf 28627537) (lf 34423767156) (lf 28627537) (lf 28627537))) (node (node (lf 73231) (lf 28496930844) (lf 73231) (lf 73231)) (node (lf 46489261) (lf 6556821374921758) (lf 46489261) (lf 46489261)) (node (lf 8600134121530564) (lf 13074970472456) (lf 8600134121530564) (lf 8600134121530564)) (lf 6777925769845846072)) (node (node (lf 14429715) (lf 55674452) (lf 14429715) (lf 14429715)) (node (lf 25683650215) (lf 24204830766) (lf 25683650215) (lf 25683650215)) (node (lf 48719) (lf 26345506836) (lf 48719) (lf 48719)) (lf 33881721)) (node (node (lf 10280715586651140) (lf 8949220450527256) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 25954186911) (lf 8954172010985524) (lf 25954186911) (lf 25954186911)) (node (lf 119401) (lf 9023577340828714) (lf 119401) (lf 119401)) (lf 197931))) (node (node (node (lf 39654023) (lf 221561) (lf 39654023) (lf 39654023)) (node (lf 89647) (lf 14593515615260) (lf 89647) (lf 89647)) (node (lf 7614145052117128) (lf 55388180) (lf 7614145052117128) (lf 7614145052117128)) (lf 64349875)) (node (node (lf 23529856647) (lf 13425307579436) (lf 23529856647) (lf 23529856647)) (node (lf 15449482771) (lf 7050089782607902) (lf 15449482771) (lf 15449482771)) (node (lf 126675) (lf 6203738284902412) (lf 126675) (lf 126675)) (lf 66976507)) (node (node (lf 14955017) (lf 12527360030744) (lf 14955017) (lf 14955017)) (node (lf 16257413685) (lf 7261198164197422) (lf 16257413685) (lf 16257413685)) (node (lf 120549) (lf 22860026916) (lf 120549) (lf 120549)) (lf 197891)) (node (node (lf 60645031) (lf 8879264022688792) (lf 60645031) (lf 60645031)) (node (lf 34275683999) (lf 28501911606) (lf 34275683999) (lf 34275683999)) (node (lf 32298539) (lf 46690354) (lf 32298539) (lf 32298539)) (lf 214327))) (node (node (node (lf 40178309) (lf 221567) (lf 40178309) (lf 40178309)) (node (lf 8468057615) (lf 14596199980060) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485730830) (lf 108088) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34022484661)) (node (node (lf 27963497608) (lf 13426115510326) (lf 27963497608) (lf 27963497608)) (node (lf 7664330261) (lf 8883525435584542) (lf 7664330261) (lf 7664330261)) (node (lf 111305) (lf 31712139276) (lf 111305) (lf 111305)) (lf 13378874294458460)) (node (node (lf 49102491) (lf 7258858749180952) (lf 49102491) (lf 49102491)) (node (lf 25145726619) (lf 8951010109725742) (lf 25145726619) (lf 25145726619)) (node (lf 27576901) (lf 34402795556) (lf 27576901) (lf 27576901)) (lf 206093)) (node (node (lf 15966584522888) (lf 8740313239693336) (lf 15966584522888) (lf 15966584522888)) (node (lf 34544647857) (lf 33871689786) (lf 34544647857) (lf 34544647857)) (node (lf 34019333805) (lf 64022584) (lf 34019333805) (lf 34019333805)) (lf 220481)))) (node (node (node (node (lf 99987) (lf 214359) (lf 99987) (lf 99987)) (node (lf 8245948021818506) (lf 17340426115100) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15696546595972) (lf 8953898743689280) (lf 15696546595972) (lf 15696546595972)) (node (lf 16455422287022) (lf 31995255876) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 44906123) (lf 17476664491032) (lf 44906123) (lf 44906123)) (node (lf 32128196263) (lf 23395327006) (lf 32128196263) (lf 32128196263)) (node (lf 109267) (lf 18826139656) (lf 109267) (lf 109267)) (lf 65400503)) (node (node (lf 24333593221) (lf 17068242825280) (lf 24333593221) (lf 24333593221)) (node (lf 16791892478100) (lf 33331146796) (lf 16791892478100) (lf 16791892478100)) (node (lf 108187) (lf 22318959636) (lf 108187) (lf 108187)) (lf 34560925375)) (node (node (lf 18979) (lf 7259958260816920) (lf 18979) (lf 18979)) (node (lf 8471211551) (lf 8738942608244788) (lf 8471211551) (lf 8471211551)) (node (lf 29150759) (lf 8385998030921770) (lf 29150759) (lf 29150759)) (lf 205089))) (node (node (node (lf 51712645) (lf 215409) (lf 51712645) (lf 51712645)) (node (lf 23264578189) (lf 17066620905500) (lf 23264578189) (lf 23264578189)) (node (lf 5912387943877872708) (lf 8954175500646478) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33870385) (lf 9023580025183294) (lf 33870385) (lf 33870385))) (node (node (lf 9505146761122822) (lf 34142485532) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 90799) (lf 7260508821941278) (lf 90799) (lf 90799)) (node (lf 45651) (lf 31174217736) (lf 45651) (lf 45651)) (lf 34559349465)) (node (node (lf 40185479) (lf 66668158) (lf 40185479) (lf 40185479)) (node (lf 16930540709030) (lf 6767929756511278) (lf 16930540709030) (lf 16930540709030)) (node (lf 67482321) (lf 32787982356) (lf 67482321) (lf 67482321)) (lf 17346916929)) (node (node (lf 60123813) (lf 24467500056) (lf 60123813) (lf 60123813)) (node (lf 34276212407) (lf 8879268049220662) (lf 34276212407) (lf 34276212407)) (node (lf 31773257) (lf 16378886647856) (lf 31773257) (lf 31773257)) (lf 208171))) (node (node (node (lf 43851399) (lf 212349) (lf 43851399) (lf 43851399)) (node (lf 14911036971) (lf 50364444) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701662856) (lf 43040292) (lf 8177645701662856) (lf 8177645701662856)) (lf 16271074901)) (node (node (lf 46472845) (lf 51207214) (lf 46472845) (lf 46472845)) (node (lf 32662973107) (lf 8738939655454750) (lf 32662973107) (lf 32662973107)) (node (lf 126615) (lf 22316862476) (lf 126615) (lf 126615)) (lf 66975475)) (node (node (lf 14863981684872) (lf 14588952197144) (lf 14863981684872) (lf 14863981684872)) (node (lf 10985779033828404) (lf 26889195566) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 120551) (lf 23933772836) (lf 120551) (lf 120551)) (lf 206083)) (node (node (lf 46485157) (lf 7472301445513240) (lf 46485157) (lf 46485157)) (node (lf 8950050334534814) (lf 8883528656810038) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62248651) (lf 31990537266) (lf 62248651) (lf 62248651)) (lf 205113))) (node (node (node (lf 78473) (lf 13421544225816) (lf 78473) (lf 78473)) (node (lf 5444222897855679502) (lf 17350626701340) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32132404879) (lf 31999188024) (lf 32132404879) (lf 32132404879)) (lf 34021419701)) (node (node (lf 4938833749578622995) (lf 14594749278262) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 15717393941) (lf 6556685815015468) (lf 15717393941) (lf 15717393941)) (node (lf 65385113) (lf 22048950286) (lf 65385113) (lf 65385113)) (lf 9024618900871388)) (node (node (lf 7612941) (lf 8947708622027800) (lf 7612941) (lf 7612941)) (node (lf 17205419664538) (lf 8953896327770158) (lf 17205419664538) (lf 17205419664538)) (node (lf 30722629) (lf 23665860646) (lf 30722629) (lf 30722629)) (lf 203023)) (node (node (lf 87595) (lf 8954168252889112) (lf 87595) (lf 87595)) (node (lf 67207856) (lf 8953897938382906) (lf 67207856) (lf 67207856)) (node (lf 31871060140) (lf 16380765699128) (lf 31871060140) (lf 31871060140)) (lf 206149))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3624ebf00290523af500f1e59f5925dccfe25d4f1b4038f197dbc3364b3502f415902d7dac9f62a250134369011798cdba7985f6329c8d227d85e430d59e417d9ccba3815f633068c963899e3e41e5eaf24f9ead7d7c98a2618669421c932273822a3338a5a257508342190817d6c5ba7765f5734d8e4d7d4c7a27735eaf33a9ead25dc93e29a89757d3c27a0c582ca0b0818608c9f057d2d0e63e0d0863e05f4724f897542fcd6619fc67e42f5f437cb9f3f7868fe17cec9de29789320878cc62579f377c28d657c6c9320879f19409ca56409467f430909d19ec67a26f867d7cccf2a41590cd409cd9e34889322738cc64095f2f3699f2b3328de17c9cd4e3a35f230a089ea0b04e8f3a39ee17c7c9327c6ccc62575f172df8c9576fc79676f5f1328c9e517c3c1027365027257902640b90c2415909e43790ce3578e1a3128dd97c2d01e4275f0703b80e20105f033338d657bfcd227805efb1988fab1b48faa7bdd0c23f15ef33679e253e9d0da3e94c2b30a9ee97bbde3e426503743690362655eeb3508d4a2b84fef3fc8fed7b9d0e6406d0864065ee336b8e4d72bcd261a69cad7b7ccc63785edb26f83197b5cea27b15ed316682cd7b3c7a272c5ecb3a29ec72998a8925dc24625d5ec32758b7e35a5ebf72680417aecd3e3625eb71de9dc602a8321771c77a7959dc60b980417acc76e72c5eaf29a897574cc93e74c5eab0ba83157a9c31607282c93ebd0a63eb4f174298f157a8cd3a34c8ae1777ddde4355e9f1e28e4e29283197a6cdc236f8ae17a5c0820939e9300b81697a3c4ea6e55e8b37187a23965e8724f89757a0cb0a2fe496f24f896d79fcbb676c5e7b08285d179dca663815e7330a8c2e2b84cf33378cf22b85e6f16e86f579acda63785e671669bb5798c5ba1bf5e5f27f82c1796c6961985e571de9e530a48319793c9fe7795e4b0ba81860c54fb73fc8fb5791ddfa4095e432f0843978fd0da4355e3b34f829278dc5ba1a05e3329c8d2e1ca8e1d78bc2ee72c86fe0a182921765e2b3a987f5789ca7234b875a3875e132798a627845e2334b872a7805e1f21288b9786d0c242f5e174319e0a257502b40a8de242990c5784cea62a25e0f27f9ded782d0a640a5e071e4829272c5e0329c8d9e39a9dd63879dff42f9dfb43090dd778c9f27785df727c8e4e77cca2e2a25def09e82c177acb463925de70a082c13ced0563ce4f234308f21778ca663a78a89777d0da3f75ddb0a08d4e1a05dd739a9dd33678de1773c27a72c5dcb2798d89771c2ea0c6436b01b8369732c8ce7325d1f04a852a7474f570378b673d590b23b24b632d98b622705dc32f38c3976fcdc676ecd4e3935db7020816976ccb0a2ff5d3b11e9d3976bcbc204a848610f44f31948b3e13c5dab04f8a4d769c5062f08435749c12a7494d970d68d9574dcb5e2f39d360ee5d9b0d69d99768cb263425d9f2d6890902ec0ba2705d9b082862a74a5d9704684de10444f30cf84f20e55d8f04d9d8d209c8022095d933db8f413ffd0523ff5d8f1428439762c20a761c082093482320089522085d830d68abe2b383ba00985e1365c02200b83ba2b085e1361cd862688d9575fc2f60bc80413b9d0b63b94eaf3ab800975acb4675a45b30d0864e16c5d7b3d590b23e185693acceb20025d77021816975cc8022bf89522094f9304a8169384d0b23e44e033808a2e38440cb03289c175bcbce2d1853275ace3e30e483f202883d759caa63d690b64174f5f42c8f553aeceba3d75d637588ba641acf7e3b0caa63b090693cfd0763cf490320380c22408b5a2155d632e9840d757cbf6756cbba2ef8a4d755c34e2ca8cae0e180161765d53045844e1025d4f3d68f7342d8f713eecf9242c8fb9752cf6e3b85d4720280962cb8835750c80a0258b2e20e5d3f20280962cb883d3dbd0b23db5d3b2f08bfd3e5d0b63e55d3700884393bbd0523bb5d33298897574bceea3fed0963fe5d2b32b85dd749c50610c4f4b4258f49748cbd6050843d418ceba4188aa5747cbce10e4c0b29889e22a14c033008aae3025d1b0d180a213783993ccd0da3cc5d172d18b99744c09e2ce8399743c3f60f98b162e65d0b32b8b0e3415d0742890a63f9500f421900d740c9ee24b8a8573fd2e62df92f573ec93e27889c173dc52a73ccbce30f5cef7388c3573ac706739cdce3728ae172fdcbe0c988bf0ba804122cc8be26788b1738cbca2f18a4d737c9fa0b15cdb27e82c9407d0c24094ec73b1901d735cdba734c41e1c05ccf2128911732c84a2488909731cdc63945cc336e8e0d311cbce1104c433118abe31046fb27f82c90b3c2de1b442bb0b389a60ae46f71be8a4a1bd5cbf0a182e60c9454315083b972ecb0e2e65cb72fb8bf22b85cb30bb831972bc59a1985cab1668615729c9de1a98d65728cc5a3139c51727dca272797921a5973d728d3c24e286924d95c9f1aa869e5c45c9b049812e29359b708285d9654c33e0da5943654805e0149941654d9b60129951) (ReplayFast.packedGroup 6 0x95617f3318d6585ecb520ee5ebb27c9eb985dde1a37861733068e2585bc136010616b3679e153cdcf3623a616736a874a387616304a8439857c812293615b2ca8d05855c99e24161533349e69853cb467a6614b2d18b0e2b861471d2a07578dc9a6268876678d5e630bb9e61850c0860e1613f3488d6584ec3a60fa61370ea83e584ccb1a411cbb62b84fff4118ffe207612f3fe881d84ad0023d461272c7883506ac2ea06a8315848cc163679e3e82c8e1a05b870e0c8611f42c82b9846c856270611708a9a81844c9f60b0610f255a10b7c28d5d818d016438a061837d00a2658886098a0dd841cd0e840ccd208a9a7d42acf0a42a60ff09c9ef283ecd2e26590e183dcb0e72ea0f32b08d0983bc6d23f4cfd24345f5b3a49f5983accaa34260e71a68d65838cdc639660df03482c9836c2820b260d714d9cf1834c08a20c41a706981ae010454302f8541833c0fe0ae60cb34d8e49831c0fe0b260c334ba02182fcb922b85d0b18c9d0a19160bb26f82c982dc27a0b260b378f90123678c1623b898e23a60af2ed8bfd82ac81632e896d7f8ce8a7f860a71eb8319828df36257609f0228835826dfca376609729c826a34b8f0a43a88ed7b9c8e67b988ed824d0b20fe608f27b8a85822cd4e1eb8e59821cb962e48835820ce7a367a06f348a06d81fc7a281ecdc63934f374068f3581dcc1a38660732648d6581bcc1623b606b26d8d91819c7a67696063239a05f28688ed428c9e2428605b4379e1a771605727786b27ed60533678d2223b46f31bc8a4d813c93222e88b221088163ad901e255604b00b824d811cb0e72e9ce32b08d0523fdce223f88d17e2c6a67e2604301f883180fc12205a5ccb0639cc980ec9f23a78a8180dd04a4028d6a0ab888580ccfa672b602f23a9ee6386508b2789ec93b1cec6422602b0a18041809cd22808cd9e387601f0c8a01b0c582ee1ee60172c98835804c16e0794d1b30788e9343cd1a2ac8d0d7f4caf26545f633af90457adcdaa3875d633a29d6176fce8a76f5dd72c48835771ca5e79a5da70e986893c3ceae3c35d970258b2e0e15d633539ee1754cdae3925d3716e8679749c09220d50db306875638950c30e9867942dcb9622c50b301d807e25c50a702d89c1428ca622a0509727a9fd1424c346758508f39b9f6141dc29277150730a49eb5409ce6e409436b2c18369419ca5e775505f11d9d25416c35676950570d09d95414caf62094ff30d59d35388c34675443930d08391150c35215045b70d285b50e6c3420e643a30d083a10e5c3420e544130d18411102c34610244170d18415103c346103441b0d18419207c802207495f24c895d255c932255496324c8961387ca72387430f29d830d386ca7238848ef29c8e1923aca6e23b48e729b88e50dbca6e23a433f0cf836d0d9c33e0d94fd33fc8fd1288d0562884f0b4158f093cad0563ca400b42580093c4d0963c44ed34258ed1410d0b64104eb342d8eb1413d0b64244ff742d8ff53d1d0b63d149974298995412d0a64284f9f4298f9d40ed0c240e41ff43081fd3e6d0c23e64ca34368ca140fd0da40f4fc34368fc13f6cfda41c50033f690013c1d0523c14edb4148ed93efd0763ef4aa742c8aa53abd0b23ab4fd742c8fd53bdd0b23bd4ca34238ca12a9d05a2a950474198aa5410d05e2a94a234138a2140fd046288503b4128a21265d03e2654f0b41089953add03a26541ff3c281fd002ceb6002600f2ce839f0d0839d802c27a0c64e2729c8e25729cd267295f9727f9f957e6c9fa7e65e7b0d69e7975cc06a75c5d8f0d59d8d747c3567475d2b0d69d29755c6267555cf72d79cf5311c35631143870d3838520bc80a20b483b202883932dc94632d420f252820d0eec3520ee44330d5843125cc93e25c497b24f8979234c8122344833202883120dc80a20d48572038855110c35611044370d5843510fc35610f443b0d58439177c35a17745e30d685e1176c35a17645d30d685d1175c35a17559b70d699b5801c2821be5f271df9f2576bc35676b5d230d59d21800c2760af5fff27b8a897fec9f22a25ff779280417fcc19a7fbc2ee1e6831d7fadeee3595fe71eb9f1177ac26a19a4d4b3529de97f8cdae7e15fdf26f82c17f6ccba3635fd7182860e6b15fd30b082ca08d9f05785ccd27855fcf040827a7365e1724c8a5e7855fcb40b90cd7f1c2820b15e17378822a7855fc306181920105f1b2778a5e7c65fbf26e88b97eeceaa2a25fb73488e623678a5e33290be3785fb34278d5d7c8c2467c85d0774187e97ebc3364c95fab2999d017e9cfee1fa5ddf77787e97e8cdb636c8ae1402d0a64024f2f3fc8f2d7e7c3364c75f9b09e81020af50d735a909a4368a724358e1d77ecdaa29c874234b8e1d3f1ddfa3f15f9734f8d917e4cdaa1d09ed17e3ce8a7df5f8b3498d6925dc9ea25d5f871eb9db97e0c1b6733495b24c89597dfca667da5f7b2118885326cc9a7ddd0a2429907d7abc9e67ab5f730d386357d6cd36)) (q (ReplayFast.packedGroup 6 0x40accd240a64077f2895d40ad02a2575c934379e1a3765c8b437992b7869dd10a7e3fa8f99c923a68ac62b4a3ea30d8ab68ff8b9a29d927a49c92564a092662df8d22275891e3058846820992a72290e229f900a83789967de829e44a64032788a6225b63eb2048ad22038ac624aa3ea24263ff202880e27b892e04188ad724cada2b18ab68b2a20e3418b9a49e801e00f803600a92728ca925639e8b7e3319c9146ccbea46c63fb3a9a3e18fdc80a2b68ab627a897225b824634263f37f28ddd8fbcdd2293609b331a0998fac1a230e89058f9cea28f8c5921ff511b44d8b7e446508f157908d8bce2f26d463df16387fd8f6c35e8b646e71b98a4d8f5e31a12663d3250880e8f1cd4e8f163cf36e8a4d8f2c9fe250880e34fa3c70a089c18f0c37216183f90ecc67a0ec83b675f9ce61bf48cf0dc8635063c18e2338909279c9e62fd8bba392609b295a09a25763bf107849a18986f582fca6225c5e3339a9e3137bcb8a82f4bc72d18bc62b84ddf3778a0a37b4c932fa8c918cfc1362f3a33d8eece5e1ff618f277a18e7e263b7022a3b32c7883d8ebc7c20e986858eac74654a619f04aa19d744c34274463a70d5843e2b480418e8c01a05a639f764a34d8e6c0de3b68f4d8e5cabe2ff63930ca91a18e3c7761fc636f8db95c51d3c74e5dc638b2e984118e1d00a7de56eb30596e98e0c09a03561eb16387f12ebcbae2eca1ea37a637f35e8d058dec7361ca871e55b63771d687425636373027a3558dbc73e5f7636b19483958d9c09e0e763632ea84118d7c0a213da3558d6c2ae03563572cf83998d4c0a22ce8399311c136311618386085698d3c05e0d9634b27f8d9187bc6026ba49931d2875e544465f08aa1ed196c65e26486590a5c2b60a563472f0847a76363430179951860e182104633f14d84398cec0de8cdd0023b7633304584b210462371e0a2358cbcc22386632b49b926a01063273488e6e23b602716087f119cc9be3928e4e2d7853e19c83b9279cbb62fd48a32798a6a33a896d20ece62809407f2288b1201f8839360cb0a2c68d8104cc20604c8041851cdaa851632327a80ee09082bd8c7d9ce6ad846e6e4631b10d844204a84a92e4cb9236345b332785b18c5c07e2c488a220d44832f08b221208bfd75dc47e75d63132df915989fcd2289f630f14384398c2c85a2e663072c78b2638063036d59ade1129b8d8bfcbce85862fb6b799ea1189b8d8bddabe6d0845667562f36b6845667962ef191820a17862db8bba2da671845a66c62db117a2d98bbd9ee6b884566d662eb004802e09462e7003802609462e300d801e05a62df67e84566d962db11b9aad8b5c50e8b4cbce10d6253558a2525604e8f3a389a27b562cf0208259150cb5e15062cb29889e22a24b4f385a1a22d35eb73489eb58b1c08e02589718b0caba0068ade0938d0a7a162bf2d18b9a8aecaae30f62b75d68bea58062b328488e58abc35a0d586f647462ab28688e58a9c32229189ba24562a34129ec18a4c9e2298a28e32b99b68a4629f32ba29b2c68d098a2c96e8a29e858a5dcb638262933428b2625c628f7a1896e082a28b024824d8a1ca2e28c87018a0ce62367a27f3599eee23b627b233804184ae12a0cf62772af8b9989cc08202289717f0e2567f088bf89583220c7828e22f626f7ba8e5589ac18a0658041899c0f2039804130ace4e30a8e51898c2ee0c7625f2b38d11896cd2642f62570b982860c6625316695a172bc2e23698fa93ecc73e09c9cae0b88fb23ce830d893c76e0c7624b0a19eb17e4cd6619f8ded3e8d08608a8fa13f1df923f19df9891c2e6293624310786f588fce7a720623b08892c180ac28e80a6237066831d88cc32a57b622f5ef8cd25c44fab166873e3ea9cad88ac92a2a35e9f3a69e9d889c26a0999409888cd26348949d887c782886c19a0c85e9f7b68a8a26889a67a750ab42a8d69885c9ee24b88b97b6ca3228b878a7b6878a393621324b810627b88b9883c9ee24b8a91882c1b60c7620729b884642a5caf09c9cad880cace2ff61ff2348a4d87ec59a1cf9bb587dc1763cdcf360c361f3305a09587bccd26a25caf1cf9cad87aca224335cab349a1953e8cfa272a61e73498d225f061e32698a8942fccca42f61d7875a1e68789b31879c44a11899c5878c45667361d76ada1d66ab61df11284666d661db1169b91875c44e66c42970808295874c08e873cb2a0e161cb872875e1d2956d872d5321d39679871e1be1d0875a54d61c32df908d86fc7521ce875656a61bb36c8e0986dc09220f4b4f34b9389229c27209a92f5223c8a622389c12d2cb4e2d289c186ccc3615461af2428546241436b0d1844a0da61ab0678315869dfca7745feb3679fea38761a33488d264e4619f1219e41734c76a734619b16184a93edcfb643b61972738cc6295a0a13e8d02e3e853f33338cca4fc6193729a18f7bb9df9862d7123319715861de3e77e50bf42f9f2d860cf723e2425f042828273642570978016) (ReplayFast.packedGroup 6 0x332832e53a94de295a451029c32e51d80a62d0c32e53940a768a9c020cb8cca1ab8a76524915e45994de349872609c89322738a567c09f927cd909a42b8af62f78fa640d8fee19a86629778b4202985a27595c039639a2a0cb8c0a2468a6227d9d0224a8cca1ab949253494da1c98d6e70065d70cc92b9963c3320cb92b97d0ca5679a5c032118fe640590c61fa8a069638ddd68accca1aba5d668a9c020cc9f42978c9f68265f431ab93da4e78a567d0a5dd700c6ae332a5d668a8d56343832e51487aa529871a70a5a2b3558d0e1e59a2a1cb9c0168ac7963538dc63968d56343832e5149c2a0c287d668a65d71ab83320cb8c0a2788a62246a5d29758fe697792ba4629451977c72e976c5621fa65d735b94d1974c92e30265cf27d8a85286c12207c4a072868a067ca4ec73258ec623a65cb353828283888f62705da325c9da27a16073262a071971c9022704d6f2df89d64128d6e2639ec168adb9a1479a29970c41e8a165bf1a886ae1ad935196ec71a1c997051d3c75a1d365b7353879683865b32c7882d7d2cd267e4484b212892622e44fb7d284f9843c9ce84365af32e8d5d96acbd623465a71cd883981cd04a81c65a31a89ec1967cb7e24e659b2789d31922c8ba02288ad82ac3a6922508f1d7908d338dfa23384d6f412900a35ba0aa21f659735387aa39665930e983e5963cc52239658b24a8c09961c22240a65831129aed95fc1da070855595eceaa8b265773678da65f7657334986a2359656f2c28b9995add120278f55959c6462c6a41d8ccc1960ea857e8cc9dae1544ebf3af8f65338ce0a3818ce272d5f773589f7632265632ae8ade342655f07c88fa07860f32aaa0f183be0ee79a655b2ad8ada34264f32aaa4f1955cac62b68d5291d61b30d4a1b18fbcada2b488128fb65532ad8ac62e6654f2ae8aca0d4834e2e683e9828c9ce828654b14883e9351c68a19e8d4617765472f08441950cb1a74e653f04183f51b7c3460d286dd932c08e932653b0dc86458bbe2ee18d653708285dd94ccaba2b58bfd94bdd46900652b2789d32805a0bd949c89e42c8835948d09a78f90d9880cab2880651f2f0843d84dc0e684d651b0d38356125651706583aa15465130dc8495943c3fa0f98b5272e650b1b884997bbdeee7b0619b0dca199775c89a7755f1f2739f1d941cf5e0e46503082868123cc8f229364ff1a9971993ecbc22fd64f72c28b9a93ccabe2fd638f15ca38d93bc92a23464eb2ab8ace342629b934a299724cd9e7245dbb3a6877e76e64e72ab8ace34164e30a99a75937c66e17864db19e868a0a285dd931e4d293164d73538e55724dc9220e64d32ac8ace2fd64cf2f08435932cb220e164c72c68d05930c6a6349904a3eb9ca61988cba165863992fcdae38264bb068890d92dc41e15364b31dc9cc592bc3720fa607b1dca07986dcb1e86d60e7349a0e592acb2a342625f2aba25d929c34e18c64a31dda025927c7863a3649b10086d5925d0b20af649319f8d613fac5621c58c1e1fa8c964208fe94c0c5621599301923cb7e837637b1c9871a5e063778dea37656a5f3f1fa9f3e3775e1f27b89227874c9b3268d69922c78e74d5d631ea9d617b8ce8a7b864873498d225e664839208cca3319739920d742333983186ccaca0d58ad686c647f7089b5a1b39bb991ec43e2ab838591dc80e25089c191cc1620598041800c9ea08da001083c5c2083646f26689b20af420f09d820d7f7c9a27f7646b0d683521a1646391887d6919db866e68952692646369a9c1a2549c29701dbf21f79b9d6e0dc061f487de6e05c076f587d66dd5a677059a662549c058ddc71a8dd48bb22e88ae917cb1220f5f032739f0145bd0de7bd86d1453d16e45c8041452d14e4528041916c2468334d63358898635b609b0a0a0c5769c9ce826518b1ea8d4e0a09da5461d1864628041467d19e4688041566cc1656664571e69cb1878c31e0c88a3287864533488736780644f15987e9912c9ee2488a85911c2921e98321244c1a230c8911759dd660e6644329c9e3e40d8a16909643f24a8a8626789a62428a460c564332b283520d58ad630d854d8ddc7121c795898ccc57e06580e60786283348a2813eac2e23ea60b3399a0b123fca2a23f61ef1caa375876c44e8cc45b317c85b1436cd2e43661cb0a18315871c60a87b5f8b112a1d9328e1ca385a1c524ec9de7e241ff24e81fd24dc9363285e3339ca43119ccd9e78c4297031867102bc0ae0a5630f2f3a30d75dc12a75d5ebb3a99eb97d6c9f27d660a70a4a0a5798c792798505f0d5905d416c47a416505301890513fcc52a3fc502729c902590ec27a7ac60bf278a0bd90dc9f67b561d318ba1d180eca6680e643336a871e909642f0a0a11190acc168aa8e19909cd22387627b244890e214a2790ecc5ba0df837a0ec5f373319f36255642329388ff04e88fd907c64618c8cae341641b0bb8315905c27a0b29e4a7c164133a8a2c9903dbe671886066b8640b46c9279))) (q (q (ReplayFast.packedGroup 6 0x177643f24aa43d9bfc27e064831508bc1fa08b5bc76a085f66f166fb18a99b535ccb0e35c8d099aac76a9aa66f3040858e9bca6f724b81f19bcc102736827e09da6f28ffa4719bcc102163a6ef0d383520f94db71268e0e7308db611066eb04d8441384c3fa0fa80b302c83b92a7cf5e384a3662a785b59b9cd22349971902ac0aa0c6413327f80ab0b282c202a807604c66e304d84319b7c94a24f82599b6cada00785de0969fde1a0649727a824292566d70b882721cf830d9b4c09a9b3c04a03766672bb9d122078ff63d6631f8c7a6657d1c9ea7d14bd32f4843d9b2dbc26ba85ea6fb436f4049e3e0db66c71de87f59b0ce9a8b266bf02884c60e6631f9afa31e11899ed9afc46e11999cd999dae2999a31d9aecb628464e0736b8a663a28e059adc7ce96f9c9d9accd2e19a66af2f484359aac5721fc66a729a8dae37f66a3081824d9a7c93e2518d15817c73285c601b09ea01a9a6436f23a836e263a05d90fc19e90f8a2a28c890a26e83159a6c27a0c866973718e4919bc876207454319b85419a4cac20ee668f08a99a57d3df4e9a2c2e6905668727c8e922a25e032619e012f5cbd610e6683438a425856e15a18e667f0b283ca1fc646b3a687f58ddc28234fa469813e04e8dd48ff29188fd760c2e68724d9719b85221b88d967608441837c9d683743b30d383b12ebcba62eb62c300ea2c1848ce6684860ff29ca0fd78bca0278b667b0e9a4d999dc62699cccae345606b267a0695fdccd25fd666f1aa86965e5666b2ca8d15999c46a66c66633349d65997cb16996c08e0e166570eb83f5994e1d29328e0d993cb1a3454dcf3728dce37b9ce634e8d8d992cd9e3795f6325289461764b772dd9f6190ace26263a429991cc165b9613715fa1358cbc75e8cb66432c883722ff663f1d1977198ed7ca7cb9731857c942857615b8568631322cb7e32264a70d6a4a598dcda698ccbea379662f0eb83e998ae33a20766233318d5d982c4026cb648f353877e3955f0b33390867c28d61843c57e842e26a0785bf76fd90dd818e10a257491384390aa2448a76982a622275981629989f67e38a8624c9822246892a34898122118c16923a061988d0aa2448a669895ebf26c827e7af660b84390aa2448a6a27aa60a988a62a5e29f8e302869a608891a24a875a35b981240590e2211a429988e622843662b24490aa29aa6277409805982c9765cc48bb0ae82ca26e88ba02488ad97dc57658b644336a90d5885c27608c82bd85dc01a00e824d843d0aa4ed832a42a94bd6fddef61b550ab0cb90a965bcd4a95b9cba37f58f703483f542ae21627589129759f8e42a86ae29989f68268a86843892a52482723499ec242694ea536884691050ab97589f6826947697d8912299a5d627da2167e3a09a8438b7e03f885a355830625da0ce03d82320b2883209889b209f90aa1ef87c636e857e85da54e45a804142ac9d629d98f665b9bf653a886234890a982ee472078472f1c9872d805c9a282e5b3725ca0167a15093424841e15d9b35435cd22435637b211891e3b162172448a66740832e53461770629c9a078420f08c820d843c7261cd949d839c35a0d4868d813c7368de5ee333fa59940dc79e3ccdeca2689ee12d0ccba9664a030d683561bd49132d0981e9828b4229d8a024ed981627d893233189ce81398062dfa5e25e282723498d5e4268f3278f90367bc88422119822604892a2448a865aa8a2a1d4890a52f816e0b5830d813ccc6295a04e0979789813c10224b89ce24c89f629d8272349a04e8398b6e84360e70408d5e2db9d337c389ba8854a039828b4229d8c0a24b892a4ed98066048b7e275884674ca45a5cca6225e28272349a0e61a690aa4278a16280a175988c9e28265d332788cba3329d3209197317ddcc0e7dd611f29889e2091a11e94a610f843909a205903621088ad987c14a0c0661b8008041985cb1e2c6896d984ccca8394f1b0ac8f1a7de660f0208251982c32a9824f37247884605d8f35982cb4252f66070dc858a12a660327786a634990a997fe47212565fb16281e197cc2720c365ef4128d5d791c83a791916540aca5640a65a72df8d613cdc7463078f35346c8463466587295a58502ec0c202e617f85d90dd7eec5921fc4b430298b417c7c0aa01052bf2989fb9029c0a696990de4078e160cc832e1f38d5695e92be833821245994dd7c0c9ce85f52bf7c092bd029e58e7c7832e029a5ee084824697ca5f71a8949197cd492349a19653765ef833a58d7c8c9ce2958cc695c867e79a5f1f0cb80a696394ea7c8900e7c794dd97ac26609c938d979c4ea10642f3014833d083c2f208365df03f858a0b283fa0f9827e85e40f703d823e0ae4b4b2d29cb9965c0fe07b64533319e698ebe3ae1a0472f1cb96797c7ccc629589f677982127c79e0a4319e6a5295f032958cc69145d672fa8ddd700de729655a2b0e98d4e1ea8689029c0a60cb9475459ca567c7515f3aa9f69029cb4235587ce029a57a) (ReplayFast.packedGroup 6 0x58c94365499312248963e9fdc92e9e95f8314787f9248de9e59189ee7b596424c8a7f6820a05258d8c0e30689227e095f99fdc9ee7b59642437901e7c6a5d258e552750d93120ca95268838e9a54a552727b9ed6549a20e9748ea654795228f8c21e40953234c8a3e29fd53234c8963d819c29234fa0654c8d3223999de259064d71eba4d5a03ce5e2a467e7831829674363e38f88e164c8963d8f8ce7a8f896419aec92a9c563e33979ec62689d522998dae3818e0a2c6a0ad545c32a50c543f5488b7e54553238f89322778962e3a0943d596c0ca9ae53238f8962e3a0965a778962e397a7e6883a3424c867e73a0a7e58f8ce5e8f8680b4c494369bec32a546614f142a6e17abc76a1fe5dcb295a14d37fccae9be4d3b09f82c933ac7761fe48a329a893e2288cea7ab8d86772880a2c4809285d8d3a34ca6a22b89fa237f68070f686353e8ccce1a68fa119bc05619b653f164a53d9a9ccfe9a9614f272895d395cd36395a14e393680328ba6859ffdafe68284de6cc48330248831596dde259667fb00d803e0bea15d9fdce6e59167f31c49e654c8d32258ba7f20cd943d9fcce8258b532358b8e824c84dff7568dfd9fbce5e7da67eb548832e50e67e70cb95259f8c332548671317ca7119f7c4de0289d1a9f6c17a3c18f65827cb1282767d73b280d59f4c346046809a3ab67cf27a896d3c3cf0e08b67cb3f68b81999c876015a665208c06a2084a9f07e8a9d9f1c09e8034fbb1938fb99c0c64a1784cd72538cd59a2c04a19b5cbf72f94e9976e68a0c55cbf04298720cd93e649fc27a42bc0fe1be410b53a810a0cb95e1042c10a42b4cc30699cbd24dcd2633085a224d410b042987629989f62a1928249fa709042d4ea0428d670cd93e5042e5da5d786ae332810a35997b9976cdd602995e24a0927e9c050af4f9833653a4d670cda5e24f9410b3498dd602995e209e8e7e35997f2773a4561c396e20429852275a57242b8fee976410b27d8dd602995e209e8a5e39f87ce355810a0af8212828a57a61a4d673498dd602995e209e8e7e77190c64128d667c389d661467c315b84959efce86244602f211a02d822e0a6292a0899eec19a91167b716480fe078602f308a02d7faccc63489fe99ecc9f677b67af1e69dcd256c21e2564eb33ac8efa05e50b30669fc289c90b207864237b387a237189be908831d1bcc2ee29346ef1bb86f19eacea22a367a727c8ea62a467a334d8e9281f5ffb3a99ff99e7ca6a293679b27f9f4d7ccdf320c0679716087f9926c74a4379ef6926670709e9e4a9c19f059e4c2620b04bcb2f288d19e3c8fa310678b3a29e1e31040ab09e80a977dcd3677d67870d6835219e466f2bb866d9e0c2ee37187a21c050573d78f6e7468a9a4154e2739c8d22389594301599419dfc9f22a443271ec81b63968a42292891626e83253eec5f23ee677b333a0a17bfca563319efd9ddcdd60294d8b34f89fe7e58d8a2c3a671797c27608c9e5d9dce1d6125962d9d4ccce1aca0a1901c5ba1d9a75274d5d237488bc276a843d81cc7261c6977980cc9ca295a40675957f75fd97f957ad5e657a470b0d683561c257a72df97a57bec27a0c54a0f3698cca1ab859a3499efa2839f2a42f90ba262a0317becd261b49efa81c8fc99dbccd29c856735d88c1e59c6483579956157ae48255955e757a95ee33495e557accca33395e974bcace178472f1cb9d2e55b871654c5d2f1c4872254d415f74b815d920ccc655761df35389c1429c27e429472f1c6872d6aac45e6aa4b03920983a60b8cd25cf40b722480b621542f32c082f17afd69654e873e59f5e3b09d9ebd23cc31223c47931e49e397e2cb1e300a12620b80928b28df69665ca37e29ca27118c4a7125f8b7139c5631b9c5d6addab68779f8a6cc5ab76ad9ae21149aad9daccc67719fca4595fd77f59a5d17fdbee17f9a5d9d9e76617c86066af67676b185fa6eb67638719fd77f59bed9d7c7723a3634327f8d3609e8e927da8a2628b8a32270a0ca24083153eec6c23eea7112becafa11ba3419d6c27a906675734f868192ccc0e92c6633297a6319d4c6360ef87f19d3c76616e86f674d85021fc674b793a00601d825987dc84687d6747786a6358d2c28234f9eba3a9a42e8d2a006766a7430f486859cfca2e7da516f166916e77e649b0b7a4999cecda6926673736982cd81dcd9e81d5cd70bb9cd59ccdf869cbca4a829672b0dc8dee0fa5cd71e69cd5908e4223966727158a1c102ac9f602aa69983bcda683b6723369859a83b671f7199aee1169b65910c74a9104fff2008ffd395cd36395671b21b881d9c5c9f62a45a571118bfd029ce7e02945f717d9a366ba85fe6af45f717d9a5617e9a7d17dc60e17d9bc19c4cc9e16d40672c0860e019833d3dacaf20cf4a9f1938a9d001cf6a3df839a0018411992ce6a992620b1e0a20990ac78a3a3436f78f9012305836e0c2a4299c3c21290b670b09e82ca905a70707282e60c5670327d9f4d177cac2)) (q (ReplayFast.packedGroup 6 0x467ce8a3a18336446910e1a89c09461c80a007803e82fa40245dccfe093513744d91753fadf8e4a396ce49c880e25089f68f19f8e3fa925e47c9f224964feb203894227da3c67e3801e00f803600a891e2758b7e467918645391fe1a8832e3fa91967d291c1467cb7e247880e25089f68f19f8e007803e00d802a45e92021a8832e3fa919e7d291c9461c9f6007803e00d802a3698cc62959bfe3478d26029a47609e9185495d6ee49c9232499928278c8d2230590e2439904a4209f1649560fb0cd9141816c27a9555f173a19ec21f7891e7c5528f3a08e864a3602f0669ef944dc33644d5fbf6d99b9e1149c657ecc21e9da5faf36ba7f97e7ce6e2445f6f82fa1d29004f370b88f356ffcde27869fb1694c6961669a516c9db261939bfd5bbdf6e48c96ee27c8ea67daa71628c9a867a9c29e4645a8709e9ea55bbd12a4999f9e7db92325bb8ea627c8a6e007803e00d802a7fe9ed68838a3249e91928ca92567959e9e24c89d221191f64a08e666a15f9f7db829e445832a4555f6f5bd91927c9c32e45a5cdb3349e216cacdaa36992995bdd6f649f91296a1c26a83e9df964ecdaa3058e195bdc33645a56f30cd91715bbc80a007803e82fa40233d824d5b1cd3e5b156e336e96e15b9c9d296156cb33d96c95b8c2ee85756cf298a3f55b2c9eaa0456c727ca4755afc74a6a156a334f829291d569b37d8bf55a4d82a30796b92a0ca662a042f318182f15a3dcda27e9fbd5a1cb2a99d56832e9a1d959ec9ee7b5566b3059c69588cea68f7545b2728b7e988544f39886a67fa483b398883a331a059512c246783544790f968e6ca876e1de87821e2870e1f38c42512967a5a4968636a8a723998c1638690de4389e1a41296be5a296821fb94467869ef629782de98c86d66449b9640e8bb2047a181512e43e5a39b2a1db87821e2870e512944e5168e665b8545b516962283090de78696da3a9a20e5af9699588d6fe9fd96cd516c26a276945a5b8893229c8d2e83090e226588465b4545b516a0c24379e1a58896a25af96f1588de125b6545b5bf9e125bd544f09a86a639e8d267ce944e5bb96f629ba5d25b388462df98ea980544f34986a639e9f3a277826a1c38d9e830a05643590de4388b6e2df9e1a3eb962298ca6b21fb95fa0e283ea94f837259a544b519944a3998d2e83090de4389e1a41296be51789de1a99ec27fa944e97494595afcea67fe8a528f7a63657e568f1e0878a5b8968e1e096de1e09de239b96d95a3c76e1e0969e1e0968e77896dd5a3e43e36a9b2a1de87825a3878a1e08c421de968a5be96e69919ed63a8993a27189ee82588465b1568f1c38d2290990e24128fae5a08ea25a3826a1a9893a9ac9ec22db838a94f96c95a0e20e5a0a59e5af5b2b1e096164ce56c30a99e4558dce627fa56238b2a20e5b0561709e89f6831543b0d08b3e3b054035009a5e0ab9949500c2a60a899694c5de1234552a30f9a17a0fe4fb71d08d2e3ed9df942ad6424a890aa50d9de222ea43e2999d024c8931650089f658596223a29e9e65b962e50e8b7e702562390f9316585940227d89c62699de222e962258ba21e57e961e5918b7e4c8a4421a99311588cd2650e962258d9629588cd261c496227eb5617778963d500dde258f9ed658b9de27b2940222e86a258596371ca962327593227b08b7e42690d64049e3e36a9eee5885617042962d4c5dde222e8a667fc950e57e951658b93162a1891a58f9e5a0425317545962e7fc95fa5439de222ea43e0c189a627da41a05b9f9e4c89b2a0cd9315545ded62699eb1543c7a23cc543b1a786a24c7540334b8d2659550ab42a96114a8d64277890aa4c892a25439616244a43654593094a8d642778951a58f88ba29993222448ea290da22a8b293122df827229d932258d963a211a81542ad6424a8943a5919f263a28dae7e1940258b932242a596f36b996d500d62e5009f8e7db5b2b59385622df8c1e8de543b6ca943a7c9962e778a7e96cadfe250edde259552a3590943a9ee9b2a9be92a17bbc8462478c168aaa3256cae7ba6ca5bab3a8a6c56cad2a250083326ca962d6dbc21a296a7514a8e5e24a89b2a58ba7ba0cb92cd6cacea21dda795589c7a602a543b50ea5e24c4531722e92ce796a43e247931550ed6425899de250ea7e222e95fa1cc93223069b29589d6428f9962d50ed5fa4c88c1a5899b6e58b873222e83367789b2a50e5b6f3a8877a87848f723d8c41589d5fa589891a80e8c1a299932222e8a8e2478ea258b87326caa43e5925b2b34886b67bb8e25589c16e57e8c1a3858a664c888ba7819de29b8a02e58b8ea21de8a8e9e39c7e6db874a12d84da5899baa6ca8b7e0f39c8d80bc8ba4c88732796962636aa43e80b9649796c7329c94fb73ed9e59a05c9329805e5b09a859a796681309189797d2c7b258cc19a9a649233a987f922ed632248810397489f624b810222e492324893117a4c9ce3319f49248c92258b833650d55270209e920944923) (ReplayFast.packedGroup 6 0x4115a930778a85699ccd23329651581d60a3319605411c9462508b0a41159cf2ed8c3d672ca262668a8966ec2ae48359ab02680dd3d2c4c63d2489f227a041654c072250894a0489f1d650d8ae0aa9895631c99a29356f72d980d55bcc8de5bbe35e5a8cf663c1817d59edb92673845e6cc566b59a846211a844e6ac566b59a99ba11299c959ac45211999a9513c46211a98c54a1d286608528f2aa8aae30e528b2c684a54a1c10a61c52677f5a1c668d860669f526353f8cd253e525f9d9a6c948ed4765cc922b0cb9559488d2225d98e825cf52233a18e7a5d046eb2ea84e28dc9d4e10446e71ba86e5486c20a09452171cb9ebd283ce7e283517b2959179483c04a8e051371519135481ca5e9924feb39b8fe9467e75e467495b2748959480caf69c651ff39da05d44ec45244e51f3034994147bce9277d48232bf8821479ce628144d733298d7128de3ea00748ff28d88fd472c14296a4bd70508bd5465c26a9305193826a5dd3c6c9da3c65187273a06145fc796972517b2739f35455ce62724515339f9f29281ca56854474f39f8a051cdc7361d340c70ee80c6032514f09ea3227f051471ee94461f2513b12e811a8e2513738fa78d44cc19a9b8511b29389b20c651170d5801200d813622f4f8f4df92ba4e78fc64f94f4b15a8f8e3d28eba6548a969af4c4714d8c45444c292351510f0bf8151215c85a21550373a0873281d432730c8325389c9fe82d40a7096804209f909500ae7ee244401f00780a600a832e48c451f0dc9d09029c02a455851e00791960299179374ca662a3451f1478dd200791968f99f9e4944dd300791962b1c7ce9ef451f4858ad22b190367b28e8a30f829f2689d5100ac29e007d1963558dd2499801e2b4803e2b19192498802a4548e2648a910e299918648682521479ffe446451f4988dd200a9112454910e3a8851d443c02a37491964649262389922a4549112488910e8f89219443cdd200a926646591924988e2648a9112277880a9008cba4438dd200a9262444919246586b61a9920e45191e5443cc168a04e2745491127a7851f0cd920d00ad192781802a46492321db9fb900ad1964988e2646482ee47c802a44387ce3558eaa202801e2b6803e2ada2ca094851e3419a65147d6f244c402b464802a26f82ee47c8ad22b18ab61e8a0e20c78c3e2fd9136147a40a44587d21f79ba1445db7a1f59bf9443ce7e39c929900ad1927b38029389c6b61a8910d00ad1920bb91f24989196355a55627189e200a9eb272c911649291ee48e92521c3944d308c91e23a402b4658d56464a55627889ee27182ee47c9262499a45672c870e3088e7e00a91fe44392061ad9fe900ac70e1f3917e1a88e7e007803e00d802a7fa91320cd914d308ca6e44e928648091ca879925e4a6893209a8c2221189964388e25498d1924658d5609e92164a289f6498528b4649f52485cdd2485528340590e27bb497325b862e25c497b202801e00f824e9568979498de06955525b29a96e145fd25283e917d47dd1f67a2525781f91f726f9ecd19fccc639f8d2219f9065446cc3639b9119465d196464829e7c9923147cc8122508a668f351a32959cd9465d27246591a24a09e9e48c51a327c96a27788dd24998ad22b18e1630d923249e921647d876e3a98c163999ff271f875646f51975bd9271456cc1634b88ed44dc79e3718812250a5c2293512b1609ead43dc2ee8934dd35bb8dd249c4feb36aa06d374cfea5bb8dd243d86ca39e8e6e44a917a47c917d44ace6e1b2912a47c928144ace6e39e913a4a69e9e8e450f739789f690d9f6a4568e7a4684dd345a92663fa912a2b48ac6374919630d90f64a1928a3a8966943dd19637492663fa912a5bb913643d89de1b2880a250803e00da402298918632ea3ee4a69b2a0be8c1689f86a64519201465cdd24998fea44a96ee44d90f61b29e9e47ca391374d2663fa912a5bb913643d8dd27a7a6c20ca9195374cda637590f61b2880a2b48ada374926e9008a6232ea7fa77190ba4319e3e412a06e7299206451c77a7ee513790d96ce49b50f7202913243da4024618cba44e9dc636990ba78fa06e9b0914144ad14644a91367ec916944dd16a49e801e253803e45182523fa96ee1b292662b48ac63a891f230d967a446e552495821e450911a44d52576a49a9e2df8c1649851f3299919d451cfea90d914649e51a30a791a1451cfea499925647c917e40982120a7a11209e9145495ccc63699dc642e9e3e81b928247cde9e7a9519f90a9fad45cc78a802515b28c9eda795a059452c67e9144feb8ff8fe919fc67e7c051373059c8d3fad6ee9549232499880a007803e4958fea44d914a253a0be900824e18b85e6456a31243d86b66f8515b0cd880a4469ade70d806e2c1a12a209514b45291363a1915a0cd9129456e31243d917a45c86b6331a4927d0514b44d8e8695486ca29b801e00f803600a8a6636b8e8a9fe9f86467915a8c490f6452884664c91c309aa601)))) (q (q (q (ReplayFast.packedGroup 6 0x3718dbe3708a4a28b85d61c9834a9fca802167a00a50295823328a5e1f487da7cb90c6740904a9699575167c70e9ad9b826eb86ce6d1859e0c7850a9ba459f50283364b6434b28ba6860d245173a4a2c90d2c5fe3d08f121a487263718dbe17586ea36b8a3a28b9da20d2896e20285168b0a28a195925e0808b2e2d89e99145ca2e25b880a1a4870e37186566fb835233280aa568434b28b8dae36f85fe3d09da23c4872637185d61ba8a4a3668cba83c8d0a92a8b0e0d2940e5688a5e39f9152431904a95c89d674095910d2c70e80286921c38656895824e0d2800e01d83ba14583f90d2c6926eb834a084896a16788026f646576eb86566c145ff3d087261ba8dc617f940e5678dc63668a2e2a2a68639795a22739e1517fcf121a48dc636f85d61c38dae2928a2e0c6827a095a68634385fe6eb4f431c38a4a269831a37186ea1c989e22718d9a503959e08a8e8240a4f131c9870e371948a55b8eee0cd93713bbca4a802472737187261c6832e52249933718dbe27f8282776a5360b046eb1ba89920cb8dae5774eeb0cb95a53afce4638b9c2d3acc4de13a9b1d311c3364be459f1a49bd66849bae6978722167824e011808201d99da65a81120268eb1264c6ea3718dae2928992311831a09e83364eb4c4736b8dc628b8e320cd9f6a4eb49931ba8dc636f8a4a82985d636b8a2e264859a3af8e320c6827a3114ebf7da8c470cd938d264ca4a8298dae28b8336264938e2dac27a7da8b5338c8319264cdc236b8dc63668a2e1a487127b49bb63f28e3239187b23eb9bbe19689427da9349250c4f61389a0e9ba9b411bacdc636b8dbe52d86ea17584d252646eb36b8a2e1baa68653f46eb1ab8e866fc8dae1f38a4a38c9e52244942916dce5e244454303f857e0fe452f50d927e0cb9519134c692102c59a6eb4397095a1150d9c9928ea96290aacdd642a422f14ba6e101fc39608b807e6368356251894226a89ae1028bc216d82aa18c8d962da8b510aac5b608b82aa6498c5e64842ab08b82aa13499150aac5e60e582aa15086ea0d98f463e2855a6e085692d4cae22c6864516dc40a672839616d8b0a1918aa3251893e8df440b08b84091bac39662e463b95985b737d8645150c39601f98da111944e2f09db20e5822e11898ca31798c112dc0a23af441711a990d0e5c22e0e5840b6438c52645439701f8482636422f63b822e01f98da2f3835625189420e5837e2b843972d1822e01f98da2f3a64216d422f01f98da0d5855a052822e111864612a863a2cc8b5e0e5863201f98da17986e2102a34e62e440b3d08f5e6349902130a3690e5c55a01f98da0d5864608b814a12a863a2d78b3211185e631198ba8d38f423d7989e9af98d108bc07e6368bce0d5855a18c864608b85ba3fc83ea2518942852422f251894a26b89b28b485e214a85321a2407f62b814a08b807e11383fe15685e6102864612598ba4c8a34e3d08f6e64783966438bb62c68df62fe439711381165a0a38a44e84b60e5440b0dc822e18998ee11383fe24f89ae266991a6de99062548f76363990a35696510e5d902634854262742ab017805a628415b3d38eee056422f08b98e101fc22e113811601f98e610298a901fc396105862611381160ff893e63499166468eea1ba990a62582aa01f99050e5c44e045839662898ca102c05a50e439710585e608b839611381166398b5262c4397113805e0e58f420d943971138116251894a3d78f6e6e898d612ca1da1028a9a1b2a7020e5441762b822e63885e61058aa2113811664598ba2d4e39e6e84aa31899919105c3fe24f8eea105990a0aa9d3e641441708b8eea016844e04585e650e8415208c85a20844170d4844e045894625098ca64ba34e2d48f423db84162e78ba62b88b0a64d441710584121b284b62a84eeb31799152a8c94625298e6937992508bd8ae08b805e1138116179a34e3df8f4d18ec946250a13108bd8ba3de822e165834e251894218e99162ca8b5e2b883c62ed85b76428c72643422f63b844e04585e616d84b2629805a44382a60bf8eea3c4822d16dd8ee16589ae26c86863de98d216d864e11383fe156814a62b84a20bf943116dc64e0d385e625189422c899162ed8ae22cc931a3d68f963dca1da2a885b607e98ad4c6c64e0e54f7b045844e6e88f7a3bb931950edba23df8f794c6d8ae016910d3dfceee4434f770aa83da63742c725498ad0aad43a636844e01881160f182aa63e98ce5a09d4a05642ab63683de0dc9896113893e26c899a3dd821225482aa0b193193ddd8da2c583c66258afe01888020d389462508f7e2d18ae22e798d2113811602784b2876a1823dd8eba3b483921a780d550ed8da11383de2bf8802045834e24f89b226690460f183726248f7e08489520b182a64c64f7f0f198da11381166458baa6e88f7e63f9886622862250e8c9e62358ff11381161ba98d1624d89263f86ea6335ba312fa3616dec93e74f5b2b26c899a0b25ab32cea6bd411cb46) (ReplayFast.packedGroup 6 0x3428b1a1ba465b0ff865a1b39c2a342a4aa2c69ad21bac4a68f6962d196dbc2342a4aa8bd928a58b44e78b28e5e27a8a861c9a5360b79d0224a8b522da86ea6ed9bbe6af865a1b683fe1399216390a57e6754e430ff814a115a5f69dc465b2978fc242e86591bac6ea166891255c4b6b92aa52d2d4c282596868d264c7f636b82220b385b60d28b022978a4a28b9f6a3978e3279aa00a433902e606908600a95b91fdc34a2928a2e5cf87f67da494309ea6fe7fd47f738ca00a00a95551bad73e1669791196d81a39ea63916de8020b38222297834a3718d9a28b85b65f5971e3328e7a37890ce431902e41290865f4865a5638dc65f589e23718a4a28b8a8a8298e325dca00a7299395196d7d60ca802a4e545b716d8dc60888a2e7a78f42554832a4d545b70b3822228b8f422978dc636685b63328e7a37890ce40b90861969e9e9b0959d196cdc60caa6c24e945b737193aa7a7832a568422316d822228b8e9a7da865a9a192c1196c2ce39e85b63a68a2e7da82224aa82ce37192b27a7929e72b92ae923877e3328d5636ba6c23439c821d1830a4a99f8268c45b708882ce0d28dc629294a251c92b619694c61ba8e321fd948e72b85b51fdc34a1ba87f638c822277692b51fdc6ea38c8e2a0d294721968dc608892b636b8dbe28b85d694d87263588d0e0a089f67f1a7620f08689196c65a1bac34a088a73e4ad465b0d282224ad947237194a22928e321968dc636f8992175465b776948e87e85b78029411102ce9636f8dae7ae871a4c54223a0082ce0d28dbe36b8dc6088946e51c947e3a69e9e501840a353877e93683a651087468b28d0e51e8cc688f440b088834a51c8e9a51f82ce36b946a1a9a6c251e8cc63438e7a70540073b08005088cdae1028d0e0a682560b385b61ac8cca698822253745b736b840a343829a53e92621ba440b9b0834a36f8dae3718a2e53194a21ac865a278896a94d840a9cb941216d8a89102c40a523465b0a682563588222530459f1ac82223339a610b3c2ce36b859e0d2a46a532459f36b82ce37194b60d294ca1678a2e38c877e1e1878a526946250aa80253f8fb205d8a8e24a94f10b3ca4a3af8b6a45c8ebe2da827a2928b52167834a36b8dc65f68ebe2da827a1fd8dbe3708d9a28ea4d617597961669bbe3bb870e39087b20b396b62508fca6c08fae031865a27f869a60e4eef2da8eee3af4b6b3af8a2e7da8ebe36b834a3d38b6a28b8e9200a98393d3cdae28b95c23d0ce9a7da4f132c48b0e25b4ebf3d087f63a6a48e3c48ebe1678dae28ba6869b082563438f4e1ac8f771a597bd3d3c21a0ca95e66984f433c48ebe0d28dae0ca95c13c4cebe167834a7a78dae37197da36f8a4a82985d65e5a66e1024ebf1fd859e0d28dae4f18ebe7a792f93afcdae37193ae3668a2e3a6a48e4e38faa9a193f51fdca2e36b8e2e1fd9f6a4f84e470ca95a51fdce2e8b287f520acaaa28e8a2e8a2896e009820220aa1191fdce2e28b829a095859e0868e460d28dae9a187f6358cd0e2c09a7d167c34a36b97421679e9e559459f36b94821678dae0d297422dace9a9cf459f0ca93690d2c34a1678a2e358a68636b8a4a82997165d986a237197261c487ce4888b69167ca4a1678d623af8e328024ebf9cf859d358c7ce0d29239167cd62371834a3af8e7e96f8b6a167871251b83364d5459f371834a3588ebe39fa5be3558b6a96e8dbe1758dc2292859e5c14ebf0d28a2e3afa68651f4ebf28ba6860d283364d94d63292a0a6a00834a358947e9dd9405358c34a48a40c72d880c51c6cd3627c9f5a2c38d911bac94e0959a7e08aa2390d2c34a1ba871a39f86ae2dacd626f5471b37186ea0d2a8021c68b6a36f8a4a82985d652c84d25254b6b3718dbe292a0a61758a2e3af8b6a1f39c9e6eb83364ea859a4e24ebf2978d9a39f86ae45490d23fb87ea1569b82358ce326fc471ba00834a1ba8d9a1c68a5e0cb8ebe39f86ae332915243390c640b904a4218d620cd8f124bca5d273f4f1328b9f6a38c9bd53afe8021c687db0cb95d91c6e8021ba871a38c8d9a28b9f6a8b287da9dd83324b047db509929e5088e7e5b9471ba00834a1ba8dae36f8a2e1c6942639f8cca3af9c2a7098d0e34289e29858b0e7088c4a707471b9dd94e1195df060af434b28ba686292834a82986ea3718656506871a9dd94b1195c32e1ba8dc61f68a4a0d2a0a6195833629792f64b78e7e1ab8cca7cb90c64128c0a358892e73f47db292834a82986561ba8dae3718a2e09587da3c4a68634347db1f683364bc871a4e94f133349a7e08a82224ac871a4a7496b2789da11f6d4ae1c69421195c34a1c386ea371865626487da9dd832e52c47db1c3834a2648656292a0a61ba8dc65038a5e292a0a60a08d4e36f8dae3718d9a28b95a245490ce40b9086567872694d8681195ca4a0d2a0a636b8dc636f8a2e1c6865694d9e4e1c98d0e57987d26fb472727a9da1195c34a1c39dd917fca5e0b79f32771434b1c386ea)) (q (ReplayFast.packedGroup 6 0x510a52a150a6c2302892a24f8b6a0fa8caa2d882020934b635968b623544cab2788a62510a52a24f8ab22b38b4283a8ff12dacc0a97489e22988592784a41250c944294a854224a893e7518caa2da45439049e12278a5d284794321504a132849ee5150c592826a0c603f854209f83fa0fda6922da4543160a5d2784a41229894324e9a6c228d89e283180fe09d8542510a10e4fb9d460589f6d510e2c6824543b34893d64f389d62dfa5ee4a0543329889e283d8f122d0542b3679e264379e1a37954233678c165ec984a4f78d2e21189da504dee6284a095503d506502d5f60ca93fd501d40661f8c1e5c0540730696e932ae4022b38caa3fc53ef831a0ce09d824202953a72aea5622d04deb278a29a9858b4132cc58e1bcc76e1fc45db27d8de9174c5da1749f6232c86f14e1da665815317441a2cd329d3166b64c773298d51181cc766ec9ac21819bd131dcc766b385fa7055373003802205a53436d784d6681531b36e87054c5db521129b894bcdb669609b9d4adc80e2048906007523b04a92394a2c12a10f446367e9aee1189b9d00cc0328e8526359e92624a2844e67b528b6d6926311a8452671510700b910548ec07205a52231319af9485c93e9e751fb006803a096519b3069b69460c12a8e951732df9f0922fc1a622f51533339185430c3a64444d470a090c20e98d461a2820a7f74dbf59a8dbd451c2de44b513b10ca6e204f831544bcdaa100874a6fda165443c7421d69551361c07a0f7a1ce3614dbf36f910e11b9aa9443d9ae11699c1442d10a5988742597510b1d287565c151070058169440c5ea6f350d32caa14140acaaa7384ff31fda6a287f429f0a79ec53f3de360a0a67e74d4fb38b282593eaccca3678c1a8c98a5e7224f8b3679c8a9094f7f1ce9e653dedbd66b48f7a181860270a9d9a69a4f7b6f59ad217a9bb53d3c2de83b4eef8028a327da4ec334d815a3934ebf12a84961ff8b1a2f0969932dce920568d49171c5c632d4e972a18a8e27c8ea938cc69a7ed45b797885b64518e32390c59238b4e3327da5e216d80fe82d87b51d4c2de9c845b716d87f25aa85b66e0474727da0b516dc9f616da00a9a68a321d145b716295fa164a5e21d48e3277885b538cc58a3009c222fa96dd38bce9a1ff4e2b00385920de92a137ac27a0af4dc3511a00936fd66a6ae9b3a11599d1358d65a1a14cdb81c95821c495a131dc5ea17c9af52f1c25648686350bdc43a2f584360bd8a4d1d4c72e4858bc61ce87525634bc798f95712d9dc9a76d4b439009d269664ac70358b668dc499311598b920acaaa8e547470738a85197ccda32d465b012a56917fca6691245b75b696aa2b1953d0b3e1562a1422324aa4b9056ca2e9a1834a17f815a9b08255056c65e0d29e9e3a68d62056878617f82220b385b636f8dae3718a2e25a865a1d18cca920832a4fb474728b896a34387460869a7d1d1d3ee4bc9cae99e832a4e1465f35885fe08882ce36b894e334822a095a8023439a7d196c9a277c440b36f8dc279ca26d056c34a056840a1dfa785102c5fe056834a088840a4419e9e196440b17f815a85d834e2ae835a0d282220b385b636f8dae102894e139cd1617d440b1028e5e139a6c244b44e70d6821a694a2ca47e440b0b78a5e102821a0d3835a3a69bc668e440b440910a44b873a2d0a721056c5fe2648256358834a16d82220b38a2e20a840a0ca815a4e19cae9a193ed056ca2e08a815a7fe84e64e2415b08a8cd23668159102c32a1df8dae3a6840a343865e08a93424fb8746332a23d197c65e4d093ee1d18cca6a2465f334865e6a8874639e934520ac5fe2648d620d2822216d82ce20a8bc67a7840a4bc92f608a84e52f1c34a20a85fe26482563588dea08882ce36f8dae0868e9a7a7840a92395e63439aa26938e7a31d8c7e4669a966a38b0a2f1482b17f89920958d620d2822216d8dc636f85d636b9e9ea008829358c34a7a785fe0d282220b38a2e38b8d6239e8e2938bc5fe0d285b608882ce3a68a2e4d7832a9a1a2ca5589fb25574d630ca8d6138adffa4d94deb1648349358ce7a9a195612d4c9e28a24afb0d4835615349939b0834920acd0e579882a4bd92f23e892d920ac21a6969a621aca251196c32a460461b9249dc517fca2e3d08349056c2de297859a1cf86d23f28fce3f08f9e3ca8f3a42e861a0c0a6d637a805e11b81120568af9139ce7a9da434ba00834a5cc84e636b82220d28dbe28b899217f8cba2c09d02196a4028b28c0a278809220d8e2a24a8829264c4e6088834a36f8dae3718a2e94d865917fc4e636b82220d28dbe28b85fe1968e321bae2ca09545ff13982220d28dbe36b8a2e196825617fa2c9196c96a358822a08693bd17fc4e61fd82560848dae37182220b385b60d28dbe3708a2e39785fe052865a2789d022da86ea1108bd215d84aa9858bf51fdc01281244e736b8dc608882ce16d834a36f8a4a3668a3a28b87f6264a2ca38b8e2a38ca00a13946eb6d89aae) (ReplayFast.packedGroup 6 0x24c93e24ce937e4f5912644793ce3699f4283b856229b89ca21190ba43390ca16a901240f902e42088ea23188ca2558c9605c881a2dd54fb4f893ce7d09fca77254df2b38c3d0ddc37603c92a1532c3360cb92e933bccee7d64a433a48c320888a4283241b306a81b201054c327d87ae7c4a0a6822a69a7408a3e240a3c552bc37283380fe84d80f608ca4728435073107857e0839071528c91e796547b2998e8a2a3546b3d79d11513ca6e34986a62df891e7b0884642691c2404a2b1508cb7e8de53ef24a81ed4f6c63a1264a1b28681ed49bddfe85151930dc919149aca422919cd144bc92a9df50f73a687721fe4d832b28ad630f49e734d8d82279507f020921941cc37284da5fd3fcca5e3329bfd3f4cd2e5044fcf1d98fcd3d0c2129874f1b1de87f13c4e3864a04c8b2478c893b1d4469a64cab1dea78632a4ebf0b78a5e2ac4e1f926a14536fcea61ff4d1b9d190dd339e3768f2a799069e25606983212d8cd2e44b4b4b2b580412ace6363f4a739294c1763464a17793a5029d24917245801d20cc76a809467734d8e5919ac1b6007454320c8a525758a16619926e49a866a3a68e92605986219d93da27d85427d497ae5f987122838ab119dc83219a8e9a19d466b61a88322d298163a998623488e5e29495d6537866a5eb8292795877a78183220b497e62d896d644ba1ea58e4b63294819a575466b61a8a52575866a1d087565f99ff25b5466b2d893da09a88322d298163a998621a98a16619986a81597522778d223678e5e38790d643790e22db9e1a3eba63219a963a0e2858692b4b63285986629788322d2981661a8d9e3978a52575926e49a89f6150827a90e97ae5f982de77e87424378f227bd9e1a1b5a63237980aa0b083fe58e8bda1fb821298784a12d2ca1620c87ce53783364f68eaa294927e575483320c93da19d88324f68a525758a166199e9e61a8e662d2a7a62a48a8e61889a627b8a327ac984679597e62dfa18e5eb4b4b29495d62d296d6511819a8784b4b29495d67a7986a12b8c1a2d28b6290f8c412d8ca52575a1e21de97ae28598667a7986a39988324f69c121a982a60ab98626a7999e7fe807628ca1ca0944b4b29495d628598667a7986a3998c1a12ba78e20c93da70482ae072999d20cca525758a166199f6a09ea71628c83160c688327a78dc21e0986a9e38c1a3999c6920cca525759f6a28c827a0c5816e9c5891a27d8a16619926e49a98163a0a43e883a70606681ce61698460af96d62118c1e20c85623b19ba621d9961294cb622d2981633993da27d8a76285986636f98623af986a3d08e9a28b8a522a4a20e76e891a24a98465eb985a09c8f1241f90c68f7963a2faa636322a4b25f94f1361188466188d262df89d640289967de99320348d4a164a7e53afd4de36f8b622d2981633993da27d8a166198ebe82697ad3afc2d6367986249b926a09c9e261d690de43890ea786904a3cea6320c3963a05ba6f261189d6984975283180fe9eda21609fa47136fcb4a8fe98152d8cb4a6058b628fe98612d8ca1639e9865285cdbe5758b4a6058ea22d893da0998ebe61a8a72299a22a7fe9ffe6169ec66189846305891e21189c63488e6e4a08996284ca162844dbf36f8f122d893da1ad86a66059baa5eb4f133af986a39b8d223c44b633af986a90d98162d897ae2d295d67df8e9e61886a23978d2e3c4ca6690f9d0261698468a892813afdf8e4f68ebe19dc6766054ebf7e393da7a795d6339c32a5374b632d893da3398dbf7789861339ce7229989de1ad8332575a7ba7409e065b598465f98b7e9104b632d8854349a926e32a981627d828202a96261eb96d661a85426198a667788a86618891a7969f0e6114cab27da0da41c807690b454332a85425b54cab9ee8b61150c67615093d919dc33219d95d5150c56230685422d8d5d62d2c32e5374677537833658593d9150ce6a367854238690ee7e98e6a367854238690de7869ef627d926e49a86762d297e678197ae7d386925d44b4b27d926e49a8a8629494de79aa73617c8ab37d3975119dc9f649b926a9c245431c3871e77397e5098ca669ea423b7149ade11b99e902bd1ca1b940931508a629b08a36302892a78489e2974893e164a54e19d8b6a0988b4a9668b42024823a2aa8aae2ac8f120fe81d689980ae901a13a985a3d641ca412300843636fa80902bc5920fa8e122d880ae0baa2352d2cb6a340a526943426397489e229886762da9e12164a54e150a6c228d8c0a24a891a8b28e5e904893e82fa402084824a32e8ce694387f203481d6072870e3af8c028c7964222e8caa2d2826202b90f65118f1a2df965650896493c6d4363fc9326593965658686a63c64ff33678c1a38690de7869dc65874b4b2d88b4a0fa4cab41ca8092dadd4625c467732aa5d22788592784a41250c8c0a24a893e2da83ea3fc965a19d87f13fcccaa9749e129048a6250c89e2164944294a85420a2824d32ae5d22788a621649e129049432))) (q (q (ReplayFast.packedGroup 6 0x9ea75a925813a23c88d22af8ace35489c202da00225744d318f8cf61f688f60cd8cb6134827a5b3a5d279293a642544d34ea93668a484d133dc7ce8b2863e3aa832e298893e30a95d932dc8f618f97b130ac2ee90847db18f87d92e4c8ce42a49171eb8292740a08a240832123dc63e97888bd236ccfe9009ee20928a663a2a6a67ffa125204c2821e981a5127e2728b1849d195c27a7928655203c80e2048915102c40a30a463f0cb8336031863e236927e26f9de223d95dd26fc9f282648f7298a686578a5d227c957a32d90ae32e89be2e48b41236c0c6150463f15092ea236863e8198d3e0a49cfa298a68630288f68b28e5e24f9de227ca43e974965a4f993e2367933a4e785621cc8c1a85182de6e590de0739ef66898eb21b5463f2369de28b28e5e298a6864f993e2297939e3e3863d236ccf67fc9e06298a6864f9933a4df88da4d74cf77fc8cf6966824a9009e063028a6227ca5d22daa0862d08d8e2aa89be38481ce9064e3b162a0b9359c19a1ec857e0c78a3242c4d632978f4d352ca629668b528a382021a14ce704190b52d8c9fe33d82465b282ba7f78b61336c7be6e045df7c1a10906ac27a298a496302944a24f89f234f96c68dd9e4e8019cfa08d81aa224965a02d85de1a14cb72979e212f7dd461274b638c58d8d2d2c93e9859d5d257c27a79282ee36e895e9bf8a4e2d288d1168ca3616840c70cb80c657696162d8438f0e38a852ddceaa7da8a3280b4b630cd80c64f74a9b78fa021168c27a27d85a247e82c1064c19208f45db007a26908fc27a792a43e007823d168c9f609e819a976423f7c1804208f85d906ac27a06a81b21688041294c9ca85a40c777880c5257c19e9d648db1cc8e7615888d916dc27a27fa41616d82e686a48db436869277748cb034a0b51cac5220f946730849de5168c5a2429452f15ba51113fc372107a7c1031c0c6253852e13f872a23286720cb95dd232c7ce49f87be81388ca3ba82de6e09bd615f858a0cb87e255196422d89585232c32e57d472b13f852e031a5e223187ce49f87be0cb872a15f9b8119ce43e16dc27a27f8d3e3399e4e9d29fce252820a35844ff14b85b60cd93e20cd939e0cb83364ba871e23282de39a8d9e29c89f2296893290f863e34f829225790361588c1a43790e67bd9e1a40e8f82420a736419859632e93d61a18d8e0e28b6e13f88da325463f1c782de39a8d9e4df935e19c9e224378cba3c89ef6786a7361b5920698c85960ff8bda4c48372162849e3d0863d257e7ba4ce45b70318d6514bc0c616d89fe82685b60cb852e49f95dd23ac92e2e5968d14bc5b628d832e231927e14b872b27f8d9e39a872a4379e1a419a632334955a46495191cad03619c953114bc94e03f857e9bb86fa09da0ce14b825a8b3808e07883e614e9b8114bd0721ca8bea14b48cb39a8a5a3349e0285a48c70cb9cbe578475324b88b11cac57e41c852e30085666e4471778192e916dc32e0cd93e24f992ea90f9ff23108d9e39a933a40d856230690de786a6324c4858a6e543b71cc872a4cb4227869895d05cc3b60fa40c7231832e05c80c653095d9031c1721c588ea0cb88c67e39756296894e03195a292095ee2948cda1d49581031c1721c588ea2319f8e5d5894e34389f609e82c279e80c639788ca1f9a7167da8a320c581ce6dc9b9a166a22d031c17223a88c67d287167e3975608a8a5a031822605c97b22319f4a23a85b61c589f609e82c279e859a1629b71089d7fa487977a5a985b60894a6f0b7a76d294ce8257b48cb3a097f91c5c172231871653087d91c5c8c67e3871639788c605c9f6a9c58a3223289f66a148cb3a0832e57b47172328716231896327d919116dc56216d4717232817223a87160cb80c6568952257b8ebe55040c7231827a44e88c609e81721c58c0258f80c62fa986d031c9f67089c666439b5a38f8e3a71780c616d84e26c648eb23181727d487d9232c8c605c9f4a1f647171c5977a1c896a5231c17222fc3364f7481b2478a511c5c7161c496890c9c7b20c9a25600788bd0c9c7b20c981b626f83211c6dd522fb9ee9151da0a7a39b310d2c7b215542970098276846417305c832e7788d363a487ce0a5834a3928ec2253881a151871a231454712b8532151853e14688ca3a095dd232db9e6c89a2e6d98566028811a9f7817a2a68efa3dc8411231ce9227f8d367d68d9232d9de29ae94de345488f2b094dd18acc320079e710a5c81a1f38d363a489fe3649f5a9c59f6a47b892a28b8a323928d4a03fa0060ae82ca18a862e0a583e615f87b673c8705206ce9227f8d3609ea3429c59f6a28989c2223a069185de9a83245ab0ff854d168ca3e0c5438f28c8315089ccd21c886921fa9f3e3f78fe22f88bde3e98f9a4078616187895e7728962168806e7d7838e3ff4173532a7a27788e9290fa20e47b87b21eb833605c8e824f841733a489f22a4891a9a18a2e0cd91ee1c3939e0b78e928328c0e2969f5a32e94fa0858226) (ReplayFast.packedGroup 6 0x318e7e04e88c60a387161d389f6530888b19c95951d3c13a231828e1c583364ba833603182921eba43e8229fe60c88c0e740816e4e78a0e42e90c6404904a4f38b5a4f5898e30847170318e7e33189ce1c5874e1cb957a2228d261a88c2a15895351d3c9f60318a5a22f80c639f97761d3a76922fc9f639f8cc634986a2828874f0849ded1c5c0c60cd874e15887151d3c74e4cb472334986a230a939d1c5c336031937e39f8cc62738d261a8888a30a87224cc428f231813a0cd824a0a387167d4870b40395590a3c3360318e7e3318a5a0a39f5255e8d261a8a0a20c7c212833428f39f8cc6273828e4b492da1c88562222428f3718cc627387a20bba43e1c2801e47d92567b3831e8959fc223f828e4468a7a4df88be156930291c80f207c48bf39f888a1c8933919cc6729da488b1a88889064c20e064488b741a5711d3d33234986a230a424b0cb80c61ab80b60928e861509f0a0308b7e349874e0cd888a27d8a663499f8e740a09a5ea488b299888a4bf92e63a29ffd222ca66740937a7f893d11d3c0c618f80b615085e63438cce1ab9bed092c0c61ab80b639c8d22030854104ec0b615040c3296822a9de40b70cb8a62740824a031874e25d8ec2030955a302891a02d972204ea7ba5d29e5a59b413b0319e32438904a3488e725c2a5a25d240c30cb8a6274080c63b08e721ab824a2788a62302891a03082de2f89e324388d6e04e45df978957504ee5e25e740c302d959630280c63b08d2239c86ae21f8e1602d824a2788a6209ea49694a821208da58a28d80c29ee969d030c0c63488e721ab887e38587ce04e96321c387ce38580c63488e721ab887e04ea02e0b4819a09e9e4a925891a03092129c240c30318e7238586ae2758b7e35b90d628280c104ec7ba46e914d030c01e0318e861ab8fe63c987ea0c0855a052a1b217740b7974824a02d874e25d922a0cb80c604e86ae02d80c121fc56247f873277742bf3058c9641e901278f9eed04ec13a1d380c676f810904ec32e2989d02031824a02d874e25d88be3b080c357289e29628c0a2468e862988d6e4a095d102dc74e36e824a2788a6224f863e496827a0bb9e06773a75a7d4a4962938c0a23c813a234893e2af8ad62b38d5227080c202da619092c3360cb92ea2989d0229889e21d3891633f896e7b8824a30280c62369dd62468f423a188162daa43e4f389d62df8eea79686a24e79e32438900a21f888a21180d24e082be4cf4f431d3891633f8a6273089e225b9ee20929d0284948db1d389163d088da3d34f431d3908a72f49172989d020cd8f422458f4203186ae3dc80c639c89e2298832e30292e6246892a35b92824bb4f731d389e27b28f423d3c32e4bf4f434d7874e27880c61ab9ec63978ec24f38eeb302891a90f89e22988d6e79690e24a09e324e89ff24cf4ec31d389e27b288c5245c32e4b5474f031863e1f3874e8b28e5e3b089163aa8912311d4c257749173b0a2ca397874e031863e1f38eaa2448c4635389e2298893e0a489162704ec31d389e282680c69dd8cf68b2874e2788a6224f863e1f382923aa89168774c2b2958c292f8cdaa2f848e7239a481372d2b689e41ab78181a919fc67e0314a0f2958a0d2a7c5ee2a74da327396350a7ce8a0a74d330149fd1171cdca171465f34c865d2a8cb0e2a8495b2968959340c0564804cb70229dd518fcd5618f403f00fa6d930ace7e4524c132959e912f8c74245b4b5b39e9459283ce7e91448e735595e91d3e2ca39780c61f38b5a24495de2d687ce031a2ca397891255e88e62d6874e1f380c68b28e5e24495961c48a0e9169559239cb5a1f380c68b28e5e2394b5b29889e20318d562d696ce09ea4969749e4a6cd824608d93a60294b5b0318b5a1a886b64df4b5b1f3a2ca0318d563aa874e0cd937e0cd8c0a24a801e974a2ca397891a29889e2031939e2d68d6e4f34b5b1c48fe61fa85624488d664ce474f1d38be20a0a2ca30289e224f80c635587ce3aa917e96da3c62d680b60b24be3031a2ca397874e78187ce239c91233d474f8b28e5e03187ce1d386a21ad88e624488be91692d9239cd561f3a2ca298893e30a474f29880c61f3874e32d88e600a95dd239c74e32da2ca39780c61f38912311474f031a77632d957a340a58a97480c632d8d26847a5d2031a7768b28e5e302891a35594325728a6227880c635b901643180c62df89d629786ca46395d25568846332874e3fc9d662399f92368951a3148c1e3048be2424953d340ccb6031a77633dc3364ba4cb78b28a6224f80c635587ce30acc2a3aa472732b872523dc7321c7933122fc6a21ab954d1f6ca5e7749dc656a44d37659f6d0afc3a615f83ed031c0c615084d2302832e29889e218f95da1f6827a7d182460af8d02949a0bd1f6c63e22f44d318f975618f83368b28e5e32d89e21349eca23d87da33d8e4a09e97ea9558c0a3f192929c24e4b4ea93663f193f933dc9e27b28c0a298893e36e96e20bb8a4e4f79dce)) (q (ReplayFast.packedGroup 6 0x6a803e8d29552559952e55a95621d2832d06ac0b65c795565d09746599874a06a973e092a57a2c0425f097803e8d295e20ba95ee551867e56942eb8d295da297a42e084837a18f403f0a0877a32a96c65b3803d097c28227d80b6097958e54e95c257187c21d283fe56fa75634f85961a28f7a35883c67f6425f02d825e06a82ea5f6983a5ad8daa1d2a426437901e421a57a60c42eb06a825e0ba849d06ae3ca8dd81aa16d449f02d96b25f5874a0eda57a60b43b785a8a062618a9a42e42eb35583fe1c38289097c0b661097de95d82ea60f81aa60d9e16272825e60342eb02d9842355810a433902e421a57a60d41b315d80b606c935a4b5932a4d5936e4da9e561d28a320b99ffa4d983b6127824906cc5760a381b24be92fe4b492de3ea92f67ae8cba49b87d906cde560a4877a28c82ea0b983227fe868206c93ae4d293f619fcdaa1d2867e90941b37fe8a5e06c93aa4d1a1464379e1a7748a06127ccba2d4854106cca5e7fe8cca77490ba4339e3e40b91e64218542278897a2d4a2c293a844230693323fa85864cf81b29128dea12746837958a327fe82921de83220b993fe450913e4ec93fa04290ce40b908615089e22d49d2a16191121a080be35c944241d45770e5876687a4397781813b02d95b1047c11e04e857658587ca0e5870a1b79e2a56046df58583961c28ca25568fc61b795a51c2cca20cb95865598fc60ff95a50e5d5f6562954a55a95aa297a1be0b7a7223328cd20e595f11b7cfc629786de83085424378cd264a46df78497e919fd0de4078092421854104cd75e19f987609e8a5e1b7854233497f20b7859a83b870e1cea00a9a691be5bf91ce04c46df784987119fcd2619ac0c218fc09215045770478575177d2da4bf92d63f192dd15dcf8e4d744131d283ff33282490edd35620e93690e5de12150413b02d813a0e5957256395c63f195550e5c9f61ee80b69a6a00a28c82d229182e62a185d29e383960ed8c1a709874a1d597710edd67e5a58be259943971ee96ba5d1979a3df97dd04ec0b64e5935a4dd8fc64f2411f04e811e90e962257695e2577832e54f875655e432f0928cca556411f04e8cb204792f64b58ea678482cb0e5854104ec0b656c80b60a39dce9d6870e90f981e297982236782ca4379e1a7748de632e8bda04e973233485410b2cd9e8308e1a306967d0afc0b6608428f02d93b5092ca5e3e2420f02da4865d1979a60d80c31a680c104ec93e2988c0a9f3a5d202b81ce0708bdd047d2fa4b692fe4b592d22978cca1d59c8a830410b2979f2d02dc32e02d40c7296854102dc13a29980b6031810a29c8e720af854224c8a5a0ff89f60839d022a1892a56582de36a9e321c790de7bd903a1b586de2018bb204783b61f786a2177863e092420f0ff89f604282be0318e7204e8a662a1891a740892a08386a21f785de0a3824b978957d083c10a3858a360ff824a04e8a660af955a0838dba27d841203f857e03da6ee0b29e3a8434413031810a0af8d2239c887e54f43ff0428cf60afd6160af43b778c90ee3fb90e2412871e2738d2239c8d6a21fa13e9138b7a2dc8cbe41a84110cdc7a69e181910afc3360af813a2999d024f342bf0318d2239ca43e0cd83b60afa7ba0ff9ec21a887de18f93810ffd09a4129e3e4a09e324e842bf0318b7e04e83360eda43e02d85422738d2239c8dd609288f60ff85760b78daa78c9ec235790de1a887de32e9ef60af86d21b5859618f933e1008b9118fc91e0a343b790f8d2239c9ff278183b615d9ec21a887de4cb9382247a1c115dcd22426904a78f928247f933d0ffd3a252893310afe43e4d89352247a7ba79693290a3cb7e0af410b04e80c60a39f8e042428f33d80c618f813a2999d0272f8e8a65b83360a38b7e4f3428f3a19c59064e69a19a80a904ec32e064813a577428b7c4915d04ec13a0a3828a1f3863e3858b750dec9ce33182250a3c24a064828a27d828e55191c659d91be7d3428f0a2819204e8e16031863e1f38eaa9c5a20e0a3891a79695cd0a3c9f6092a43e007975a49d9f4d0a2c28e064c0c604e80b6150867e1f49efd04ec32e0de828a18f87ce04e95de7d28b7504ec37a0a2824a15d8c460a281920de813a03189ce1c295461cb95861588e861a883fe1fa423f08c823d1c2d6160de457727d95f64a5929a7d3976d064c32e0de828a064a7ae5774193092828a0de819278195f64039565064c37a0a2824a1f381927d495dd0ffcd263f9904a35a9ec22db95ce03f9d31064d5f64a5976e064a0190dec28a0a3c3364f8428b0cb80c639f813a092828e231828a27d837a0ff870a22243ff35387aa0a0a0e627da3d2589437b0318e7e3318a5a0929f4a55e8d261a88c1245ea0a230a821256588162f6879e2fa955a54685768efa4610a2c8c60a3813a0cd80c609287161eaa7ba4b590fe43ea0aa4b782de3698a0e42e8fc268a83a615f828a19e85961b683fe152818a89aa2660dea5911c5d2ea7fc87224df428f) (ReplayFast.packedGroup 1 0x1e69fee895816e06d93ba09793be33481b2774425f2978a623028b522468cba774a0b242e41b377f915906ae57a4ef411f047857606c825e))))) (ReplayFast.packedGroup 0 0x97e24a17441b302d93764f1935a4f292e22978d9e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,276136600307032579931655714),(2,7154040715702963204),(7,105667),(10,15144094855711),(12,45172365),(15,4546431814634389145),(25,39222266389),(31,14524141822477),(36,109249),(41,1792582477283928380548),(42,13357122403993),(43,7755020648674987),(44,15829952974473),(45,33309),(46,16934037429895),(48,2310108438557649437),(49,55622173),(50,8670227170405511),(61,47526533),(64,103065),(66,6849983639420955165),(71,1201808625127895395219992),(76,161304054644274933956792297221661),(78,25811237917),(86,66975412),(87,11437948347356164),(92,15973970960548),(99,27971652747),(100,13080231231129),(105,3501490389229841540),(106,2347284864724343226392),(108,161304052231164216603749568231960),(127,14675322630318099),(131,1201439906701159356232221),(136,31998186671),(137,1182883855358457063956),(139,13150429730447),(142,8319476780027949),(143,6379525284113030),(146,2310320030674353181),(149,28501422229),(151,2032787560065796236959),(152,66429121),(162,2347284864729469501081),(163,25809664536),(165,2273100447006618366611),(167,66976494),(170,66410540),(174,40183944),(175,34141699101),(177,14519704529477),(178,4619157495250709021),(179,16384817995466),(188,20081805642249),(189,4511847916955588779),(195,10066995192540174),(199,78357),(201,17546997218948),(203,851485570018389853223965),(205,24607800985),(207,20079522630148),(210,4602057618635701902),(217,4582213355589885484),(218,20075361097253),(219,14539958832373279),(221,6415673747377285),(222,2310320030668073492),(225,15692245060228),(227,14871366020238),(228,20210785996294),(229,13219286236189),(230,20217228447238),(231,20217230544390),(232,10351222040579590),(236,6838850032593573),(237,1182883853224119134749),(238,15829952974470),(255,2310320030660192797),(258,4620673727438872226),(259,10492234943715371),(260,1182883855697616068125),(261,16246129318413),(262,10492234943714826),(268,12805221734026),(269,16105367754923),(270,16103756617354),(271,16105367230090),(272,16105367754378),(280,9019315931119661),(288,62215845),(301,2722085075703178204164),(308,28635650213),(313,1192272524470409933957173),(316,10351841726713381),(318,6903389177123722254),(319,12874881522316),(325,66974421),(327,4548370188807264916),(331,12461758829708),(336,108628),(337,8385998039310383),(359,8595173534886425),(360,8951423244779161),(362,8386960926002219),(364,10774465837557287),(369,16937804199605),(373,16655125670067),(374,7260028340346500),(375,615014358431917407374686744),(376,16655125669522),(381,16791486146613),(383,66428617),(385,9023990740877365),(389,2365785690349556040866),(390,1182847685825552740381),(394,8988677133917858),(398,4638442456232577172),(399,98900),(405,3897947000169375890),(406,3699313055898121),(407,17419647444658),(410,3481290842866215453),(411,43514104329),(412,1021721798097765565494813),(413,17557086395582),(414,25549431974),(441,7755020111804075),(442,34407002261),(443,7755020110751403),(444,25953132703),(445,25550480554),(446,33460399240),(454,1211282345517047767194274),(457,1192328171231148715618964),(458,6732333229885576),(461,6768205724679711),(465,41759368),(468,31191304328),(484,17136296487583),(509,24199113355),(515,62490254),(516,3501244098625221252),(518,22962927590943),(519,22278551144964),(520,22292118931989),(521,22278554290692),(522,62246572),(523,30657319109),(524,50689711),(525,30654171780),(526,2292234983696791069),(527,30657317508),(530,7614420736086148),(533,15833180736585),(547,32677665966),(551,28509047433),(552,9024618758498456),(553,8736602387934743),(556,15970888681608),(558,45125676),(562,29032788489),(563,32796665005),(569,4548368741397228062),(570,33472983688),(571,13449243308649582),(576,32130567823),(580,25803420191),(584,33470905520),(589,14539545719369269),(590,13238136266059289),(592,3500504126224409732),(597,11970670340647492),(598,23376048437785),(599,1196791651876455389144196),(600,24339110553),(602,4548370808364689556),(604,7755433906367141),(612,14521833117197),(613,7588219999861902358),(623,65367705),(633,9024756609571544),(640,49903267),(644,1182883608654325521990),(645,2301058651378364265110),(646,27963496072),(648,7732475925962986522),(653,130243),(656,34290900655),(660,2310320025831238173),(667,605617491631524475071005),(672,34426171600),(679,13690644608068105),(680,17694792733395),(681,7011619336587609122),(684,1182846661761867471386),(689,2001219398951767044),(702,16380783058595),(704,4548368743013608000),(720,32809003720),(722,8882777867004570),(723,8738251657244184),(724,8600133710196882),(726,13237930111314505),(728,33476143769),(729,8811239537977997),(747,1155014946033760753178),(753,8599577370372740),(754,32132142730),(756,17273598334602),(757,27291900075),(768,66181804),(770,109264),(784,34154060974),(797,8953906156915894),(802,6633810580965727817),(804,6633810855836278829),(806,605581067329868977434672),(809,7330466882428973),(812,25953131167),(813,31327619725),(816,917894696594267584400516),(821,6708858778852837428),(822,4582425427145997377),(824,1211263484088794374298274),(825,33474843332),(826,17618138128559),(827,34291970741),(828,4494221511301360290),(832,22279761463817),(835,17350658468020),(838,13484427404408365),(844,20080191621641),(846,29031207047),(849,6697837128670873),(850,2273352648788817300632),(857,4601286107621835935),(864,32132127907),(865,9024334608812681),(866,2365731645361000375961),(869,25682597543),(872,4477021452532792),(877,1197013482093740928878730),(879,65372848),(880,13284240077358),(882,4294759441364491396),(883,2319560567163282093730),(884,67238608),(887,26130613856364),(891,8777570231616674),(895,32931145365),(896,34426185964),(897,66976500),(900,8178604278111396),(902,13449243308645438),(903,2310319816176327197),(904,10488935200871949),(905,33461973640),(906,6803115097002117),(907,66945712),(908,2292234984097606173),(910,3500891359399186566),(912,130753),(913,4546183591933524505),(914,615307182047130716229876248),(917,2365785690005681306786),(931,34291942078),(933,17488627736768),(939,7009925527627107332),(940,16377527948815),(941,7498148007314492438),(942,203559),(943,2310245324263545373),(945,13284239809582),(948,203529),(950,207625),(953,201485),(955,34409627289),(957,199439),(961,207631),(962,7732335187937758230),(963,81830012032865544211203099652),(964,1173551656132973203976),(965,215833),(966,25952084127),(968,213789),(970,219933),(971,221981),(972,66976446),(973,2784589848002070),(974,219935),(975,204577),(977,201509),(978,1154648567740374532),(981,20281911675908),(983,199463),(986,20080193718788),(987,199467),(989,2328763736210811415065),(990,13081708100661),(996,23130348164),(997,201523),(999,215861),(1000,4263158111562269),(1001,211767),(1003,215863),(1004,17616384369796),(1005,4512334934207001),(1006,2165848316537745426),(1007,204601),(1008,211771),(1009,4512334934207005),(1011,13288005790361),(1012,310085877600743578916122137),(1013,199487),(1014,208745),(1018,26267917524539),(1020,605618033333971493874205),(1021,201541),(1022,203589),(1024,208709),(1026,215881),(1027,17548613347993),(1030,217935),(1031,213845),(1033,8744182524436),(1034,17350658477780),(1035,219989),(1037,26267918565935),(1040,7083676930625537058),(1041,16455825729186),(1042,215929),(1043,201589),(1044,22279762250253),(1045,26737793322511),(1046,16312200422059),(1047,13150431041165),(1048,7155734524663464994),(1055,14592593963661),(1056,217969),(1057,23380884744733),(1059,2292093077302303263),(1064,67218128),(1066,45152300),(1067,65352342),(1069,17139119786120),(1071,605618015212231006646325),(1072,3429292609879490194),(1076,16860476164749),(1078,26268053302831),(1085,34276210352),(1088,2365440911111895673381),(1089,45164173),(1090,3357094071376838196),(1091,3357022184479157812),(1093,25546276491),(1098,34410428079),(1099,67236559),(1100,12804953030287),(1101,17693038444175),(1102,6556273527832214),(1105,2310319541298420253),(1108,1182775521852161026580),(1109,2292234987869616190),(1113,23381431069204),(1116,2310106169204566557),(1117,4566277651749479556),(1120,3356741605426269316),(1121,1182775522678407211540),(1122,34273582745),(1125,3886305449745495649817),(1126,4294123575326563882),(1127,17557481424577),(1128,4477016615448117),(1132,26217609837),(1136,1182775028582410907161),(1138,54105771),(1145,26267918594670),(1147,66974398),(1148,13491065852421),(1149,34288006815),(1150,28501427861),(1151,26267916730927),(1155,18145167022601),(1157,17419637986458),(1158,14592593963652),(1160,5992757277250575),(1166,23130348169),(1175,32795871285),(1176,16241463466029),(1177,32792193077),(1178,13976006909613),(1183,65355417),(1184,28879257640521),(1185,34156413054),(1186,16105367230093),(1187,34154072750),(1192,6415673745019014),(1199,8954181161429696),(1212,9019316742717485),(1216,6133920911614488),(1221,14592733424269),(1222,17411173078170),(1224,45154860),(1232,8385581939973674),(1244,45161095),(1249,4475042309858454060),(1270,1215939407795612054800532),(1275,27829279880),(1276,4547097972903799320),(1280,38866969),(1281,8954175513229423),(1282,4584534561286322205),(1283,8954169065012348),(1284,158763969405764287012009438745),(1288,2310107888001245198),(1290,2310320028923227679),(1294,1903622876131708168216),(1295,4474619545753245726),(1297,25954172462),(1299,2310107888001248793),(1306,26745981390345),(1310,66976464),(1323,6838229944059033),(1347,34291938975),(1349,34007774879),(1353,14591654439565),(1382,3717521260913914910),(1413,81561),(1416,65372845),(1417,6838367380127385),(1430,4439156316495236758),(1436,4474831203893042740),(1441,17350247147173),(1444,4582918419585228352),(1448,10384756063343622),(1455,2198590496517460352532),(1456,2292234983696790041),(1465,4512205958834713),(1467,2002345781909787654),(1468,2002451335026054150),(1469,20275469224964),(1513,4546677822426763830),(1533,2328764796002597368885),(1585,17209454072986),(1597,31184735241),(1614,13449243297348667),(1616,14519709495833),(1620,14521590422153),(1642,18151609471492),(1645,16654588274325),(1646,18149596207625),(1651,16455824940206),(1685,31871060013),(1700,29584614025),(1708,20217631886863),(1709,16241463478317),(1737,4294123298166959667),(1738,55390856),(1741,7755433907398788),(1755,2310108438557112857),(1758,55413413),(1760,49897537),(1791,605618033333973108701272),(1792,2356471999337510821538),(1793,34405941313),(1826,13484427681523804),(1830,17209452206731),(1831,4474338760936452153),(1832,32005804240),(1834,2310249382204698132),(1837,4566173758381447842),(1838,17075374771400),(1840,17418838718651),(1841,17626474052795),(1842,54366859),(1843,16383207117454),(1845,17411172293279),(1847,13833189533832),(1849,8847113526539938),(1850,2125489689979423114394),(1851,4584082121400360090),(1852,16454879108267),(1853,32132126375),(1854,33073499286),(1855,4474618582875257880),(1856,112841),(1859,8741556647447688),(1860,20217631100425),(1861,17074569464008),(1862,20217227660815),(1863,16447085301389),(1864,4511953470075001003),(1867,16174089332370),(1869,13081847360166),(1870,31869461163),(1871,55675557),(1872,28506688165),(1873,52529829),(1877,16860746438821),(1878,16318114931866),(1880,34291936943),(1881,26130613856301),(1882,9058839049895598),(1883,17693044735659),(1884,43517250069),(1885,44911245),(1886,20280848440364),(1887,6838640511356036),(1888,41756302),(1889,12389946041485),(1890,12393570708109),(1891,16104159270543),(1892,153381),(1893,26488166565),(1894,32932193941),(1895,8424967100011662),(1896,2328765853883132373140),(1897,2310249455769659924),(1898,8811239545853579),(1899,31858448013),(1900,31871062700),(1903,34291938999),(1904,17486885510315),(1905,13378874294433309),(1906,11971292036370964),(1908,13378874565257308),(1911,13484419343478832),(1912,129785),(1914,5588619561984085017),(1918,26268053304887),(1921,49114783),(1922,215893),(1923,33461973652),(1924,65383105),(1926,213885),(1927,31192879752),(1931,8812748686059679),(1932,26267917517371),(1935,211839),(1936,16309915047562),(1937,4477021452532756),(1938,41757835),(1939,33468265108),(1943,33467740819),(1944,17411174394527),(1947,13081847360170),(1949,34426189044),(1950,12806297577109),(1951,32140284588),(1952,17349179200172),(1953,16797136956052),(1957,12392631184013),(1960,8777913827689634),(1962,21380013195),(1965,13449243308358715),(1968,13238136269738552),(1970,66976472),(1973,66433217),(1975,6849983639571445845),(1978,8989020060222626),(1980,13449243309403679),(1981,213819),(1982,21381067406),(1987,52769430),(1988,29712019103),(1990,11971292707437081),(1998,1182847685960440756761),(2002,34271477401),(2003,7613180285632153),(2004,34274623129),(2005,17626477228734),(2006,66974452),(2009,17626208778357),(2010,67221657),(2011,28639844517),(2012,32796664995),(2013,2206696025112509980728),(2014,5912387943879447048),(2018,31862131372),(2019,66976409),(2020,605618015213882967109688),(2021,17625667169945),(2022,27019522708),(2024,8918925657080994),(2026,129737),(2028,2310249382205471257),(2031,9023440718200877),(2032,13357122403972),(2040,34291936927),(2041,34283548319),(2043,25144671886),(2044,49110687),(2046,65386689),(2047,67221705),(2049,33468265096),(2050,25543128217),(2051,20217633197574),(2052,27954057231),(2053,64828040),(2055,4582425151189888142),(2056,13449243309435966),(2057,50691247),(2058,6836922120737924),(2060,2310249038611765780),(2061,1018521121182705796004482073),(2062,66450128),(2063,23123008132),(2065,8883537141147848),(2067,8949636802314815),(2078,17626476151483),(2080,26267918594639),(2082,34288004767),(2083,57778377),(2086,56716953),(2087,31325260429),(2088,1182775522676794748948),(2091,32140282028),(2096,13449243309407287),(2097,56701590),(2098,17626477228782),(2099,78484),(2100,28506688141),(2101,16454879106703),(2102,29039080072),(2103,521695736133447875720623723078),(2108,17350658477748),(2111,1182883853432964804127),(2112,8595174071757341),(2113,1192327575344148846504477),(2115,3500961728142839940),(2120,7445551224578154575),(2123,27295072946692),(2128,15692245060237),(2129,26268053304879),(2131,12805624387215),(2134,4548370807282558100),(2136,16103756617357),(2138,2310320026237037085),(2139,3500820990655270020),(2140,13449243307572271),(2143,13484427412301916),(2145,28398357083703),(2146,2328763740058706799668),(2147,2310319753499799065),(2148,2310319755110411801),(2149,2310249386641485844),(2150,16243748067980),(2151,31855302285),(2152,8949357888204312),(2155,7332601490144943),(2156,8951010391049870),(2157,31865277077),(2158,17626206951644),(2164,32928516757),(2165,12117487982637),(2168,34409627278),(2169,8954172278895223),(2170,50691245),(2171,6768202503454263),(2172,605636478914483663171097),(2173,520199608588817691063318),(2176,63822508),(2177,6795586052321743382),(2178,14250881662618),(2179,131273),(2180,60920518),(2182,25547325078),(2183,25949978262),(2184,17479206497820),(2185,12528158519831),(2186,67221711),(2188,4548365023019285017),(2192,13081846046381),(2193,8811239545847443),(2197,49888915),(2198,605618014297158561328693),(2199,17075375286452),(2200,25550470798),(2201,13353360102537),(2204,15147331820165),(2205,17074032593096),(2209,29712021162),(2211,4403268670215775896),(2212,4548368810390939288),(2213,1211263844870033907473058),(2215,8883537142180019),(2216,14821433013735992),(2217,8388131031955086),(2219,13080902530100),(2221,17341512473140),(2222,16454885153966),(2223,8742179559805102),(2225,15147331832453),(2226,131285),(2227,14592727393421),(2228,16448965138603),(2229,16448965925035),(2230,16240656586797),(2231,9018900389845541),(2232,51206285),(2233,28494080647),(2234,28494080651),(2235,8601641915345572),(2236,7330053753970733),(2238,8174891000975405),(2239,16447354001037),(2240,8174891812573229),(2241,34426178245),(2242,17073763371081),(2243,16447756654218),(2245,61180553),(2246,4259643996797228708),(2247,16241461893165),(2251,6886012574018330143),(2252,16387093913223),(2253,166665),(2254,22343495977988),(2255,32123213455),(2256,17556939292313),(2257,31856088719),(2260,20217631100431),(2261,20218436406790),(2262,18149594631172),(2263,39489129999),(2265,20217230544393),(2267,2346201817042747686455),(2268,20218436406793),(2275,25952083629),(2278,20144472722436),(2283,2347174807600317938838),(2284,31865277060),(2285,31865277069),(2286,50684033),(2288,15968870161032),(2293,4259643996797229732),(2295,67207853),(2296,4477021452515865),(2300,23450554263660),(2302,127681),(2304,64072388),(2305,16793505459893),(2307,16799270754357),(2308,66431681),(2310,25140472974),(2311,4548369845209876628),(2315,48050836),(2316,8951012270366371),(2317,66421401),(2318,25953123993),(2319,106143),(2321,24607800974),(2322,57777865),(2326,55929497),(2327,31328406148),(2329,8598479468276272),(2330,66945726),(2331,28360124552),(2332,6837678436326022),(2334,3357023152484193412),(2335,8316592448919611),(2337,8950049109503552),(2338,3898583485611842184),(2340,13414058129674296),(2341,15146913442949),(2343,34291942063),(2344,50687663),(2345,47531668),(2349,4294124750164023974),(2351,17626478008540),(2353,17350658480852),(2354,16310720350869),(2355,16311526185131),(2356,66184941),(2360,16237689074201),(2361,17350658479828),(2362,17350658479796),(2363,31461840522),(2364,66181863),(2365,17350656381640),(2366,33885112491),(2367,2346021459751724148761),(2369,26739136286214),(2370,4258131137920064164),(2373,16378903745671),(2374,23667754636),(2375,16311525660298),(2376,25924455919151),(2377,4115038294071675529),(2378,28640880772),(2380,62216355),(2382,32796662420),(2384,32945562283),(2385,16311526184586),(2386,8175923412948644),(2389,8953901983034518),(2391,16451784218760),(2395,17074301029576),(2397,8950049647425088),(2398,17488635079360),(2402,109263),(2403,39879199),(2404,12599332522120),(2405,27963503246),(2406,64072340),(2407,13238136257932825),(2411,6782042823091343448),(2412,31865278661),(2413,34288006839),(2417,4439965969907002511),(2419,57778329),(2420,109257),(2421,20418149916),(2424,93849),(2425,5372203513187933706),(2426,8878989144768023),(2428,10066998415078414),(2430,23256963208),(2433,31722920588),(2434,3176519542901857837),(2435,14588969297037),(2436,6777926045390630453),(2437,16317309628629),(2441,29578268736),(2442,3523394274593796),(2443,15973969125028),(2444,13378874295999005),(2451,8883330581113012),(2452,4566454058410396309),(2453,15973969125000),(2454,15692245060245),(2455,16035842443925),(2456,13378874286303789),(2457,7224818159113),(2458,8883330574543013),(2460,8883328695494835),(2464,14786249448026686),(2465,66974428),(2466,22279221418505),(2467,5216919218305548),(2469,17626476174523),(2471,17350251357876),(2474,25953132205),(2475,17273598859435),(2478,67215001),(2480,66955969),(2483,18151608947206),(2484,18151609473545),(2487,28367202948),(2489,8949361646300724),(2491,46220936),(2492,27028445849),(2493,27023972488),(2495,21381067399),(2498,7614212822613657),(2499,48050709),(2500,10774465702553106),(2501,67215513),(2503,9023439911321645),(2506,1178105532474941811018914),(2508,34426678943),(2509,11056491107476509),(2512,8671391780514953),(2515,13288005790383),(2522,2310249382205471252),(2525,16808968735),(2527,67236560),(2528,34274628767),(2529,49901219),(2530,4638618518221577352),(2532,29031213079),(2534,8774264564563609),(2536,34290890399),(2537,65380545),(2539,25144671897),(2540,41759380),(2542,48062111),(2545,20217633197577),(2546,14328299897014344),(2547,16797136160921),(2548,7009926146103710212),(2549,26666380561412),(2550,10382554892604422),(2559,6204154116071471),(2560,66975481),(2561,16798872593585),(2563,56729729)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26817,get4 s26817 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26817 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d681b60cd83fe02485425d5821e297a6e60dea4fe7ce433729781b60cd9e06024854208783960de97550e5d76a9da97290cdc1b60cd8d9e29780921508932274821e0de974e5c4a43e5d8884687c43375da971a9b986a67ce863d06dc1b659083960cd83ff1de9f127404397086829a0cd877a7818396024854209583b65fea43e9ee987a31096fa30596bd0edcd226db439762098561ac809245c85410cdc29a0a280921508256343859e32c820d0a2d8825f0a1e619a420f5ef8fc65fe41b70a681af0248542095a10504cc00606b8131064c91e06441af02d95b202d81ae5cc41932768d2e06441af02d81ae60782be36796e615041af06b80b660741af29881ae74082be06da43e02d981106dcc0a2468d3e0a48d9e297893e27c829a235a12259690ba3788cba35241af0af8a6206add0202d980690f80b6302891a60481a72768d9e02d8c162118fd25e241933058846504413300180b60a6a57a15082562c08d0e0879a7d001c0067788dd642a813206a819202da43656c419390d8dd642a80b6735810a15081925f5983e5cf8fc60cd9791064cdd642a9cd690d81920cda43602d97323488a5a02d822a4218cce0309022461977278f8b7e3fa81b5064c0b64939252589820d042e43602d810a49097d648f983e5cf819215d410b09e8a66925a43602d928604281ae0a281a606d8fc65cd85fe5cb41b75e385fe5e141af09ea49602d85b6235801e1e9a786204410b09ea49627d8a86246832e02d973202d810a069c7a6911a25606d81ae0079236330410b348a5561a081a61c383960b78daa7ad90de4389ef6412810a1b4439702d97c90cbcd22305832e2118a1106ae43602d81aa555a43602d95c656f8d220e595ba296822a33380c246195722df82827c395ad0e5c0b690d95be27d8a662a1891a0e5892a56d439754e95c630689f62358c42644832e97495ad0cbcd2229c8b7e4a08846837425f2df918506ae43602d81aa60641b302d981906ac1aa299a43602d81b2097428b5f385fe5f1425f02da62506cc9f62a1891a06ca43e00792369c241b32df89d64a0884640288ca22141ab90d928504cc28e047cea28f7410b2759ec22df85f23574007042964202d962e04784ae0018ea6097a2ca7da8a3222e8dc20a24007590813222e885a001952254281b254a400702d962e9eb803e15e800504cc0b658b931e4c992ce4c1878222ea2562758e324c29e0606a411f042964202d962e57e811e3a9825e8b288ba0a2854290e813230089ca719a16a8ad428b542952a294951d097c0b658b93264c19e1222e8a52150411f590811e097828a548950a54a83660ff428b02d962e22e964200f828a15089ca04ca16a582910a20e95fd04cc0b658b803e04c96190a2c0b6024962d097d31e4c393261049305047c0b658b811e90e88ba548950a54a885a06cc9d63488d9e50f8ff1047d31e4c992ce4c183fe78187564c2410b042811d06ac78243041931e9827a7c4a496204410b06481b204281aa15c8ea633a41ab34f80b69ee92e2563955657095c60a081aa56e83b61c38a1506ac28202d958e34f89f273e88428019e4e30280d2224891a56b8d468eb870e1659d9a9cda4023638fca2058b6e4028881042e38e02d81aa4b8958e55595c256f89f604290ce40b908609741ab02d81aa492924658993c506ac7a60a280b64e5935a4f0810a433902e42181a906cc1921e381b20e5857224841b3064a6aa1e380b6781955657095c656f8d9e3488cca0ba90ba78f88ee303856e0e9a4b5064c4ae06c867e15c85aa0018ea678487fa03185421c39446064955a0cb95860ed956d0cbcfc65698d9e334a17e830419356a95f65628a6e55a40070018192184954e5589566443832d184c612561958255b8d9e348810a42e90ce78f902e4218542298a08255fa44a55d89d62df8ff1184cd2e3f195a65688a5e3678cca0308e32378854227590ba298959278fa44a56688ed001c4ae06495aa57d958a46991aa55a95f20b78da6166810a297869a3498cca42e90c642f861a3e98fc224d8f9e260898a25f86da18486662eb8af22ce8005064c4ae3b1878206da43206445df3348cce62045ab1778782248872216a871e2978d9e1c585422739ede85a90ba4d4a1864d5472339293891c7d3ae4e38fc64da47171e0a2562988b5232e8b4e36782ea42e9e3e23b8c0e1c7872277e87164d547234e2a0824e0471f1e0a20a06da2a51c5ce4a3f18e32275a0824e6a44a4e845ab1e0a2564ff93924ec936e4fe8a5e0b78da6166a1a2030869a04290be15090ba26289d62988b523e98fc219993d283ca4ea1b6838a9128c3616a467f06c867e0af470b02d97311b7ccd20ba468302d920a47a8fc6475449f02d97da127974119fc0b616dc5d216d9731174c0b65e245b702d8fc65f245773f19791127cfc65e542eb2979dd106cc1b29aaa7ae04e425f4af95b906cc41e06c926a1daa2861bd825e4b692fe34b9ffa4b592da4bda2920308541) (ReplayFast.packedGroup 6 0x68d8df61199a7504cce9e3a8821a02d813215081a60538df669f8cce60641a70749401053c4469a381a60539d960f683d60ef9a6e69c994a68f887619b809e8ce413311184d204c822b0768c09089c446498a31e9948dba2f4420f6769ac61159b4506dc9e224f8a6637da6162d482060ff41af67681ab6b1846e6f941339668df6069410b00f810a04c80920e5413304c810a00f829a02da2ca09582265ce4133042803e0a6821a1ba9a81042c00600f829a04281323a980920958542343821e69f832a239a43e06a878280941ab3109a7a59c8cc6501413302d9732042c29a086813206a82560428ea61508d0e8409a7e1778cce0ca88e61de9e069ee9a6a5fd874a5be41ab024810b02d810a0ca95b1042c13211180b60afa7ba90f810904cc21a0a6813209581aa3a98542343859e8408f7669741ab0a68132095821a02d8446168841104cc09204c41a768d9a7611b99a504cca620af81a604c81aa12741a70af8a6202d832a3a59d02570891a24a95ae06995b504cc2be11180b690f9ff2042c5a230083763109c5d00fc132001810a00fa4364d78ea290d8a66778a4121509ffe88a93de333943900fc03e06b89f60838ea6784a7a606d891a08aa6ba5d68d9e98c90ba78f836e7bc970d08ae7a62469e121508ea60b581029ae822a0ed912a501984e5ed985e5b782721d6a1f508ae16a1b789ca42e9e3e7bc979d083c20e024854203182ea5d6420f02485420318102083986e978830d083c22a85a837a272984900fc03e778803e90d820e4d992d634895167b5935626991468879329083c03e3a8a436299a4121508256031822a7b582627ff892a269820e88792f673f8d22454420f3109a9e3068c164cf403f06b8092083803e08b955900fc542343955a1118c028ada43a00f9c628628d2e0a297261d091465119c210a2ccc65d5422f1118c0208b420f0248446300828a08395de08bdffa28c8ea6111827a90e9e0e3898eee0c59316361822e8b6420f0a28542577a43a00f820d0a2c446300854208a89f63348bea0a28ea606d9a9a7259c0e8748dfe4409af10a2cd0e71841af111809206b8ea6300828a71941af1508256343935e1118c0208a81ae6a5828b2fa93e106bccd24fc93f5042c132001810a0a2828e06b45ab6b885ea6ee428f02d85a20a389be60780b6297942a5e24577082a2cd042c10a15d828d168cbea607457749f8139104cc0269d410b02d95b200181320a3810a27d84121508a662a180b628d892a1688376310973208a9a7a47ea709104c10a02d8b023438eaa71b410b27d844602d893e2988c0a24684d295e8a36962a5d2104827a0429e4a9258376310816a6cd8236257913a15cdae667c84566d7410b9eb8109104d5be56d832e56b43ff7568bfd04cc0060af93e604c975e784854290d810261d822a334a03261441335d7a436024854261d98724219e0a431a661001c0060ca81310b2c9ea1c99e8504cc00604c8dd642a811e0a2dde206bc0b6244981904cc00604c81ae0a282ca7848542588964222e89ca85a96010edd7b63f197ed0b2c006024a5e20b283b5083c30e08343b75d6854261b830f08a8a5a34880c2333918604097a50b2c54229682ca0bad7560c783790b2ca5a08aa16a334837a27282ea42e9e3e7bc81025e8428b04c828a7848ea60b2935d0a2c1320a2936a4d993062978d9e34880921508d0e7b789ce33190ba6ff824a78f875e479932a15c8c5e6e6428b04c80921508d0e095822a84093f64fc9a7d06bd75e001813206b962259141b70a08d3e8368d8a9d09f9506bc00604c81ae024854208a8d0e27d81b690ba0da01d825a082828a61d98729da97f10a2c76649787f20ef867906dc28a150822a61c9166273901e427a6125ee41af04c81ae4ff413302d973204ca5e20a3413302d962e04c82be0a3981e02d978a29782d609c9ef21d690de43a8f227868f3a0ba830e182816e0c0814a03fa5f904cc0b60af828e04c875a5e2413302d981e02d978a02d82727bc8d2e43790e27868fae0ba866232e8cd217e8542298a58a974a7ce6048b427518c162aa8aae30d9ac9001c00604c81b63a8a4120e5c29a0e541b704c800602d81b655597462999de290f9d025cf97365cb89de34888462df891e80d928106dc13200181b604e829a02d821a0ed981a02d829a08683b64a186b290fa7ba3109bea0ddcc1a30596ad06dc13a299821a0a680b60dd83b60ff98ee69782561fda43e7408c0a10481b63ed9789104e43e2998dba0bb8a4e93b91ca2b399b64c643ff0a686b272743b73a788a20959a810ddca6602d979a1a598f26fc98ea3a7983e90f9d0260a980e2df884647041b75dc97d65f397c6305944d04cc00606d81310cdc00e0dd41b70cd81b50e5c54209582250cdc29a78482563a99e1215082270879a8106dc1b60899562559956a2978092150821e0de422706d822657b95f60ed863d089c21a06d829a2978092150825634388e6274822616795f106dc1b6)) (q (ReplayFast.packedGroup 6 0x236858e02487f21c38bf21cf877632883830dc8c760e04ca3024854290b8212304cc12539473f2fc858e1fc870e23680922dc85428f78c9628d87ca2218b8e1ca821232e873e30c8ca2541a1925264ca38889e4686586a6527473f1cf92c52fcc58e1fc8092236a3de1da87660dc89622d380fa2a88e1272ea56e2fc4c973a6a3dd236c58e1ff8e5e3a688da308c00651d48db3a68e5e0c7810a538431f00180921508cce16387f21c38d0e0c7825616788da348a0222959c890c7c092150858e1fc870e0a68a06978a2229bc831e3084b6b2e2a65529aca6a338489f7e8a295225d6c236844ff0dc8b6a13f8e121478896227458716187fe323ce5e3a681092eccbb252d43830dc85861918c168ba8bc69838382951a19931de4e6931a3d5311c2a64ae472b0dc8bc60e080761ca473f4b092ca1cf9e4530cd48a52c86a62f7473f4a792b21cf92ad2e3c3724f6851e9524b7731b9b8d13fce122e6a56e2dd40fb0dc858613fa3c203e8aa2384876a107a24248693d92a8caaa40a8bc690744ff0dc858643d851e8b988964a8876a890907e13f48972e389ee22580fa2f182522a88c7608089c130accc6455459f167950103ac0ea34e4c23308a02279190de51f94d64078cd27724c23295949e52195021a68cd28284c17191820a18d477f1dfa469304de4653a403f00f81092ffcdc675f87012fce50a18d4be336996e52f7d4b252d8da252e4bb3541949a5208fb64b1484f242890e2139dc1085ce6e43641ff08581fd2ebcd262d6424b33182492e4c35a7dc4b7b5de977e7919781003c00e00980a52ddcaae8f54b730d68aba0d38ade34186352dacac240aa2ed234c9a23509da11d5cc1a1d59b266f2489f8b992a1222c7a247d88d29e0473b949889d197c6a6222453714d87390ffc04a0ff41b778181b5093cdb219740a7029824d0a5c94a0a5496b29889692d5c5c637b8d8d0e0c38219180821254b5350b80b65714b4f03c8e292d0cfbe3b54a9b2fa855e3234a6f34986a6865403f084803d030cd260304a5356c981a2448e7a6074a473a1944d281ca064ae4a1f24ba715261c0b626195b1285ce666074a133678daa52d498f26394e5283ce6e4a14a0b52fa5d65064a0790d94e5276d4f202d98251cde04e1cd499339d8fb5263ce8239994cd092ce62092498b2df891e3c448cb33188c9261c32a4ed48ff23fa769260c0b653a4893224981925fd62e02d943525ed7ca02d94a525dd23225bc0b645a495f48b80b6458413b04e941924dd5ae02d9415167d48616792c9248c32a57c4917231954523fc2129ec48f70ca958523cd7321a6978923bc8da53f487f307944d069c1a64f0428b0a2887d22fcaae89d43770dd96911cdc7368db97991cdc73622f459f095859d239cc1e5aa48db520859e4b148d38cfa261232e3f27c648c736a8e1d22fe1ee55c48a302d9491224c0b6538488b3499de90ccc0b60cc488752b8961220c0b653943330cc941921fca567b747fb75e83991bac6ea1fe481f6b999fe13a9aad204da0611599fd1fdc7f664f48079298cf11fedc4665e887670c47f7656845665347db2f0a4ce36e82f51f3c60a63747c366999e225499f51ead8da26498991e3dade67a84566d5474f6b49b4a11599dd1c6cbf21c645472d7852a77044bf12f85451d0e35e3d98eda66e473b2d188fa73c44b312ca7fd1cbc09e9b347272f58c42770a33e767472334da0ca1468e4d1c7d95a660845e64f471765098ed1c2db5611799e91bac6ea70d887a65d46eb21a886e65f46b31ac9c511b7d94e660845a65646831a09c491b6da22668846e67f46d311b99dd19fc67e6c646b36b7845a6d546977129ada11b99e51a0db521169ad919fdaa61169af919ecbce2d18b1630f8c32007835614c8e5519acb4677046678b28d11198cb462d58d9110dc44610d463f11fa2fd12cc63e68184b2680463f12e9221184c87666a460b01f98990b1d91a0b1990512fd34212f84ba68945ff1199c5117ec85a20d45df0d59ce62f445b70ab9a1111ecbb611e850e93382f636e8dc64a38bf911dc50e2f38475134c09a05f447711da161127c4728cf415f018815e20744130449ab202896a10e5c3963b843ff04481510edc65280343973db8e210dec8fa835436f06687b287842eb0ba8c1630694550c3c9124b042eb5198c1e53d42bf8b79aed0a3ccc6150428b331a49108bd4e62fa943508ad3de0ca95d9089d5a677e9585086d11694741b79ee829244e41ab02d8a5e60741a724492e104cca5a45990327828f2e43183022879edd00fc2469da8541001c00600fa2ca0e5400704280063a88709001c10a00f8132001414f1119cc23838bd26ad41330a684462998ea23a7813209587f606d814e7a58225053c29a095822a02d814e60686b2676414f0a6825611184d202d981a1ac81a904cce9e3a88a660868132692814e15081a637d9a7e33381b1069c44669d846611a845268da68e6918086434812a730a479053c446134a59a) (ReplayFast.packedGroup 6 0x8338212164a6ee0a680fa00f89f60408092390a5e21ff87f220c80ea8318c021508e5e0038b4e4a8827675f86220108a1a246892a29e80ae0978706052a03e366813208b94e27698a0504ccc4204c986e61395de61d8b7e42396dd04cc4be04c96d918cc7461f245db16487fe1fc8e3e1768c4214f8dbe040831e03f83f5176c5da26789ba83145ff3209c49176c08603e892a063816916ec01e2ff45a76b785fe6e3458f37ea4d1160c5e6001457b00f80aa8c3a31d13fcb1a99c44e721d8659136cb421b144a72fa97ed128cd3634f87b9126c5621cc9dde40d401b006895d098c3560d3a51a875803d00ec49a6ad803d006cade0d3803a0068aba0d684a209884a68b28fb213944a709884a22b7834e2ae835a3a98d0a497426309884a20d3835a12987ee4978ade2ae9de219944a703e803e0d5834e94c9ab5098c4a60d5835a1bd8e8e4898ad62b2826230e91ba1368c1a6d742630d58e8e0d4857a90c854a2be88fa09844db0d5835a1bd92262b583522b28c3a46e8c1a70984da6c744a703e803e0d5834e0d684a613f9abe116a53291f44ff12984a20d5835a1bd834e1b38f79129c4a20d5834e0d69b426ab85ea6d144a303e803e0d58352128a2ae1298e8e13f858290c81a215244ff4788ad60d58aca46d8c3a100874a46644a7128a2ae03e803e2b583562ae835a4778bfa2faa47d128c0fa00f8ad60d5834e2ae84a24778bfa6ad80aa1fb81da9c78e7a9e991d9128c0fa00f835612891e2927877246d91d215784021649b31128c4a23a880fa00f83560d385924bc44a339b9de247644872aaa2b9106c7a278b43bb007835685b428f36ea6ad003c0fa164a0ce03f800e0a392a20ee8aaa9964367299a43677889f67e39f6a2a19d02397891a24a84fe008c0b651d400f0078022003428f0fda65e0f9403707680a9007c36625d80fa2b48ab6301a2e2007880a7db8035007c96e0d9927a0a392322ad83662b48bf62b6801e34180fa46c9c610a3c01e0a392710d9ca3645a8366299919d0d9c0b648c42e36e487de6f9401f007892a28d8e929df42ab21a999900dc03e2b4803602aa31e0b88439097d262128803d043c03e020816a04a9ab618b825e0919d3e6e19b9a2bf86226dc8c9e6cc9b922e9823200ca2e20498942043a03e0a689f60d9a4364c68e8a2998a8607582aa8368cd90d9c082091803e05a812a6ad862e0979d3e6e19b9a2bf86226dc8c9e6cc9b922e98126043a03e0a6822e02d85a238ba5960aac8026dd9b3268298de1798a7a24a81d6657805602683460358eca3b58f6e9f48aa63ef8b321ae9cee16984be106425f6e4803e380822e1ff80b6168424b1218f9102ac4a68b6803f50d80b658ba3fa50d932200f82aa04282aa00f943602d962e9b080b658b8e9a5909322343938671b403f50d80b658f858e58b803e02a836642a961209287fe9c588ba297825e08481de0ae425f3498cc64c8825d092c0b658b8e9a5918d2616388ba42a8cc629793220928b7e46182129ec9519092c75a092436702d962e0d9930a58385ba3478d225868e9a81e45bb42a858e7c6901e4278b5a22e436716388ba42a8bae16390aa427901e7c6931102ac58e22e90aa3318a5e4c89fb29da9dc608490ce431904a02a8bae4c240ab42a8da627da7b29e4961242a858e33189ce40b895622e885a24c93223499bfe2178f0a29d943d00fd43616e803e58f80b622e962e1df90aa375858e2538b720d9877a176962a46b80aa8f8930d176d0aa1638cc64c89fb29da9dc608490c690b904a4c98d222d6436716390aa4c895127eca76a9c392cd00fc30616e94360ca963e163943602d962e1df90aa4c8a4a257e836600f932620e930d00fcdd600fa42d16ed43602d962e176876674d85ba79b90aa3758fce1fca4060ef8632024a4e68ba8439176d43602da74e58b42b3465865e24e82120e28b6e63d82b1163c542024897d161cd5a6d1402b2988029148c0b653644ff5cb97465cd832e5cf44fb1578c1a100a1461d284f90faccc6334947d0c7cb1674542e3143850a203411f0b88ab103ec11e16380fa87a878a1e0876e5858dbe02487fe1de84fe161831e16380fa87a876e1e296161ff8e5e1de83ea2ec431f16380fa87a876e1e0878a585809236f87fe1de84fe0c743eb16380fa87a878a1e0876e5858dbe02487fe1de84fd0c7c58e1ff8c8e024854216380fa36f87fe397a1ea1c3877a1db878a0c78c322f894750c7c58e03ea1ea1e2961636f87fe39792c20c792a903ed62203e438306885d908ac2d697c40fb163a3ba1cf80fa221822903ec8da16380921fc80fa1dd87660fa858e0e043eb97880f900fc21200f9e465fc40fb1cf80921508a5a16387f2236a3de325888603e87ca2a8a1e60dc8b8e084872a32e91862db83ea148a4c61264aa31f2870e2e382129da8b7a7919caa1a993b103ec886236858e1fc876a8f780920dc8b4e03e8aa2384a0462f1851d221c0922368b723258a36221473f5388c96))) (q (q (ReplayFast.packedGroup 6 0x248e53a00f4667199803d245c96200f452f14b803d196c65a00f48f71119e4100cc44600c48ef111937120ac44620a48e31118b65236c4467db48cf11190d10bdc4460bd48c3111910522ec44674848a71119e81227c44685348971119131147c51e00f48871119db1219c44682b485f1119d95210c4467e2483b111a141129c4a600f4833735803d203c4462f4480b111a6ad201cdb600f47f31118bd51fbc4464c047df890803d1f2c44693247c3111a2011eec44694c43eb0fa803d1e2c8ce00f4787111a2fd1e0c4468b5477f111a33d1dec44687447771119d8d1dcc446747476f1119d5505dc17600f476b2fb803d124c49200f448f123803d0e1c4460e1447f11f803d122c48a00f447311c803d109c42600f4423108803d0dcc37200f443311184311d9c446300416b111816910fc44610f443b111843912ac4aa00f4497125803d162c58a00f456f15b803d107c41e00f4163058803d059c16600f442b10a803d1aec6ba00f475b8c18cfa90047537aa8041112d8da637844a62e473f2998e0d1ccdb0a65c9c1a9999c1d1cadbe63569c511bdc6f6150471b0ab83391bde4661f0846a69d9c3a2549c611bcdc4a6b684666e246d78e6833d1b3cbce047401f0078a691aec01e22746a70078805177c01e17746170078615195c01e19546670078e39197c01e359465b007871918cc01e7a8440b0078409029c01e02945db007a265167c01e80a44fb007a799129c01e9ca442f0079c010fac01e91c43b300783b10dfc01e37b42df0079d7d0acc01e7f0429b0079fa109ac01e33c422b0079ee9089c01e7d3418f0079ce905dc01e72d411f0078ae1010c01e010410f0ab9be502bc5921fc870e1ff8ea236f8092150800e03e803e02b8256343810e16788ee29583ea2fa9156538410f397800502bc7f21c387fe3a88e5e36f8092150800e03e803e043811e9288f1a1d9817606380ae391832a24540af4fd934a02b93ad063c18e2fa82de4ea88c64d1418f087832a40995423af95a105dd40a2fa81764d38ebe4ec41772328921047c10e1ff8ea236f87f2024854200380fa00f811e05d98825f093fe1a9940e1bca43e51187826009406157840209a41770038dbe1ff8e5e1fc870e03e803e05d93fa0ca95f21bc94463af97fd05dc0fa00f8bea296800e2738cc62329d6686890ce431902e41289562d68d5e20593d22db81061d441330878a6d047c092150810e29687f21c387fe3a88e5e36f8932003811e0a689ce05d944606381321da832a551413327388f604c832a4388225063d4463488a721c3800e4e3934a4be876a0b5a5ea4eb9eb636a90e243a8a222658f3a230884208a88e24fa892a86b4177024854200387f236f87fe3978ea2043811e0a689ce3488a721c3893203e803e12b914685c8b4e43890ea3ce82b24e393ae1db92fa97a822a265816e05d88424fa892a063816a07a42b31c38d2285c90e203e803e45189ce087832a04c8b7a1db95850a6c0fa00f93f65ef8d2e0a691460ca97fa1db95ed0a6d44688c411f1c380fa00f8d9e98c8bea42e82de78fa0c2386938a306832a5119581043c7f21c387fe3a88e5e36f8092150800e03e803e047829a0ac810e4b192c22fa82dd043d4461c389d2889837e53f9462526876a0438a129a0437f511870e03e803e2958bea0b7945e50994961da9ef23468c310b7ca5630a42b312b800e02485421fc8dbe1ff8e5e3a8811e0a6870e03e803e1578c1a0b786f290f82b23109b3e1008c324ac42df1fc870e1ff8ea23978dbe024854200382de4b194fe52689d2889821604390e10b7cc1a03e803e1578a72024854224c800e2958d9e2fa8e1a43790e643a9e1a4208dda3248a9a3318b6e52588a64b08d2e2748f0a210886688494d50a6c0fa00f92ca541950252789d22958bea331a2221a99f91047c09215087fe3a887f21c38e5e03e803e9288f1a1d9829a54194ba50b9466295811d0a6c7f2928809215087fe3a8870e003829a4a99462225945d0a6c7f21d9a4a202485421ff8ea21c380fa00f855e30682b20a6a60a2f742b303ea2d26e5429b30680fa00f855e1fc876602485421ff8ea21c3800e0a69b3e10092b252d96c252c429b928800e310892a31187f21c387fe3a8876602485420a694b679194b10a6c0fa00f855e02487fe397800e13e840205b9a4254981e909adb7e8b49b2d04cc26a043cfae3c5904a1a982b1003c59200387f2043a5e239080fe18c410f90d85921fc870e83382121e1809236f85420438c12538410f00789f6831827603ea436300a0ce02480ea03f859200f800e1fc87861c387fe3979b2a9bb800603180f60e0a10e01081ee460812e0498a7a6ad8a4e1768d9a15483c604c84a6040810d04cc14a08480fa00f82de04383023c78fc21b58452040dc5e3179c5102bcd22451400f90d80ae20c801e03f86fa09d89fe03aa00680585929bba0ce03e800e2d392a20df9d7e01086228748dce2d5842e1c140af007a43a03f9b2a) (ReplayFast.packedGroup 6 0xb6471738da5c51c1ca1a24489351bdc4de139455f027887601580de157946a3b242430278f569f1423709082351b4c0862c583851aed18a79e46871eb8685152c56e152468f01280d505cc172531869a52346870a4868d19ec0b6158946119bd9fa11a9c65198e5ce2a18a8e27c8e5e069462f17c80050b6c8762ce82da2e0462b02a825e1de856d17cc62602d85f1189dde2174460b15c8c561e345f32859821174c5d206c85d217c8e7654045f353185d33558a0d145c1da2a344bf6d8845667d44b78978d12695a1b912cc34e0d5803908bc5a202d822d123cb0602786d508adcc63938bb608a44733a2a4bd102cdba20344031b49ad10b6d06e0a5cff619b418f2bb8aea2b99c85029c59229d403711c851629d89f23a49de227984727d68d3600da7a2883a3420dba43e9a18a9228b88d2223848634580a618b8d9219e83c60f7825e0dc81c27ef940212c93363a09349029c2c60b6403727c8e9277889e611c818e00d803a9a18a2e7d5853223440373a4818e7d680362ca840a029853210040a77d68b2a3a4818e27c9de2279847200d825e0298cde18a8401029c0860638a427788e927d68d3627ca66a2338ac2058848e287a0ce0a580a5063c18e3a4912d063d1ee27c8e9277889e611c9f5a00d8d36123a5e27da87b628ca696223848636486621b3803a5a1818d123c98628244733a489f211c9de227944733a4a77e3a48d3627c81da24aa68628b88d21c8888e1218d921b383da02a4403a0088d10b1cbce2ed803900dc01a0d5834e3a489f233b8036279803900dc01a33b83560d38e9227c8a92279803502bc9e2298a28e32b9d9a25a406b1bd8a2610080ae123893e01a9d422668a8a1d98df60b1440302383d624f894a6ca825102bc93e25280ae10080ae24f806a750847218982c511cc93e01a9d4228982c628e80ae5a18e0a2ca89463a78d11105c8ce1224403023862209640af64383be0f58402105847224f806a75098da02b989664188760f69909105c3d610589ae26c868624f806a75098d263898ee1de864e641991a62585f25e7970a21da80664244170f5a46e26b89b21a198d263898ee19387164df440310080860d38a3e28e894a26a89b21c183be04a80420f581be033440312283da24f806a75089ae26684b663684161de8d8e641990a64684be10083d6625a6660ef98d112fd8ee0f6990a356893e01a9d4264197e221d83d662544b712280860d383be04a889e0f58a11105c3da24f806a75089ae26c98ee64198e264283d60efa46e62587161a198d221d864e4de406b6de8069057c88260740af03e89ae26c868664198ee638989a6348af6045864e174815d01fd89a10598dd01ac06a023893e25289b27c3825101ac06a26689aa24b88ad01ac06a0f598dd01ac6ba2b8862601f80ae63684be0d399520d183de0f098ae641990a638989e634806a20081fa04684b66ac44bf18286b902bc6ba15680ad01fc6ba156807e02bdd761f3407f1ae89b2737899a26a88ae22d807e156834e62687160dc8a2202b904607083c612f85521fb93351bdc93e15046bb1ae83de251893e26b899a20e8b2a9a78d123a78d911aec6f626689aa22d8b160d3894624f8a261ae883b29a8ae11bdc99a26a88b62c58a6a22a883a251893e2b78b966368d1212086f51aee69e3448d7a2e186b92b8c93e0b1854122ac9aa26683da0f588b520ec0860d389aa26688aa22d88ae2c583c620e81c20588a1122ac9aa26683de07588a92b7d89a11398dd2b6c0224d64a6b023a6dd27fdb561139b8d1ffda461159a3502bca6a1ff89fe02b4ad368d82a26534acb3208c5a6e54ab72ac9d5a6954ab337e87652a9cc6e3169c5d2a8ce9a02b421b142a2620864a1326c89aa2528a11204c8126684a6b29a80f927fc0fa1d989fe3a34a9b2c6886529dce2e02b49ff0a78766219851a2c68e064a3480b29989fd1b9c7f21b987f22029daa10c4a73008947129bc0225cc4a6b3a88765295c07202082b927fc28e382441335099b610449972f09a55234ce9283245db7929d8217646af2b789fd106cdc6106449b39a849900fc58a00f441334d88d10b6e31a00e41731ab8995024cb8a05c402b024802907fc2da07f43531318411003c00e24440bf0d480bd1b3c3561b344978758495201cb92006435b0d68cae047432f39b832d029c01a029414f053880528de5b274fa0d212ae31e12a4a2363698de114990d286d80a02d94d5042c5e60424a130338041281c6221f249ff09a85c50c3c30e4a749d3660995e119994d048cbaa046a5e502fc12202f8041273c2de1c1499702d8692525497f02d94511b3cb461b3497727fa0ce82699b51a3cd4e1a3423708d804125bd46e02d971d10fcbce10f488b1678315111c4464a2457b11185790a3c4460a34337111888900fc33600f401f007803d03ec0fa00f4963981803d1c9c4461c9495711192391f6c4461f649431119e7d177c44617741b711181b5086c446086422f111822d)) (q (ReplayFast.packedGroup 6 0x139a761de86226f99c626ee83be0438d5a3ee9b19060c102688806e074998202681da71280b20f69c5221e80de3b28f5e0ef9be66c682422ce83b61939d1a7089bba6d686e241740fb0f69c5221e848a105885e718818e70e83be1ca80566f9a35a6c68ede2cea7c902cc102688806e07499820269ae20149be68d68ece3d182f271880fa17985aa18080b232b9a7697899b503ec06e6f981d26609ae20148102688809a8d68ece3d18eca3d78f6a0cf9c522a583ce6c6a35e7469c5e11d9b5902cc06e07499826f982ae0298ada6f99ae216a86027629a7501bc18202c83e603e806e7179b920758c6671240fb06080fa6c641830409a22071998202681826e4806e71784d612c8c6631887ce7129c660f19ae200e84aa6f9805204a8cb62a89c3a0b882ae2c19336035a0ce3b382363d1833e179857616a41c701b83d21f340fb03e84a9060c0b26b8806e1f384aa7179b923199c4a32d9c3a2c181d66608102688809a0f99ae201483a66f982ae0358ece3d1833e90385aa1808dfe69d40b302c9b1a03ec10268880a26e4806e717a35e3d98eda31987ce71283de6f9998203e8cb670e80568d640fb04081e102cc06e0f187cd01bc06e6c680b20f19c5202c806e6c69b9203e825e0ad80b201b9b1a03e81026889b5a0469b9212e9982026818214f9c221f5830a05e8f023cf871a6f941836e480b201b9b1a03e9b5a660810207b8182097808612181c61739c39071d9820409a22026805621d80de0a58ecd060c102688809a04684ba235892605f9d463bf9c3a3b4805618440fb14a9cf618f83c295740b301b9b1a2d79b9212c8102688803a12a82c614a812a1518772059844203e88ce06084ce02c8796708418301b9b1a00e9cf604093ed01bdb920409a2207181820729ae200e83523d2805201b99828c59c390d4c7e61f59c6675b9c21072c1820409a226e484c607281e211f9b5a4158f860b88569072c3de07141830718b466e484b20409a2206099820f7803a12a82c6111812a1e181d601c9ff214c849e7088aa21f5830a03f80e64b882de6f985de9388c0a2f14183071810268880a203481ee0788cb670e8056060810e0354183071810203481ee0788cb670e8b466889b9213180a23b28ef63f581ca00e82c611187861b2853270887d60c287620608e162358c35072c10268880a26e484c63b28f5e0e4864a3b58fbe3b38ff6034838a1b485e66f982e20ab864e07286c66ee9a76355876e743882271841cb1798b160409a2213180a21de86227189bba19383923d68f623d98f963ef8eda9c486be0008d568c299a9071dc52071825e07281d60e283f5072c5fe6e441c76e49c52071998207282b707585fd072db920409a226ac8f663c184c602899ee044835205e88d60c29c2214c8c4238f8c7e71941c70348bce6e481026889ab23d68f46078812a07187d6708853210e863e34c9ae1071c12a0409a226ac8f5e3e184c615a855e2619c39040c1c66e4810207281c2660825e0ad84ca0de91361df88fa73d8b327089b1a1f5809e13087f9132c102072998207099ee01281c612a9b9271787ce0f19b1a043809e1328ac50adc10207181c20979b9271982b63189c5d0addc6614d8c7e71441030719b920ad8c0a74f803a12a808a06e84f227b884a20f8aaa2c4a0d604044f33028a350addc4a0719b923199c5e1c8849e2a8886a0ad9d0228c8a6613c803638f80b6071849e2a88e5e6078a52606a00a23244f37148b963aa42b721a80b63029c4a07187227149b923199c5e70e849e2a88e5e643890222784f235f8d7a35d89c2718854256c89520ca9a76601886e66082b64ed44f313c8705227c19e066a2be3a48c4121ac1c61278aa20b894bd13cc1c621b886a6609c5206e83de12a449f7129b923219c65071c49e6b889e6071998206f99ee01281ce162877e2279c5e72883ce6c69be60278b3e8d68eca3d784f28d99c2219386e26ee449f27981ce12783da72849e706f80aa0739c4a0719982279887a0f69c51279c1be02a81c607389ae27983da22c49e706f80aa073898d26bd4d202d80a660149570f78955263cc0a74f49572558039261c08a05a48cb02d8c0a15088ca4ed49472999e762a6847124dcab22a149072c08d0e71899f611b9ae90d5c94611283562f0811d234c25285646ff0158d028cda359177cb0e177835a1bf48531b89d2e10d43bb0d5890637288520ee4153045804a05448cf167a419103dd9210344cf133830a1f59539001c03600145bf17c898d09ac26a16f863522dcaba2b58bf612c460b18282bd210cc0a24b884118acc4215c837602d82e9173c92e20d45cb2788a6210787de8a485ce172a28e25aa29e7618629111c4461e084a922bc2aa6659c7221d9c790aac2aa664887a71d42ab21b82a922acbce75a483b38f8c41203dbe669d9bba6c699822a7804e027a7d51fbc7ee31e8b751fbdc4631c9b891f3c1026e447b727f99e91c8cc6e3209b9108dc23627a80e90b6caee) (ReplayFast.packedGroup 6 0x3149c4d197c27a178464b1bc8466190c86e6b5463f302a48918ecc163084633397862f05b862b1338139189c8766e146133148c4a6e345ff6619c3e21d9c5517cd9566c388766c545e3760875110dc8b21ba89ad086dde237c8e5e29981b705b9d0226b8b7e133882a95b878e8be813a06d8bc21dd821a7fc831a26c82f5086cbc210d88ba416821a14c992105ccdf67788a6674087c29668bda39788c205c85f217885f619082e105cc17218e82e117cc9ae05b8b7e13389d617c80b6159a222326941a247a43e53645f305b84c67b0909a4129e3e05b84ce134813a11f9282436a43e7fc96d1177c08e8b245db12aa4fa12545d3778816d16fcbea000442b10a80b650743974ae80b60b641530e5815116ac03a07480a9168ccc63488e62087d1860b6821e0de43ff0ff841a0ca8535029c0a6294410f029810d05cc0a605c45930298625160c0a616f4577029862908bc0a608b456b029862d157c0a617c415f029815d156c0a617445470298a710c3c0a60c3413b029813914fc0a625b44a302984a114dc0a62d441a702981a514cc0a61cd452b02988f10ddc0a60dd44ff029895d06ac0a606a44f302985a1135c0a63a544d30299285133c0a624444cb029a575131c0a692144c3029982112ec0a6604449f0299731122c0a656c447f029978911cc0a648b446b0299735111c0a65ab444302993b910ac0a656d441b02993c9105c0a648243ff02994cd0fcc0a64d643e302996a90f4c0a659f43cb02993350f0c0a655543b702992e10e7c0a61f1438b02987bd0e1c0fe23a4323108825d051c0420b783ea10a81450c6c0a6807431300d8e7a05b42e30298a6d0acc8b226b428b406881a26b424702983060ca866106cdfe674080cd05bc0a622440cf029816e52f80a6033816e60780a60ac816e00d82460a282e206c82e702985427ec93b50b8ce7a029803606c428b00d816e060824615082b223f80a600d816e60642470ac816e00d8a620a2827a0c49f6a9258e5e0298a5e26ba52a0918a6e606978a23c89d6896428b02989e28b2816e0a2a43e397803626b82da606895e5e2981219788e651342db02993b50a2c2921eb82e5060c0a639e981905bc2e23a182da05b8312228416f02d92ba0b680b652482e21ad87ae0a482b205b8da60b880b600d89ae90fa7ba9cca08a8af81822788a7e2df831a0a294ed0c6cb7e2479c4505bc0a60b682e202d80ce26b949a0a487ae90fa7ba8228322276867a303816e50843131eb829227d8eee0b9c18282242db0b88d261a889ae0b6a2a23f942db0ac82e21a887121fa82da02d856251442db15687b26e041830c882da0c640cf03c8e8a2998dae90f81820db8f327b2829e1da899a26789a63608c3e7928b5e2f28a4e0b9831217680ce199437b02994bd0acc2b254383790acc2b20dec3860b889ae0de80b652d80b690f9fe27e3829e52a948a4ac8c0e291438702997ca54382b10decdd60d482b31e88a029e0a43e7fc833689891f60ac8166835888e93c8962106435302989790cec0a65f242e302d8036538422b1e78e8a03c8e062c682290b6ca3e1c542c33a28a810addfee76b42976e2995e21b9b8501ec07201e84a9094c6e25a184fe00e40cb09f80c9090c37e2da86321ab422b371822907dc46a00041cb6d184526dd41c70bb879a1c04173397858205c418f36b8e8a060c9460a74103146883903ec0fa900825103ed17609440f32998471023caa23aa406f09d82c1017c4e28dc8f663b6809e035404f23784d1000c102000806e660808e71499ee0139ae201780aa68880f26c69be60ab920e3b38ed63d18f3e3da85aa3659c220c287d20ce40f301b808e013838a0fc40b302684ee0c2a7da744406f000804e02a810268899ee044806e0779c4a15f83ca164858a03f80f26c687f26f980b2717857a1e0872600b833603e890a223810e7088e3e1b89c66428880a9df87e22348905043c4ee0c287d254e40fb6f99b1a26789ba26da80e7198e3e708868a0c286521f49571023c18266080fa0438b0e718804e6b8808e3d182f26f9408f0409a2200099ee06099823b3808d060c3e201b410f000804e02a806e0f39b1a16283e26609be60439c5e19a8b4615e9cf273280362e6410f0409a22000874267b408f043920d016c0a213d96ed013c04e2c583c60169b19013c06e714808e0409a22013998200099ee2cb9c3a21da6d23b38ff69a2408f01683be6c6405b01b858a00099ee01399820128102688809a0169a76023806e1de83860f69c6217986226f9872a7149bba0b68b3a2ba864e3279c3a0e782423d6885a4138cd675040fb15f806d02cc0a213d96f1016c06e0ef806e15f8102688806e02c9c4a077998200099ee0bf82a24838ece3b983fe3b28f5e0849b1a028834201681120f6a0ce6f9880e71492a643ca00e0ed84de3ab864a7089b5a07d885102cc002040891a079804f0f5806d000c06e07499820769c4a0409a2202680b203e83da714848a0608002)))) (q (q (q (ReplayFast.packedGroup 6 0x8b8a660a39de222f82f5022c032012800201980620408239019d9e211b9ad5012c03201f8136012806200c99e2045810267a404b028808a018807e01283da00c807e10d8b220739a166879a0274e88661399a061389a25012c0620128032044811610d812201f80320198062028808a1a285f213780b26f8809a0ab80d63b28f5e3bda35e0e6839205f9c562cc865223599ce1469c1d02cc09a21da3523d98eda03582ae6f640670288b2201940a300c811610d812204580a2022807e01a803217c81b600c9c366788436000806201f81ce685811202c9c1a14181ca1b941b7022803204585f2028812e018887600c843601f81ce687892a000822e199880a3a284f631085fd04bc57e01f41170f6807d028c07e0f6803200080a201884361c2810321d8121028d9e21179b4d022c3be01f406301f808a1fd80620ef9955018c08a65683461c787f600c9976200993e01f812e65980626628afe327810265287caa01996a10d997e0738b3a6519d1a3d68f96410840616c406304b996664f808a65681160d187f600c9976200806201f877a02881370f68435028d96a65285ee07e81ce65182fe50080a23c3412f022995a1fd871e64f803201f8a0665283da15f843607382ba65182fe50084de4a9410300c997666281160189d724008ef20bf8155022c08a2f08886022807e00c843615f809706d807e1d9a5420a39e75022c07e64f800211b994e0228032025843665f83be65581ce6518112312998604b84ee65c892a040412f028803201fa3523d98f0605e817e0c288d60408731025c07e11b83da653408b01f993e000846e65383da663800231a997d00cc03201f809602281da302898e917800272884761a08c6e1ac409704d80320a88e0201f873e3a78dba05b812e0258b2e0f6857e1739ca29e2883504bc0aa1e0829a2c4812d0a8c03208b800104dc0320008bea04d8b260a8885e0258cfe20f42a300c80f200c80aa2c9807e778816e0a6850e310892a1c9429b02a800204b829a1a58c4e03e429b24b85ce22f80120a5c57e10e412f08e9ca22df812324b89ad03ed9f211b9ae500cc84200c40db0ba80b60dd406774e807d00ccb1e00c882d011dafa11599bd00cc0322c7807e21680fa219889a1d9882a1ee9a5674ea3b286d9d3e299829a2ef87aa00480160118a4e01999b26ab81161fd857201f81ce204881e2b4809a0368eca3db8ef6048817a1b283060be40671d98a6601f9d3a1fd878e219885a2bc806666981ce7ff881237d809a12f860e1b5406715c878e2cd876621687fe11580666d88df618240671158af20198f523f685862e040fb1d98087299a08d01fc07e03e808600cc08a2c7a3b600c816a049812e1d9882a0a69215021c0fa0218765090c5460ca83c1021c0fa20a808680e80fa299843604add0295b408702180fa01f81c224b8766778818e20a89ae05ba56e1568b7e13386268c0856686782b6122408703e807e0d380862c8812a24b8766778882a695816a26b8a660a688be1b19c9904ac0fa20a843603e812a27b89f295b412b03e89362a0876503ec24226b80fa000807e04a82a27518c7a0a542a30009b8a1bc845275d9b51090c0027ea822d04ac9ae01f89d21bc824221ea09e16940fb03e892e0c740fb01f8cb604a80022fa82a2230813603e94020e542a3000807e021808227483962b482a21199a4904ac07e070800212c83c6397812a27e838623b88c205b84ce04e865e020865504ac0020f1812a0c7c9ae000807e0c79d7675186a218943c77da81cb299822d04ac07e32d81ca04a80390c7c03a000807e18487720fd412b04a8a5605a424327480021928295072c07e1b485e60f184f209081c20008be60729b866829afe6dd805602682ae0358eca3b38ed63d78ff63efa35e2099b960c78d5635e86c2919864e1889b71072cb1601f86d20008c5213681ca6fa812a0c786ce10f8d7a35d85c5136c2420ab80023148566114807e1b485e60f182421909b4e6d79afa015831e02780d635584d9190c07e04a808605a424301f800212c995e27484521b48b16656812a314824266144f326b80020a584f231e997913cc00226b829611984f219086f113cc07e26b80020a58452097812a12c86d22c58662090c31e1e18bce090843d097db4e21b9b5104dc88213c407f07c86be01f825e000892a472822e299866e3978e9e078816e04d84ce102813a29382ee225466f000866e08b80f216446bf1af84969bd9d469bd89ae1af87061ed86261b888761ba470707c892e1d99de21af84962c888be69546eb64f844e65646e3678844e6d346bf2f0867a1af84362c79a551afc1b61af46c7625990621d990906dce5e29e87661208df23a28e9e06d46bf19e8bc224b89ae69584822c784628be8c7e189466f19b9b9d1abc1da0fb43f707683f51a8c45231c9b55184c6126e58c72715462765786266e3468b6d588766d3467b2c28995198c66231e8c4e6e546631989b89199c97e0f84663) (ReplayFast.packedGroup 6 0x1d98aca80e8a6604aa301008c03a016804e2b38ad62af802205d802616492f1009c49600e817205d40230b18496070855200e80162b58766017401700e8ad6009801625280320b79d5a125803a2b580260058bba00c89ce23082de1c085c207186ca2af8ace01885820168b9e12b8a62094805202389764998021014c49600ea3b6014402300882420fc403300e84962af8ad62b38062160801600b805a01382c601f8a3202780a20e2853215581c2298a3b600c80a6023804a1758055029e77e883a4f5028c0160098286026407f252804e00e8bba2ef807e891838901fc03a1258abe2b58ace01882c615581c213540632308175016c04e00e8bba0b18ad61258082016802600b894a081820a2738062027807e756409f2b581ba155888a0e2407f2b5803a125805a01f806200980822ee820a2738202252804e2ef82c6027822227c809a0e28532153855607090b600ca77e35d9659027cad62b3803a2af849601688c205d8062160820a2ab808e2988d061818639026c19a178406300e8bba0b180621558e5219d819a18c4063125806206e808b14e83e5018c03a125805a0818bba2528bbe293807e2af8ad62b388c205d80820b18062075803605b892e29e89ae2dfa56e022409705b8e86029408b1899c5a31885fd018c036018407f259a3b5018c2062ee894a2ef8a4e9658ace2ab8a623418bc5016c49600e8bba2b38ad62af8aae01681760d58a66238405f0ea83e9016c05a0b184960208ad60e0855200e8bbe1d983aa051405b0b18ad6125803a1d9a3320fa405799385f630840536e79c426d99aee1038369013e5920b1849606e83a6154404b35e8c15011cb7e05b403322b82b1002c00a01f803201183da0124047002803201f80460f38049011c07e002804611d805a250804e01f800a011847601689421b780320008052015867e027886e8ce8d01016c00a00c86ae10d40536b5845a6d3404701f800a00c804a01f800a076804615fa19e00080526618c4e65e4053011807e00281da15fa19e0008032014805a3139c31016c05600081be07683ce3139b12686809e13d8095014c07e00281be076803270f9c4e689809a15fa19e6fa86fe0004047002803201f804601699866d79c3e0148b0601781da06f9c4e689886e02689ae0f38b9603786d66fa8eb26c7816e3b2869a941405f00c800a012807d016c00a00c807e017804a656800a01f81da06f997a65188de04683ce0169955017c046002803201f8052018843606f805e6859c326d388de04683ce0169b0d017c07e00281be00c843615f83ce0229a0268185b6017408b026808a025886e23789ae7338065025db126f7a3560ab96f5022c4f613a9af9019d45602d8445018c00a076807d011c0466b9404f0768681011c0326b5994e002804601f404b0768435011c0460769ad9011c0566ab886e01181be67f404702684ea04680b2013400b01181e6022804a0259aae019806201199fe044809a00c9ad647c807e02884ae002878e1bd88766a985121d3830a05e80b33bf8ed2037400b01f80660188046012808a67f80a20258112002894215c820e0ab80b23b2920d02cc4ae0268f5e3bda37205e9aa60c285121d340a30128096019807e018804602299fe6ab8112026800a02883ce0839aa60ab84de4838eca3d78ef6746a35e05f8b326b988d667340a30128096018808a00c9ad6040878d025c00a028812e02540a30028bc20198062011804a02299fe04498ba00c9ad647c807e10d9ada229886e29987da26b847a12b9ffe6b98df60139aea3bf8afe84b408b022800a00c807e15f80a20258435028c08a19e8009022c0660188046012881211580326d38b0600291f21d98a6608382ae4838ece3d182f20cf84be1798b1a37da2ca77884b5011c00a01fa346019806200c804a47c81ce10d83ce250857208382ae0288456011808a6d3825e12340a36ab805e6a9408b0d884560119b4e097809e98a406700c807e01999a202283ce028408b01f8066668803202280a30738435022c06201299b266f809e002807e01999a28d199c600c99e22c191f225099f22cf84e20e68f5a3d1833e67682f218085ea67d99a66759d9a37fa5b61d98df616482bd019c06200c99e201299b200291f201fa01224b809a2c189ae21d99ea2c283ce66f99da0ab80d63b28ece3d78f468d782f20cf99f267d85ea2ed8b460d699d5002c06200c804a47c807e000806600284361a58d0221b90023b7808a0f399be02780dd022c00234090023b7886e11b83ce1cb9aa5002c032012800201980aa01891f201f808a028846e073892e1b689ae0268112218887200283ce6a981ae0ab868e3b28ece3d78ee63fda35e055905203e82fe253857a1e0866a68da2ea0cd83c604388aa100400b044846e62f98b62bd880212b8502141850e6a99ad203e83420c28ba22cf817a3bf8efa3ae8ffa00290623b983a2414826e16b8d2a05581fe3ad40a3626808a000804a02a807e24b857e)) (q (ReplayFast.packedGroup 6 0x59859d038ca8628a819e24289ba0e340d7022858a00380b603580de07b40d700380b603581ea037c19a0f840d73558dd6302808a02d816205981ba76088b6037804223380e20b98351022c08a0354127057894e02d82e5047c41e0d4411b9ee8101045de060d4411309f80e21be410f79780f6010406f01b804101cc0720d4410b00d85e615a40670038065041c37a040c00e19940fb15b81a207a40df05b855a39e947a057406f08c806d007ce8a1d6801d035c05e00040cf29e836d02fc19a07840b3066816607840a706785e1026c0e203b827a02640a31eca219027c44e05440973538411022c01208b408728085b9007c0120074083375810901fc01219640730048831017c0121d9405304189ad013c8a211f403f26084c100cc91e0cb402b00c849d003c00e018a5e200a400f003813900edd0226b400f00380b690f84b9003c02a02d803a0578a660039dbe3a29fe20ce813a7e383967ff82663cd89ad003c03a057855e00f813a0ca9de20e5800e05b403f02d84c2157803a057802a778816e348856a798833a1d2993a43890e6412908200f96160e5403f00a8292299801230788d612b89de0dc9d02792858a26b8b7e0148d5e2f68cba053403b00a80b6375803a05b803615784c2042849e00f813a1e4833a231874a64e90de7bd9e1a9cd9dc61658cba1e2403f367802a0caa32e0e590e60a09f0e0a2403b3758c1e23584ae3558e7a00e8c420239c6900ece7a00a81b204e800e0184033403833900ac0b600e804e017802a00f816e15080320578132069803e05b804e017800e04e403305b854203084ae0048032245836500cc542296816e34980b67ea89ae2df80323818cba087403305b80b600c403f01c802a12b80fe83390ae0028276245803d01cc04e01ac0b612280630ca839500ac05e013803a02d8a6297489ae00a806205b803604e832a10690da439901a091881a24a844100cc0320ed8536948a59d018e5d200e8d5600a805e013803226b80b60ed887e962842900cc32a00c402b018802a05b406300d8b6215a402b013802a04e405f013803a157803605b8e7a0578e5e299805e7e3829e2a38f32303891a1c3892a26b80b604e82d609c832a87d8441017c55e00d816e39e815e2998e5e7ff40571778541013c03a02d804e883a5d27408e5e28c8a66057805600d816e15080c204c83967d49f9a23fa6fe105823e14f40570139d02299a20e397892e974803a023810a02d805643690de40784fe127854213e83962568816339405702d84c1013e43e00e89ae033804e05b9de2016815e15780b6130927e36781920b6404f033855e26b803a3498b7e275804e426a5ae26b80ce15780b600e804e2df89d6349909a35a869a24e900620180562479f7a03487460b6405790f846a11089f608940533228059013cd5678f8216134403f002803e096403b02d847d00bc6364868645004c02e00e801200281d625587ee000403b00b800a01c81d6299816a092812600e8b222a38a862668ab500ec012299844a7268df22a340330c380b6069402f00b8012299803a7409de226b816e2df80320f7800900ec02e0048a667409de226b816e2df8b221209a5622f87b500bc01212a9de2063855a0868461004c052015802e017882a013803a0048a663a28e9e15f816e15d81da74089ae95b8b7e711405f013803a299851615f818e15d404f15f804e00e801201781da713829e036405f299828e015800a1fc88f604f98c66a44057004800a07783d61a5404f0048a6611d87822f3850e36e82f601a804e1a581de002404f143803a1219d3900ec92a15f803a0a387f2299804e1df82cd013c7f2213890a2438c2626a82f500ec052004803a0f6892a8bc403b24a80128bc83d67879c4600e89ad011ce9e011403b2dfa03a05b4013004804e26b891a299803a2478b1a016a03a381a43e05b855a18a403b6958bbe219891a24782ce0164013004802e16a800900bc3d60024013299803a01a80121e08bce1438dba0bd401300e891a0f59d76004850a0794013299803a01380121028e0e2ca83d600b83be01a9d4626b891a10e87f210c8ace199a03a03c88da1b98a4e1bb8d1213482aa0ec82ee1d5875e55e403b00e8053074800900ec91a299803a15e8782143813e0508dba1c998c60b0403b015804e004803a00bca66014401326b891e246801200b81420ee805b14884b9015ca66383857e0a340531028e0a35e88be0a5404f246808500ecaa608e40336e381f667a40270e9856e0dc8016129809209a40171098015008c56e9bb83e614983ae005803a2c2811e02080be0828b0a2fd824e95ba20e1639d01005c03a2ab8abe2b58ace0b180160088176009834a00c861605b809618a4033397803618b402700e80162ee82c612581ba06680260fb853a394867618c40272af801612581c200e81ba2ee82c60228e5a19d89a226d863e95b402300582c600e829e1d9401700e82c62b58abe1258016008a5160fa8ca6) (ReplayFast.packedGroup 5 0x6dc4027298800a02b86ba0b2402302d8106002849e042800629889e224f808a107879e00885ca1f7808602580ca02e8549008e2c689c80a9001c00a02d849e0088dd6003800a02d8082001816e343854284080c20958106462847d008c00a00680b6057856a00d816e1508022041822a75883523e8847d008c0b6002849d003c00e057401715b8372005892233786a60dfa62d003c312160400b0028122003815e24a80b612e8046778816e02d89f67e380dd004c32a122400f002892a048806602d848a12e800e00d8182004803605b80b6019848a009847e0088061009c9322758d262eb8272881402327d803605b85e602d867200a400f2978dd602d84c2003816e0158b7e16889f600c400f02d8dd61608066122808a0038013150a45a018400f02d84c22118106019848a11c8932272a0fe009847d002c00e02d83e2004802e01a800a15b816205981ee0658c0a012800a0dc83fa008851d012c00a9df88b6010837201283f901ac06603f806900bc08a00b4047019806900bc56e07c81ea0628196098806601a89f603b806d004c0b60048a6651e9de215b803a2a1816e271802e03e81f203484d226284b900bca6600ea5ce02d947a01983fe00481667788c0a150947a15680120dc8a669739de205b8dd201180b630280c6348821e32e802d019c06601e809a022800e02d80a205983e215b819a12c9d8207b80e601040a301e808a040856e06681e9026c08a00380b6061816207a856e0f8407b019808a040856e01e81620c8407b019808a048892a040856e12c807a0c9855e0669fee0d49d8204680b6010804e12e84c236a81920b689f6044803205b407b15b816601e80bd019c00e02d83e20199de206a815e00d855e02d8bda046819a7fb83521328de642e9e3e0139dfa1304067019808a046816e03581027fb835202c80c6150809a28c8a660339efa1608125026dfee0d4812205b8b7e02d809a26989f629f80a20c5855a1318a4a0499f66087409b7fb8352022856e048816e2df892a2a28e5e0369eca86c809a02d804e0e5a18e130409b0268745037c03213040db397816e0499f4a02340b315b89e2298a61602ca40225c8cfe0058bf502cc56e04885fa1ce80b1035c00e02d80dd019c08a046800e02d8c0a035815e299947a7788dd2973803a2a1855a05b8df6269812e066819e0f480da0f2944e019412f0c6856e07a8166124802d035cdd602280d605b89f2040856e06688b604ac1ea0e38162))) (q (q (ReplayFast.packedGroup 4 0xb8804e65789f200983720a48076039805202489c20298855002c0063759b823a09c060008116008800a013866600f808e1a7856230689f26df8c4224a80e1004c002001800e0a980126e08016008800a199849a00f40170018dd608480126e08e8270180020a9800e13f802a6dd856219987a61ec804e00f808e2648015004c02a162400f000833200140030e58006000816e9dd961604e400327d84fe001802a00d803e58590ae16280fe03a82826e082ba013801e0e7811e12b800e0b8804200491a26d1996a150800208d8162676400f00380f60588019010c69226f804d00bc072199402b01785bd005c0160b840271b284a1008c79a0d4401f1b28389006c56e0989e5e14b842201040131a49b75003c112043400b1e88351000c00202740070de800302d8106000800a15a40030008006002801a3a2801e03c8c2e01f400302d800a127815e041810a05b8cca06a800629889e2022801a003856a05680120008dde934a6162d290ce431896a10b82d23ca8f9e084852a0c0861e052835e15b85d9004c00a02d849e15a800e057810604280060228bda008835215b802600a918a0e982da1a1801100ac0b6002849e042816e332847e14a859a1868c72) (ReplayFast.packedGroup 2 0x2469f75003e58e002c0020578a6697389f600e9de27e3892a05b803e00c8059000c02a162800e0018dd66e08e8270184fe000802a0028da6004866606687a61ec804e00f808e27c812a048892a0648059004c0060029b8200484fe000802a12b85626dd9a4a63786b61aa869e0ab816e)) (q (ReplayFast.packedGroup 1 0x58e86002815e0e58a661ad803a2df801200f8d227b0909a78f9e3247f802d005c002174815d003c00e04e401303c8e0651e829e2f68cba) (ReplayFast.packedGroup 0 0x60038002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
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
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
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
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  intro h16 h30 h38 h56 h72 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 33 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1044,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),(zp true [11,22] [16] 1 0 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1175,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z2041,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),Z2041,Z2041⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,61] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1321,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1321,Z1321⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R Z696 u30 30),(zp true [11,21,22] [] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1516 u94 94),(zp true [22,61,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 6 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1784,(zp true [31,61,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2837 u120 120),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1193,(zp true [14,22,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z500,(zp true [31,59] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R Z1358 u94 94),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,22,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1585,(zp true [25,31,61] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 55 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1128,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1860,(zp true [59,61,62] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R u56 Z2859 56),(zp false [30,57,63] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z325 u8 8),(zp true [14,25] [16] 1 0 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u72 Z1235 72),(zp true [14,26,59] [] 0 0 (by decide)),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩,⟨⟨Z926,(zp true [11,26,38] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1606,(zp true [26,28,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R Z2652 u20 20),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 7 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1153,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1890,(zp false [17,51] [40] 1 0 (by decide)),Z1890,Z1890⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨(R u72 Z383 72),(zp true [22,41] [32] 0 1 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1286,(zp true [14,31,61] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,20,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1437 u20 20),(zp true [22,35,41] [] 0 0 (by decide)),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk113.1.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u84 Z1018 84),(zp true [11,31,59] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1622,(zp true [26,61,62] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1065,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2793 56),(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1179,(zp true [14,21,28] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨(R Z2047 u111 111),(R (R (zp false [29,54] [40] 0 0 (by decide)) u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z459,(zp true [28,35] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R Z1329 u30 30),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk45.1.2.2.1.1,(R (R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z764,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z764,Z764⟩,⟨Z1573,(zp true [25,26,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1099,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1099,Z1099⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2844 56),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z268 u8 8),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1197,(zp true [14,25,28] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2175,(zp false [3,17,33] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [31,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,(zp true [21,41,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2329,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,25,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1589,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1589,Z1589⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1140,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1140,Z1140⟩,⟨Z1870,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1870,Z1870⟩,⟨(R u56 Z2864 56),(zp false [51,57,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),(zp true [14,28,35] [] 0 0 (by decide)),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [59,62] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1414,(zp true [22,26,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [9,51,63] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩,⟨⟨(R Z957 u20 20),(zp true [11,26,62] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1610,(zp true [26,31,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u84 Z2669 84),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 61 5 (by decide)),Z141,Z141⟩,⟨Z1157,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1157,Z1157⟩,⟨(R Z1939 u102 102),(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u72 Z391 72),(zp true [25,28] [16] 1 0 (by decide)),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1301,(R (R (zp true [14,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1301,Z1301⟩,⟨bk43.2.1.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z618,(zp true [11,14,22] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R Z1489 u30 30),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u84 Z1025 84),(zp true [11,35,62] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u16 Z1631 16),(zp true [28,31,41] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1071,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨Z1755,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1755,Z1755⟩,⟨Z2807,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [11,37] [16] 1 0 (by decide)) u38 38) u102 102),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1185,(zp true [14,21,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u112 Z2080 112),(zp false [30,51] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z475,(zp true [28,61] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1341,(zp true [21,28,38] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R u45 Z2312 45),(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,21,61] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1577,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1577,Z1577⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1107,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1841,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u102 102),Z1841,Z1841⟩,⟨(R u56 Z2849 56),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u38 38) u78 78) u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u56 Z1210 56),(zp true [14,25,59] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2180,(zp false [3,23,63] [] 0 0 (by decide)),Z2180,Z2180⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z512,(zp true [35,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1383,(zp true [22,25,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z901,(zp true [11,25,38] [] 0 0 (by decide)),Z901,Z901⟩,⟨Z1596,(zp true [25,38,59] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 59 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1145 u94 94),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1879,(zp false [9,17] [40] 1 0 (by decide)),Z1879,Z1879⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u72 Z336 72),(zp true [14,61] [32] 0 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1258,(zp true [14,28,59] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1420,(zp true [22,28,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩,⟨⟨Z962,(zp true [11,28,38] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1614,(zp true [26,35,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 62 2 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1161,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1161,Z1161⟩,⟨Z2009,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2009,Z2009⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R (R u72 Z400 72) u80 80),(zp true [25,62] [16] 1 0 (by decide)),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1306,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1306,Z1306⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,14,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1503,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2521 113),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 5 0 (by decide))⟩,⟨⟨(R u84 Z1034 84),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1644 16),(zp true [28,35,59] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u56 Z2745 56),(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1089,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨(R Z1779 u102 102),(zp true [31,41,61] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2833,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1189,(zp true [14,22,26] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [51,63] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z488,(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),Z488,Z488⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk109.1.2.2.1.2,(zp false [6,57,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z783 16),(zp true [11,22,28] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1581,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1581,Z1581⟩,⟨Z2575,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2575,Z2575⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1122,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1852,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u102 102),Z1852,Z1852⟩,⟨(R u56 Z2853 56),(zp false [30,33,39] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z319,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z319,Z319⟩,⟨Z1229,(zp true [14,26,31] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2203,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2203,Z2203⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1403,(zp true [22,25,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨(R u84 Z920 84),(zp true [11,26,28] [] 0 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1602,(zp true [26,28,31] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u56 Z2633 56),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1149,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1886,(zp false [17,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z344,(R (R (zp true [21,37] [32] 0 1 (by decide)) u38 38) u102 102),Z344,Z344⟩,⟨Z1276,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1276,Z1276⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z589,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨Z1429,(zp true [22,31,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u84 Z970 84),(zp true [11,28,62] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1618,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1618,Z1618⟩,⟨bk49.2.1.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1166,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z2026,(R (R (R (zp false [27,29] [46] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2026,Z2026⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R (R u72 Z405 72) u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1311,(zp true [14,59,62] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,14,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1510,(zp true [22,41,59] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(zp true [11,41,61] [] 0 0 (by decide)),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨Z2778,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2778,Z2778⟩,(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1051,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1051,Z1051⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R Z2785 u102 102),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(zp true [11,25] [16] 1 0 (by decide)),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1176,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨(R Z2043 u111 111),(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1322,(zp true [21,25,41] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z724,(zp true [11,21,25] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R Z1517 u94 94),(zp true [25,26,28] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 44 0 (by decide)),Z35,Z35⟩,⟨Z1095,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2838 u120 120),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z244,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1194,(zp true [14,22,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z501,(zp true [31,61] [16] 1 0 (by decide)),Z501,Z501⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,22,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1586,(zp true [25,31,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.2.1.2.2,(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 9 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1131,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z1862,(zp false [3,9] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2860 56),(zp false [33,53,57] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u72 Z328 72),(zp true [14,26] [16] 1 0 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u84 Z1238 84),(zp true [14,26,61] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [41,61] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [9,30,54] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩,⟨⟨Z934,(zp true [11,26,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1607,(zp true [26,31,35] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2662,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2662,Z2662⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 61 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1154,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨bk45.1.2.1.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u72 Z385 72),(zp true [22,61] [16] 1 0 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1287,(zp true [14,31,62] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2242,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2242,Z2242⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u20 20),(zp true [22,35,59] [] 0 0 (by decide)),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u84 Z1019 84),(zp true [11,31,61] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1623,(zp true [28,31,35] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1067,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1731,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1731,Z1731⟩,⟨(R u56 Z2795 56),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1180,(zp true [14,21,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R Z2048 u111 111),(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z466,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),Z466,Z466⟩,⟨(R Z1330 u30 30),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [6,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1574,(zp true [25,26,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1101,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1833,(zp true [35,61,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2845 56),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1198,(zp true [14,25,31] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2176,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2176,Z2176⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [35,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1371,(zp true [21,59,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,25,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1590,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1590,Z1590⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1142 u94 94),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1873,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2865 56),(zp false [53,57,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u72 Z332 72),(zp true [14,41] [32] 0 1 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1254,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1254,Z1254⟩,⟨(R u43 Z2225 43),(zp false [3,30,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z559,(zp true [61,62] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1416,(zp true [22,28,31] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨(R Z958 u20 20),(zp true [11,28,31] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1611,(zp true [26,31,61] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u84 Z2674 84),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(zb 62 0 (by decide)),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1158,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1996,(zp false [18,54] [40] 1 0 (by decide)),Z1996,Z1996⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u72 Z392 72),(zp true [25,31] [16] 1 0 (by decide)),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1302,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1302,Z1302⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,14,25] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1490 u30 30),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨(R u84 Z1027 84),(R (R (zp true [11,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1633 16),(zp true [28,31,59] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1072,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨(R Z1756 u38 38),(zp true [31,38,61] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2827,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,37] [32] 0 0 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1186,(zp true [14,21,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u72 Z2082 72),(zp false [30,54] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z477,(zp true [28,62] [16] 1 0 (by decide)),Z477,Z477⟩,⟨Z1342,(zp true [21,28,59] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,21,62] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1578,(zp true [25,28,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.1.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1108,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1843,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u102 102),Z1843,Z1843⟩,⟨(R u56 Z2850 56),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R (zp true [13,37] [32] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u56 Z1216 56),(zp true [14,25,61] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2199,(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2199,Z2199⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1384,(zp true [22,25,31] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R u112 bk109.2.2.1.1.2 112),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨(R Z904 u20 20),(zp true [11,25,59] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1599,(zp true [25,59,61] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 8 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1146 u94 94),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1880,(zp false [9,18] [40] 1 0 (by decide)),Z1880,Z1880⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z340,(zp true [14,62] [16] 0 0 (by decide)),Z340,Z340⟩,⟨Z1266,(zp true [14,28,61] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1423,(zp true [22,28,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u49 Z2505 49),(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩,⟨⟨(R u84 Z967 84),(zp true [11,28,41] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1615,(zp true [26,35,61] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,33,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(zb 62 3 (by decide)),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1163,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1163,Z1163⟩,⟨Z2017,(zp false [24,54] [40] 1 0 (by decide)),Z2017,Z2017⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R (R u72 Z401 72) u80 80),(zp true [26,28] [32] 0 1 (by decide)),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1307,(zp true [14,41,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,14,35] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1506,(zp true [22,38,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u16 Z1645 16),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u56 Z2747 56),(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2747 56),(R u56 Z2747 56)⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1090,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1090,Z1090⟩,⟨(R Z1780 u102 102),(zp true [31,41,62] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2834 u120 120),(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1190,(zp true [14,22,28] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [53,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z489,(zp true [31,38] [16] 1 0 (by decide)),Z489,Z489⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u16 Z789 16),(zp true [11,22,31] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1582,(zp true [25,31,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1124,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1853,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u102 102),Z1853,Z1853⟩,⟨(R u56 Z2855 56),(zp false [30,33,51] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z320,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨(R u72 Z1230 72),(zp true [14,26,35] [] 0 0 (by decide)),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2204,(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2204,Z2204⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [37,61] [16] 1 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1404,(zp true [22,25,61] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨(R u84 Z921 84),(zp true [11,26,31] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1603,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1603,Z1603⟩,⟨(R u56 Z2634 56),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1150,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1887,(R (R (zp false [17,29] [40] 0 0 (by decide)) u30 30) u94 94),Z1887,Z1887⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z346,(zp true [22,25] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1278,(zp true [14,31,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨Z593,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨Z1432,(zp true [22,31,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1619,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1619,Z1619⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1167,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2028,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),Z2028,Z2028⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z406,(R (R (zp true [26,37] [32] 0 1 (by decide)) u38 38) u102 102),Z406,Z406⟩,⟨Z1315,(zp true [14,61,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,14,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1513 u94 94),(zp true [22,41,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(zp true [11,59,61] [] 0 0 (by decide)),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [28,41,59] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u84 Z187 84),(zp true [11,26] [16] 1 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1177,(zp true [14,21,25] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R Z2044 u111 111),(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1323,(zp true [21,25,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z732 16),(zp true [11,21,26] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1518,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1518,Z1518⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 44 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1096,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2841 56),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1195,(zp true [14,22,62] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z505,(zp true [31,61] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1360,(zp true [21,38,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,22,61] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1587,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1587,Z1587⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 55 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1133,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1863,(zp false [3,18] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2861 56),(zp false [39,51,54] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u72 Z329 72),(zp true [14,26] [32] 0 1 (by decide)),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),(zp true [14,26,62] [] 0 0 (by decide)),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1411 u92 92),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [9,30,57] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩,⟨⟨Z936,(zp true [11,26,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1608,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1608,Z1608⟩,⟨(R u84 Z2663 84),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 61 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1155,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨bk45.1.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u72 Z386 72),(zp true [22,61] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1292,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1292,Z1292⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1466,(zp true [22,35,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u84 Z1021 84),(zp true [11,31,62] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1624,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1624,Z1624⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1068,(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1068,Z1068⟩,⟨Z1745,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1745,Z1745⟩,⟨(R u56 Z2796 56),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1183,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1183,Z1183⟩,⟨Z2049,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),Z2049,Z2049⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z471,(zp true [28,41] [32] 0 1 (by decide)),Z471,Z471⟩,⟨(R Z1332 u30 30),(zp true [21,26,62] [] 0 0 (by decide)),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1575,(zp true [25,26,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 48 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1102,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1837,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u38 38) u102 102),Z1837,Z1837⟩,⟨(R u56 Z2846 56),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1201,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1201,Z1201⟩,⟨Z2177,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2177,Z2177⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [35,41] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1381,(zp true [21,61,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,25,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1591,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1591,Z1591⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1143 u94 94),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1875,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1875,Z1875⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨(R u72 Z334 72),(zp true [14,59] [32] 0 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1255,(zp true [14,28,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z565,(zp true [61,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1417,(zp true [22,28,35] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨(R Z959 u20 20),(zp true [11,28,35] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1612,(zp true [26,31,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R Z2675 u120 120),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(m.conC 6 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1159,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1159,Z1159⟩,⟨Z2000,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2000,Z2000⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u72 Z395 72),(zp true [25,59] [16] 1 0 (by decide)),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1304,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1304,Z1304⟩,⟨bk43.2.1.1.2.2.1,(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(zp true [11,14,26] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1491 u30 30),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u84 Z1028 84),(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1635 16),(zp true [28,31,61] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2734,(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2734,Z2734⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1076,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1771,(zp true [31,38,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2828,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1187,(zp true [14,21,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u112 (R u72 Z2084 72) 112),(zp false [51,54] [40] 0 0 (by decide)),(R u112 (R u72 Z2084 72) 112),(R u112 (R u72 Z2084 72) 112)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z478,(zp true [28,62] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1343,(zp true [21,28,62] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [6,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u16 Z778 16),(zp true [11,22,25] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1579,(zp true [25,28,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,54,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1111,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1849,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),Z1849,Z1849⟩,⟨(R u56 Z2851 56),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1222 u8 8) u20 20),(zp true [14,25,62] [] 0 0 (by decide)),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2201,(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2201,Z2201⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1385,(zp true [22,25,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R Z906 u20 20),(zp true [11,25,61] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1600,(zp true [25,59,62] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2626,(zp false [20,30,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 59 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1147 u94 94),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,(zp false [9,24] [40] 1 0 (by decide)),Z1884,Z1884⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z341,(zp true [14,62] [32] 0 0 (by decide)),Z341,Z341⟩,⟨Z1267,(zp true [14,28,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z579,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨Z1425,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1425,Z1425⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩,⟨⟨(R u84 Z968 84),(zp true [11,28,59] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1616,(zp true [26,35,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.2.2.1.2.1,(zp false [23,54,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 62 4 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1164,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1164,Z1164⟩,⟨Z2020,(R (R (R (zp false [27,29] [40] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2020,Z2020⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R (R u72 Z403 72) u80 80),(zp true [26,31] [16] 1 0 (by decide)),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1309,(zp true [14,41,61] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1507,(zp true [22,38,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(zp true [11,38,61] [] 0 0 (by decide)),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1647 u30 30),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2749 56),(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 42 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1091,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1781,(zp true [31,59,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2835 u120 120),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,61] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1191,(zp true [14,22,31] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [54,63] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z495,(zp true [31,41] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [21,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk109.1.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1583,(zp true [25,31,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 55 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1125,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1856,(zp true [38,59,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2856 56),(zp false [30,39,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1232 84),(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2205,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2205,Z2205⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1407 u92 92),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 Z2475 112),(R (R (zp false [9,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(R u56 (zu 63 0 [61,59,55] (by decide)) 56)⟩,⟨⟨(R u84 Z923 84),(zp true [11,26,35] [] 0 0 (by decide)),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1604,(zp true [26,28,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u56 Z2639 56),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 61 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1151,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1888,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1888,Z1888⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u72 Z380 72),(zp true [22,28] [16] 1 0 (by decide)),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1281,(zp true [14,31,41] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1434 u20 20),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z988,(zp true [11,31,38] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1620,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1620,Z1620⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(zp true [11,14] [16] 1 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1172,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2032,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2032,Z2032⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,41] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1316,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1316,Z1316⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [11,14,61] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1514 u94 94),(zp true [22,59,61] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 6 1 (by decide))⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(zp true [11,59,62] [] 0 0 (by decide)),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [28,59,61] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2782 u120 120),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(zb 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1064,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2787,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z194,(zp true [11,26] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1178,(zp true [14,21,26] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R Z2046 u111 111),(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z455,(zp true [28,31] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1327,(zp true [21,26,28] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [6,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z750,(zp true [11,21,28] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1572,(zp true [25,26,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 44 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1098,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2843 56),(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z264,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z264,Z264⟩,⟨Z1196,(zp true [14,25,26] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2155,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2155,Z2155⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z506 u78 78),(zp true [31,62] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,(zp true [21,38,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,23,57] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,22,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1588,(zp true [25,35,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 56 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1134,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z1869,(zp false [3,24] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2862 56),(zp false [51,54,63] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u72 Z330 72),(R (R (zp true [14,37] [32] 0 0 (by decide)) u38 38) u102 102),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u72 Z1241 72),(zp true [14,28,31] [] 0 0 (by decide)),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [59,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1412,(zp true [22,26,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [9,51,57] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z954,(zp true [11,26,61] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1609,(zp true [26,31,38] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R u84 Z2664 84),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 61 4 (by decide)),Z139,Z139⟩,⟨Z1156,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u72 Z389 72),(zp true [22,62] [16] 1 0 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1293,(zp true [14,35,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,14,21] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1477,(zp true [22,35,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u84 Z1022 84),(R (R (zp true [11,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1625,(zp true [28,31,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1070,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨(R Z1754 u38 38),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2797 56),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [11,37] [16] 0 0 (by decide)) u38 38) u102 102),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1184,(zp true [14,21,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R u56 Z2055 56),(R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z472,(zp true [28,59] [16] 0 0 (by decide)),Z472,Z472⟩,⟨(R Z1333 u30 30),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1576,(zp true [25,28,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 48 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1105,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1840,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u38 38) u102 102),Z1840,Z1840⟩,⟨(R u56 Z2847 56),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R (zp true [13,37] [16] 0 0 (by decide)) u38 38) u78 78) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1205 56),(zp true [14,25,41] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2178,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2178,Z2178⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [35,61] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1382,(zp true [22,25,26] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk45.2.2.1.2.1,(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z883,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z883,Z883⟩,⟨Z1592,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1592,Z1592⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1144,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1876,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1876,Z1876⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u72 Z335 72),(zp true [14,61] [16] 1 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1257,(zp true [14,28,41] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,54,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z570 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1419,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1419,Z1419⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(R u112 (zu 63 1 [61,59,47] (by decide)) 112)⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1613,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1613,Z1613⟩,⟨Z2681,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2681,Z2681⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(zb 62 1 (by decide)),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1160,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1160,Z1160⟩,⟨Z2006,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2006,Z2006⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R u72 Z398 72),(zp true [25,61] [16] 1 0 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1305,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1305,Z1305⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,14,28] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1492,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1492,Z1492⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1642 16),(zp true [28,31,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2736 56),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1088,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1088,Z1088⟩,⟨(R Z1778 u102 102),(zp true [31,41,59] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2831,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,41] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1188,(zp true [14,22,25] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R u112 (R u72 Z2093 72) 112),(zp false [51,54] [40] 1 0 (by decide)),(R u112 (R u72 Z2093 72) 112),(R u112 (R u72 Z2093 72) 112)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z480,(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),Z480,Z480⟩,⟨Z1353,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1353,Z1353⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u16 Z780 16),(zp true [11,22,26] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1580,(zp true [25,31,35] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1114,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1850,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u38 38) u102 102),Z1850,Z1850⟩,⟨(R u56 Z2852 56),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z300,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z300,Z300⟩,⟨(R u84 Z1228 84),(zp true [14,26,28] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2202,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1397,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1397,Z1397⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R Z907 u20 20),(zp true [11,25,62] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1601,(zp true [25,61,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2628,(zp false [20,54,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 59 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1148,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1885,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1885,Z1885⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z343,(zp true [21,28] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1270,(zp true [14,31,35] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1426,(zp true [22,31,38] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u84 Z969 84),(zp true [11,28,61] [] 0 0 (by decide)),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1617,(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1617,Z1617⟩,⟨bk49.2.1.2.2.2.1,(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z178 72),(zb 62 5 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1165,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2021,(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92) u94 94),Z2021,Z2021⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [26,31] [32] 0 1 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1310,(zp true [14,59,61] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,14,38] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1509,(zp true [22,38,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u84 Z1038 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1660,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1660,Z1660⟩,⟨Z2769,(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2769,Z2769⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 42 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1093,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R Z1782 u102 102),(zp true [31,59,62] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2836 u120 120),(R (R (zp false [29,33,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1192,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1192,Z1192⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z499,(zp true [31,59] [16] 1 0 (by decide)),Z499,Z499⟩,⟨(R Z1357 u92 92),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,22,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1584,(zp true [25,31,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 55 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1127,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1858,(zp true [38,61,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2858 56),(zp false [30,54,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u84 (R u72 Z1233 72) 84),(zp true [14,26,38] [] 0 0 (by decide)),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [37,62] [16] 1 0 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u112 Z2478 112),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨(R u84 Z924 84),(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1605,(zp true [26,28,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u56 Z2645 56),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 61 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1152,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1152,Z1152⟩,⟨Z1889,(R (R (zp false [17,29] [46] 0 0 (by decide)) u30 30) u94 94),Z1889,Z1889⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u72 Z382 72),(R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u102 102),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1284,(zp true [14,31,59] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1435 u20 20),(R (R (zp true [22,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u84 Z1016 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1621,(zp true [26,59,61] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(zp true [11,14] [32] 0 1 (by decide)),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1173,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z2038,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z2038,Z2038⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z429,(zp true [26,41] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1317,(zp true [21,25,28] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z682 16),(zp true [11,14,62] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1515 u94 94),(zp true [22,59,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 6 2 (by decide))⟩,⟨⟨Z1042,(zp true [11,61,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [28,59,62] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(zb 33 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
