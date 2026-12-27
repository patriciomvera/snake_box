import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s30038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388927) (lf 7674638261661448142890) (lf 57349)) (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672815) (lf 116560715481146) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 97866467393556) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 3522871) (lf 9003074054247129382960) (lf 110511187370117)) (node (lf 15906218155) (lf 900825488254632000) (lf 15906218155) (lf 15906218155)) (node (lf 8412634141899923931268) (lf 140752454844436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 97867675353126) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3506559) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 1089971177395601554) (lf 7084306415907579953182) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707854109071898132676) (lf 950360688390766642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 134153170223166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1810581) (lf 11544059948) (lf 1810581) (lf 1810581)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632900) (lf 6494019600652427411464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 8781478931584518651940) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1335443) (lf 3162371) (lf 7010609518202224869418) (lf 1335443)) (node (lf 101716168335497) (lf 15033172035) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019871287689374) (lf 116561118134336) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810645) (lf 8707601874500905631764) (lf 1810645) (lf 1810645))) (node (node (lf 1400971) (lf 3342661) (lf 9002857882564526833714) (lf 1400971)) (node (lf 26941189316623) (lf 1008919575893114958) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877828) (lf 14966980688) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 114360618450986) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691192343) (lf 1335440) (lf 3691192343) (lf 3691192343)) (node (lf 3825508373) (lf 7084387480700872769566) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 1098994320306765886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 130857722298476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140077751713934) (lf 376867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 12482723886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 6936804508817045258248) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 8707800041680603316260) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 1153051258388316202) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 1080947483117223960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197744829) (lf 8265069198701746569292) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397716005191888) (lf 8707664924895688933396) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 918828891648376964) (lf 3408225) (lf 1153024871048380472) (lf 918828891648376964)) (node (lf 35737416622121) (lf 6715371531134182948888) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560226109437932765320) (lf 1004403882979688484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 17181311024) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988180) (lf 13087473688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855638) (lf 9372026940224896368670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 91268592222216) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 6494019616045590200356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774711505958748292) (lf 864793393975787578) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 9224227824150620029082) (lf 13825065006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 90169483231246) (lf 1777753) (lf 1777753)) (node (lf 17248985305) (lf 6789194543922755797030) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 40133852209157) (lf 3424553) (lf 7674692308155511570480) (lf 40133852209157)) (node (lf 59926672416811) (lf 1144006673993547816) (lf 59926672416811) (lf 59926672416811)) (node (lf 1614019) (lf 139652204838996) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764490) (lf 3342703) (lf 1153029269363392572) (lf 927828394321764490)) (node (lf 132503030800529) (lf 8265006119719660945432) (lf 132503030800529) (lf 132503030800529)) (node (lf 12249052440094493458500) (lf 1004406082405629994) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846266603) (lf 130854232637496) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080595987) (lf 1144003926154002462) (lf 2080595987) (lf 2080595987)) (node (lf 9076653869361651925142) (lf 9371783751342576058408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 6936714436824497684488) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 8707655926492527198244) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1035920284480454790) (lf 12886237248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244527) (lf 113261912113206) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777817) (lf 8781415869095107444750) (lf 1777817) (lf 1777817)) (node (lf 17114816755) (lf 1153022670817132582) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1106053) (lf 9445881518900173848766) (lf 1153018273038991402) (lf 1106053)) (node (lf 31339370061833) (lf 1144026468625399884) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691405471) (lf 139650460008506) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 107762072190996) (lf 2056395) (lf 2056395))) (node (node (lf 110512261177481) (lf 3350935) (lf 6936804531906789441586) (lf 110512261177481)) (node (lf 12685025453) (lf 1080969473349779520) (lf 12685025453) (lf 12685025453)) (node (lf 13893181639) (lf 14966669354) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 114360350015526) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677893651) (lf 1335363) (lf 8707908152260916215888) (lf 1677893651)) (node (lf 3825623077) (lf 94568603549726) (lf 3825623077) (lf 3825623077)) (node (lf 61028197523471) (lf 1098994319501459506) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218401956012) (lf 129755526299716) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1302559) (lf 107214597963822) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 116559775957036) (lf 12953526441) (lf 12953526441)) (node (lf 134704470204565) (lf 7674611221371986198536) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 7674692301558441803812) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8707709972986590625834) (lf 2483101701)) (node (lf 128104984289445) (lf 16107462768) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356260921) (lf 7600977402648716738632) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 6789167512429386874900) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3457357) (lf 1153025970157371442) (lf 11476885643)) (node (lf 25841409253391) (lf 14228258900) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 16376291444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 134151828045866) (lf 1908841) (lf 1908841))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 7852236837) (lf 102265185058846) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 1071979320820219984) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 17181868148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 352291) (lf 139651063988270) (lf 352291) (lf 352291)) (node (lf 138001528627387) (lf 1080969471201902638) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023641) (lf 7674692286165279014920) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 9003056033251550101540) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 7010564485504485965872) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 837756401773658142) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115557171377) (lf 8855446073854818779212) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 7674674278363839266836) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 43433863667727) (lf 3514795) (lf 8560226100085774745656) (lf 43433863667727)) (node (lf 62125695672361) (lf 900803493190025240) (lf 62125695672361) (lf 62125695672361)) (node (lf 1663051) (lf 1044957720103157796) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 107764085456946) (lf 15638241481) (lf 15638241481))) (node (node (lf 84122774184073) (lf 107212987285534) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 837761893560336424) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595529) (lf 101164197019656) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 7010528450110397169700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1026915284114751620) (lf 1008913531397734458) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548349) (lf 16107044910) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 97866064740366) (lf 6510288969) (lf 6510288969)) (node (lf 17248887001) (lf 8707655927592038826022) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 1153024870511509552) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 105562780467246) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412161093) (lf 1004392885984198664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819))) (node (node (lf 11879456911) (lf 3482023) (lf 1153035866433257532) (lf 11879456911)) (node (lf 1080961228892078224) (lf 8265042148516679974936) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912724082885) (lf 950360688256548912) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 107764756545596) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269907) (lf 819747502097350696) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 7527172394363048755240) (lf 1515577) (lf 1515577)) (node (lf 8265082710607389065360) (lf 8781388844198808289288) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347177) (lf 6936777502612443775012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211743) (lf 131953610063926) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 7010564466812788293646) (lf 1007699) (lf 1007699)) (node (lf 16846250171) (lf 8781496947082539794470) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 8707664936990316838954) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 1008922877850550356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117023) (lf 7600977398250670227520) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 134150351650836) (lf 1810525) (lf 1810525))) (node (node (lf 7379454313395251101828) (lf 3473729) (lf 8781478939281100046386) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 1008916277358231624) (lf 15906218149) (lf 15906218149)) (node (lf 13893165191) (lf 14966734898) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 134151559610406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268876947) (lf 107213659177000) (lf 8781713156148537688168) (lf 10268876947)) (node (lf 4094058517) (lf 918821190502826014) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644900102929432590) (lf 1004407182856798264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 129756331606096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86441664369572064459407374) (lf 107215269134382) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 837769590141796398) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 6936768480020026228744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9002857874867945439268) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8781505956480817807402) (lf 10000343173)) (node (lf 101716705222793) (lf 1144046259834699888) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806208975238779568176) (lf 8265069196502723313736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 6567833605142233874452) (lf 2089183) (lf 2089183))) (node (node (lf 1679499) (lf 3539279) (lf 9003074055346641010738) (lf 1679499)) (node (lf 61027123585063) (lf 16107307120) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 1004393987374891044) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 103365904662576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671546503) (lf 864780748853870616) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966112276) (lf 9371810767442782191646) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53331750412361) (lf 140753327775852) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 6789149506826970382372) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1400995) (lf 900827140072210486) (lf 1400995) (lf 1400995)) (node (lf 138001394393259) (lf 927851479636181038) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728663) (lf 1153024867827154952) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 1153051257985663012) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 1153019372953288752) (lf 13355786375)) (node (lf 837764100167843978) (lf 92368640786472) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 869299194305118384) (lf 116562057658446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 7010609506107596963860) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 3309923) (lf 1153055657374416952) (lf 87420906365063)) (node (lf 106114751766697) (lf 7527091320773662916632) (lf 106114751766697) (lf 106114751766697)) (node (lf 13758980235) (lf 1099000915631702052) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 134152364916786) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 119309428007061) (lf 864780749256523806) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 11274666024) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595473) (lf 127552476479496) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 9002776810074652622884) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88859811120685952419553314) (lf 1144016570873266234) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575917) (lf 102266795671606) (lf 4362575917) (lf 4362575917)) (node (lf 14564368585) (lf 130851414065166) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913527000) (lf 7010564480006927826982) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 92918464454791) (lf 3457327) (lf 8560172052492199690288) (lf 92918464454791)) (node (lf 11068532865974057410596) (lf 131951059927086) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 97926681115943859833552900) (lf 1044957718224109576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 114360215797796) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559503) (lf 3187075) (lf 8781713131959281877052) (lf 114910844559503)) (node (lf 1466419) (lf 113259898847256) (lf 1466419) (lf 1466419)) (node (lf 15906480331) (lf 950363986791481392) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 130854501072956) (lf 1941613) (lf 1941613))) (node (node (lf 10671579275) (lf 864783498371137576) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 116559507521576) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855446076609772716176) (lf 6567788562548890320904) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347121) (lf 8781451909986754379812) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956063) (lf 7822284280641524072506) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 8781478919489890746382) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 7674728331454972461094) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597575) (lf 17248952513) (lf 7674674290458467172394) (lf 1597575)) (node (lf 128104447402149) (lf 1144030866671910996) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833759) (lf 8265069192104676802624) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 6567779561946705330196) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3178821) (lf 7674692309255023198258) (lf 1138699)) (node (lf 34637904994347) (lf 927853683088670796) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729796874309) (lf 14966816828) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 101166478721066) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408773) (lf 107215269789760) (lf 14295408773) (lf 14295408773)) (node (lf 7852154901) (lf 6863008537417445982238) (lf 7852154901) (lf 7852154901)) (node (lf 113813078204559) (lf 1062972120223285308) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438324271) (lf 129757942218856) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 999886538786652302) (lf 113260637044782) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 12214255662) (lf 34638576115755) (lf 34638576115755)) (node (lf 778263) (lf 8560081958509419560968) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 1153025969217847332) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1351813) (lf 3211535) (lf 8707800044979138199594) (lf 1351813)) (node (lf 8560118009301034123428) (lf 837753103238774808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441187619047669808) (lf 8855446071655795523656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1153018271562596372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13758734481) (lf 3473749) (lf 8560136028093227171896) (lf 13758734481)) (node (lf 1450033) (lf 7526983234382605828120) (lf 1450033) (lf 1450033)) (node (lf 119311039013001) (lf 1004399484933111844) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145191) (lf 127555160834096) (lf 16175145191) (lf 16175145191))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 116558836432926) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843418185) (lf 6936615357632695353352) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 8707610890496253411364) (lf 1974385) (lf 1974385))) (node (node (lf 6778363941) (lf 12215148598) (lf 6778363941) (lf 6778363941)) (node (lf 102816351084699) (lf 1008918473160097838) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 8707908112678497615880) (lf 2023623) (lf 2023623)) (node (lf 17249001705) (lf 6567806593440074252326) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8707691961886615994416) (lf 11208417415)) (node (lf 1053944578863022218) (lf 918826692624613416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1153027620231119024) (lf 131955220676686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 9002947938064399990804) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955783) (lf 3309929) (lf 1153025970828460092) (lf 113810124955783)) (node (lf 132504104607917) (lf 7527109335172172431384) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 1004403883113906214) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822186296669536392) (lf 1008913529518686238) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 100066832859176) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353741) (lf 6125057697579801018376) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 6936768495413189017636) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 127005875314855) (lf 954870336271843392) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559213) (lf 9371810780636921724982) (lf 12953559213) (lf 12953559213)) (node (lf 1843417) (lf 7010510423617259749390) (lf 1843417) (lf 1843417)) (node (lf 1153056760108089528) (lf 6936804525309719674918) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 84122371432581) (lf 3506485) (lf 9002947953457562779696) (lf 84122371432581)) (node (lf 103915460059301) (lf 1144014370574942262) (lf 103915460059301) (lf 103915460059301)) (node (lf 125908377247941) (lf 1004392886789505044) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 134151425392676) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559497) (lf 3383707) (lf 7674728344649111994430) (lf 114910844559497)) (node (lf 102816619585683) (lf 139648178307096) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629957) (lf 1062965522348212272) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 114361960628286) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269909) (lf 11275624488) (lf 1269909) (lf 1269909)) (node (lf 4362543129) (lf 11543101484) (lf 4362543129) (lf 4362543129)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867)) (node (lf 141303419117745) (lf 7010591500505180471332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57728185999399) (lf 1144024267454660680) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638576082975) (lf 112162668904506) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056413) (lf 90169885884436) (lf 2056413) (lf 2056413)) (node (lf 141304358985967) (lf 6567833617236861780010) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106334) (lf 8560081977201117233194) (lf 90117)) (node (lf 31338833158153) (lf 13691543628) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216672799) (lf 123157785346106) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715))) (node (node (lf 110512261111941) (lf 3359035) (lf 1153051258790969392) (lf 110512261111941)) (node (lf 103915728511141) (lf 918839886764146752) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670170696942895236) (lf 14161313828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013756563) (lf 3539327) (lf 1153035866970128452) (lf 12013756563)) (node (lf 1089973376418857106) (lf 7379454321087469649950) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1695823) (lf 1004406082942500914) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 17181425726) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14832607381) (lf 11543273516) (lf 14832607381) (lf 14832607381)) (node (lf 101717107875993) (lf 109962706092076) (lf 101717107875993) (lf 101717107875993)) (node (lf 102762089264516544363790356) (lf 6936741458422261956616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 9002839860469435924516) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597587) (lf 3195139) (lf 7231970447087142141994) (lf 1597587)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 1144019871287656606) (lf 123158187999296) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810637) (lf 9002749779680795328532) (lf 1810637) (lf 1810637))) (node (node (lf 1663115) (lf 3408201) (lf 1153024870645727282) (lf 1663115)) (node (lf 61026184060967) (lf 1080977169931173966) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135164195684672269221896) (lf 15839420524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 127554758180906) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691241495) (lf 1597584) (lf 3691241495) (lf 3691241495)) (node (lf 7852204069) (lf 7379535385880762466334) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 140752455188542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 134156257230956) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1335331) (lf 1335342) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 1144016568389681198) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 8560117987306438590472) (lf 1777875) (lf 1777875)) (node (lf 2023667) (lf 9002947946860493013028) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1105927) (lf 3424537) (lf 1153055656434892842) (lf 1105927)) (node (lf 1400875) (lf 10201727000) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 8855365009061525962828) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 9002812830075578630164) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1171471) (lf 3440993) (lf 7674701319752812838968) (lf 1171471)) (node (lf 62125695688745) (lf 7084306412609045069848) (lf 62125695688745) (lf 62125695688745)) (node (lf 8560262138234951729288) (lf 950362886474530852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 101167015591986) (lf 16175145189) (lf 16175145189))) (node (node (lf 84628054252196339615170568) (lf 1144003925751349272) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 139648580960286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 93467615510536) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 6567806592340562624548) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1026915284316102818) (lf 878307492936286266) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9224227824150619963546) (lf 14227767342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288981) (lf 91268994875406) (lf 6510288981) (lf 6510288981)) (node (lf 17248985273) (lf 7010555472807673069606) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 8560136023695180660784) (lf 40134926082057)) (node (lf 33538124898341) (lf 918828891647868972) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 93469494558756) (lf 1925315) (lf 1925315))) (node (node (lf 927828394321764486) (lf 3375473) (lf 8560226102284798001212) (lf 927828394321764486)) (node (lf 132504104607889) (lf 105563317338136) (lf 132504104607889) (lf 132504104607889)) (node (lf 12249124497688531386436) (lf 1004417077522071594) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726091) (lf 134152767569976) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080595979) (lf 1144021518340046878) (lf 2080595979) (lf 2080595979)) (node (lf 9076626847213796245654) (lf 7600923341861002149928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178546321) (lf 7231862342004387381256) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 9002803831672416895012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8486322021408760414342) (lf 12885450816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244511) (lf 8265096208204882935862) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 7010555459613533536270) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 7231970444888118886438) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 6789203553321033809962) (lf 1138821)) (node (lf 57728186064937) (lf 1008919579315667022) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117051) (lf 7600959383852160712768) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 114359142055956) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3375425) (lf 7010591508201761865778) (lf 110512261243017)) (node (lf 130304812916909) (lf 12886081600) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503794375) (lf 14161412144) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845))) (node (node (lf 46730922074131) (lf 107212585435160) (lf 8781695128555888640080) (lf 46730922074131)) (node (lf 3825623061) (lf 819741997224280094) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929465414) (lf 1099000916571226162) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777399830) (lf 102265520603182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526425) (lf 123156845821996) (lf 12953526425) (lf 12953526425)) (node (lf 9003002018649834406084) (lf 8560054936911655288840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 8560136017098110894116) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 8781496949281563050026) (lf 4630585349)) (node (lf 101716168319113) (lf 16107044931) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356260913) (lf 8265060189303468556360) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 8707628896098669903892) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3359055) (lf 8707800049377184710706) (lf 13624500363)) (node (lf 61026049810471) (lf 1080987065535823968) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 16376389748) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 17181261866) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12282175639) (lf 878296495538143256) (lf 12282175639) (lf 12282175639)) (node (lf 7852236821) (lf 9371783745845017919518) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 1062977069569114216) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 6272640672762163413028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 417827) (lf 837769597188259894) (lf 417827) (lf 417827)) (node (lf 103916399648939) (lf 12885426222) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 8560136001704948105224) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1153049058962374692) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 7674647272159237783600) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 1008893187614048286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197728441) (lf 123158993305676) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 8707691946493453205524) (lf 843877) (lf 843877))) (node (node (lf 9961593105863866925062) (lf 3539297) (lf 8707908139066776682552) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 10200924184) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302231115) (lf 1062965521542905892) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 114361155321906) (lf 15638241449) (lf 15638241449))) (node (node (lf 101715094462613) (lf 819744752982736926) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 864783491727212584) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858284177) (lf 103363220307976) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 7674611236765148987428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 4362575931) (lf 17046683694) (lf 4362575931) (lf 4362575931)) (node (lf 6510288921) (lf 103363622961166) (lf 6510288921) (lf 6510288921)) (node (lf 17248886969) (lf 8781442903887011250214) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 8707718983484380266544) (lf 9740205152083657170950)) (node (lf 59926672416805) (lf 109960827043886) (lf 59926672416805) (lf 59926672416805)) (node (lf 55530505183301) (lf 1004393985495842824) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 103365099356196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026940559) (lf 3506545) (lf 8707908141265799938108) (lf 14026940559)) (node (lf 1080969475564863632) (lf 109961363914776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14027432139) (lf 1004403883784994864) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 114361826410556) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269899) (lf 878301994170105896) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 109962437656616) (lf 4362543159) (lf 4362543159)) (node (lf 8855378520966094717072) (lf 1153011673687425032) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 7674647265562168016932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956087) (lf 139650191573046) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 8781451897892126474254) (lf 679963) (lf 679963)) (node (lf 1144052310303654074) (lf 1153024869840420902) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 8781451913285289263146) (lf 1138823)) (node (lf 97318121824421) (lf 1080980471888609364) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 8265060184905422045248) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 17181081620) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 9002839868166017318962) (lf 7379454317793297612932)) (node (lf 15906349229) (lf 1080973871396290632) (lf 15906349229) (lf 15906349229)) (node (lf 15503777927) (lf 14161477688) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 17181229094) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408787) (lf 13087408174) (lf 1153055660864077932) (lf 14295408787)) (node (lf 7852236851) (lf 954849988058660894) (lf 7852236851) (lf 7852236851)) (node (lf 100949364644899552838074382) (lf 1098994319904112696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 130855843250256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421577519247) (lf 109962102112302) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638710399027) (lf 864791188308672558) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 7010555456314998652936) (lf 729159) (lf 729159)) (node (lf 7852679253) (lf 1153024869706203172) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 7674728333653995716650) (lf 11074084997)) (node (lf 128105521225897) (lf 17046986878) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806208975238779568176) (lf 8855365006862502707272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 6789194534027151147028) (lf 1826975) (lf 1826975))) (node (node (lf 1187973) (lf 3244369) (lf 1153052358436831282) (lf 1187973)) (node (lf 61026049777679) (lf 17046831230) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 950352990869733412) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 104465416306736) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282224791) (lf 878307490654584856) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 140753327874156) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374734) (lf 6936723459416915230756) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1466531) (lf 918841538581725238) (lf 1466531) (lf 1466531)) (node (lf 105015911276715) (lf 1008916274136809518) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 7674728314962298044424) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 9003083054849314373668) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 6936804530807277813808) (lf 10134610055)) (node (lf 1053944578930204834) (lf 819747500822282280) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9445602264933595545776) (lf 8855446074954330406990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 9002857866071852417044) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431687) (lf 3342691) (lf 8707718990081450033212) (lf 113809185431687)) (node (lf 97318390276241) (lf 8264961083723387158552) (lf 97318390276241) (lf 97318390276241)) (node (lf 15772278987) (lf 140751649669156) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 17181327410) (lf 15638012073) (lf 15638012073))) (node (node (lf 828746454143238280) (lf 878307491057238046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 1144006672784932904) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 129751499767816) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 1153014974101405732) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88859811084653856798556166) (lf 1144021520219095098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187757) (lf 9371783759039157452854) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777877) (lf 17181032462) (lf 1777877) (lf 1777877)) (node (lf 1153056760913526968) (lf 8560090982201348735014) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 110510650499207) (lf 3211569) (lf 8560226095687728234544) (lf 110510650499207)) (node (lf 97318390292645) (lf 1179694) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 1004417075643023374) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 127554355527716) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 3219847) (lf 9003074060844199149628) (lf 11879456905)) (node (lf 3959873587) (lf 116558433779736) (lf 3959873587) (lf 3959873587)) (node (lf 14027432133) (lf 1004407182319927344) (lf 14027432133) (lf 14027432133)) (node (lf 62129722466349) (lf 134153036005436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12550660251) (lf 900827139132686376) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 123156577386536) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 6789149491433807593480) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 9002812838871671652388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148527) (lf 105565599039546) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827037) (lf 7231970431693979353102) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 8560226090190170095654) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 8707691958588081111082) (lf 1204363)) (node (lf 101716705222823) (lf 1080987068958376032) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144299327646) (lf 8855365002464456196160) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305037) (lf 6789140490831622602772) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885804043) (lf 3195205) (lf 8560136024794692288562) (lf 2885804043)) (node (lf 26941189349391) (lf 1008918476381487180) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120437257) (lf 14161526846) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 103365502009386) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 109964250185800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094107685) (lf 7084369466302363254814) (lf 4094107685) (lf 4094107685)) (node (lf 131405532717199) (lf 1099000917242314812) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438291535) (lf 130857453863016) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 999903581552459926) (lf 113262784528430) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94902964506261946789871642) (lf 864793387331960878) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 8707655911099364409352) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1613957) (lf 3293455) (lf 1153035865225297962) (lf 1613957)) (node (lf 8560081976655523119240) (lf 864774701003046936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1441187618913452080) (lf 123158724870216) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348696) (lf 6789203541226405904404) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1417349) (lf 3359063) (lf 8707709980683172020280) (lf 1417349)) (node (lf 26941189365801) (lf 7822131139562495524888) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035209) (lf 950357388916310052) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 129754184122416) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 123155906297886) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192781) (lf 81372987424776) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 8781397866791225835556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274378863047984037892) (lf 13087719478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 13690830894) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 8781695088973470040072) (lf 1630359) (lf 1630359)) (node (lf 17249001657) (lf 6936741474914936373286) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 8781478938181588418608) (lf 13356032135)) (node (lf 1417261) (lf 1008898685172187176) (lf 1417261) (lf 1417261)) (node (lf 1153027620096901296) (lf 139651802185806) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 9003074038853966594068) (lf 1990887) (lf 1990887))) (node (node (lf 711647915559436422) (lf 3342697) (lf 7674728343549600366652) (lf 711647915559436422)) (node (lf 132503030833297) (lf 7822257240352062128152) (lf 132503030833297) (lf 132503030833297)) (node (lf 59928820162629) (lf 1044957720237375526) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 114361557975096) (lf 7315742763) (lf 7315742763))) (node (node (lf 972878684850667656) (lf 1080971123556745246) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802505322663) (lf 9371765736944066543656) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556881) (lf 6272631650169745866760) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 7010555471708161441828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005875298439) (lf 1008913531800387648) (lf 127005875298439) (lf 127005875298439)) (node (lf 105565801365676) (lf 7527172402059630149686) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101272217) (lf 8781397854696597929998) (lf 15101272217) (lf 15101272217)) (node (lf 1153055660596461752) (lf 8560118003799113007142) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 92918464454789) (lf 3359031) (lf 8707908134668730171440) (lf 92918464454789)) (node (lf 11611234469) (lf 900822189719748666) (lf 11611234469) (lf 11611234469)) (node (lf 117111747289221) (lf 1004403881905946644) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 17181212708) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256136) (lf 3408255) (lf 8781713133058793504830) (lf 936845489248256136)) (node (lf 133603213631667) (lf 756691601904173086) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832738501) (lf 1062972119417978928) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873069) (lf 127556100358206) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684845205) (lf 13087604776) (lf 12684845205) (lf 12684845205)) (node (lf 3825541145) (lf 7822239236948668891180) (lf 3825541145) (lf 3825541145)) (node (lf 1728659) (lf 8707610875103090622472) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 7674674287159932289060) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705583) (lf 8855364999165921312826) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810587) (lf 91269397528596) (lf 1810587) (lf 1810587)) (node (lf 141304358985919) (lf 6789194546121779052586) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 8707655929791062081578) (lf 90119)) (node (lf 57728185999397) (lf 13691805772) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216607263) (lf 131953878499386) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 103364025614356) (lf 2056403) (lf 2056403))) (node (node (lf 92919001391241) (lf 3391803) (lf 1153052358302613552) (lf 92919001391241)) (node (lf 11879686309) (lf 927847086018904128) (lf 11879686309) (lf 11879686309)) (node (lf 8412670172895966150788) (lf 14966620196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 103365233573926) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 107213658325027) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 92369580261406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806735) (lf 950363986925699122) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 114362363281476) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1810621) (lf 13087637548) (lf 1810621) (lf 1810621)) (node (lf 12416639145) (lf 112161729380396) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 7010528434717234380808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 1153022670682914852) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7674692304856976687146) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 1144037463741677664) (lf 101716705222821) (lf 101716705222821)) (node (lf 1144019321196298398) (lf 131954281152576) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 794719) (lf 1153011674492731412) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3424585) (lf 8707718984583891894322) (lf 11476787339)) (node (lf 61026184060943) (lf 13825605710) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877768) (lf 15839518828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 129753781469226) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893331) (lf 139651064135806) (lf 10268893331) (lf 10268893331)) (node (lf 7852204053) (lf 7527109338470707314718) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 1062965524495695952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 17181802604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 303139) (lf 548910) (lf 303139) (lf 303139)) (node (lf 105016045559979) (lf 927847081589604398) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 8707691939896383438856) (lf 1827033) (lf 1827033)) (node (lf 2089207) (lf 8707908128071660404772) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 6789203556619568693296) (lf 1006706695)) (node (lf 32438747504683) (lf 86871082647582) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197744825) (lf 113263388508236) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1153019371074240532) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 43432789794827) (lf 3473761) (lf 8560145035292481929272) (lf 43432789794827)) (node (lf 62126769446959) (lf 92369177608216) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769480) (lf 1004406082002976804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 103366038880306) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091763) (lf 94569274638376) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595533) (lf 96766150443016) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 6789167521225479897124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224218816401005428890) (lf 15033172014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 93468018163726) (lf 5973385289) (lf 5973385289)) (node (lf 16443580601) (lf 7674638259462424887334) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 8707709976285125509168) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 11543904300) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663171) (lf 139653010145376) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 96768029491236) (lf 1925283) (lf 1925283))) (node (node (lf 927828394254614662) (lf 3408241) (lf 8707800054874742849596) (lf 927828394254614662)) (node (lf 864788446778294416) (lf 7527172385566955733016) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12249124504285802504266) (lf 1062965521945559082) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726059) (lf 17181376568) (lf 15906726059) (lf 15906726059))) (node (node (lf 3959676955) (lf 92369915854888) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 105564391079976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353681) (lf 8560027915313891016712) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 1153018272636338212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1035927981061849222) (lf 13087801408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956091) (lf 116560447045686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 8781442890692871716878) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 7674692302657953431590) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 6936777505910978658346) (lf 1204357)) (node (lf 57727649128457) (lf 13825761358) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 8265042170506912530496) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 127553281785876) (lf 2056347) (lf 2056347))) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 7674674294856513683506) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 1144019868133081152) (lf 15906250925) (lf 15906250925)) (node (lf 13490512007) (lf 14966718512) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 129753513033766) (lf 16443547813) (lf 16443547813))) (node (node (lf 1677893637) (lf 107212988088350) (lf 8781713142954398154832) (lf 1677893637)) (node (lf 7852204083) (lf 837756396002197534) (lf 7852204083) (lf 7852204083)) (node (lf 100948774286038799349235726) (lf 140751649783858) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994217999302828) (lf 17181474884) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10551960982613777399822) (lf 107214866432046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416524441) (lf 131952938975276) (lf 12416524441) (lf 12416524441)) (node (lf 8117540287063797563540) (lf 8707628889501600137224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 8707709969688055742500) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1153024870108856362) (lf 4630683653)) (node (lf 128105521160357) (lf 16107724912) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356228145) (lf 8855355999663247949896) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 9002776801278559600660) (lf 1843423) (lf 1843423))) (node (node (lf 1187979) (lf 3457359) (lf 9002947954557074407474) (lf 1187979)) (node (lf 34637770743823) (lf 15033565280) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455614601) (lf 2097363) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 97868346441776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671546515) (lf 107212584632344) (lf 10671546515) (lf 10671546515)) (node (lf 7852040213) (lf 7600923336363444011038) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 1071984268823871592) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 6494001601647080685604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351843) (lf 878304194132918326) (lf 1351843) (lf 1351843)) (node (lf 103916399648923) (lf 1144019866924613678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 8707709954294892953608) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 8781713118765142343716) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 8707664940288851722288) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 10604380190) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 141300197728433) (lf 131955086458956) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 9002839851673342902292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 3162467) (lf 9003074058645175894072) (lf 87420906365067)) (node (lf 62126769446953) (lf 7084369463003828371480) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893214411) (lf 1062972118612672548) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161))) (node (node (lf 101715094462601) (lf 878301993499017246) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 900812289283047464) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353743) (lf 104462731952136) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 8560054952304818077732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 30239724216359) (lf 12483584058) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 7084387493895012302902) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973286937) (lf 114358739402766) (lf 5973286937) (lf 5973286937)) (node (lf 17248755897) (lf 1153018272770555942) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 9740205152083657170948) (lf 3391789) (lf 8781505959779352690736) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 113259361976366) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681079912863791333380) (lf 950356287525617672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 104464611000356) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 3252619) (lf 8781695117560772362300) (lf 97316511015049)) (node (lf 1080969475564830864) (lf 112160387203096) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 130305886871749) (lf 950362887279837232) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 127555966140476) (lf 16846250155) (lf 16846250155))) (node (node (lf 1532059) (lf 837761900606865448) (lf 1532059) (lf 1532059)) (node (lf 3825655849) (lf 112161460944936) (lf 3825655849) (lf 3825655849)) (node (lf 8855446076609906966672) (lf 6272640657369000624136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 8560090981101837107236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356146207) (lf 7527136375461634375738) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 7010591488410552565774) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 8781505954281794551846) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 6936804527508742930474) (lf 1204359)) (node (lf 101716168335525) (lf 14228414548) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866551) (lf 8855355995265201438784) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 6272631656766815633428) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399558) (lf 3522881) (lf 1153022671622438962) (lf 7379454317793767399558)) (node (lf 8707709976289488486564) (lf 13422952520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486430125394151096454) (lf 14966784056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 96768432144426) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876933) (lf 107214598701110) (lf 10268876933) (lf 10268876933)) (node (lf 3422855189) (lf 1008893184392413214) (lf 3422855189) (lf 3422855189)) (node (lf 114912858267791) (lf 1099000916973879352) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 134154378182736) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 105014032031887) (lf 109964249595950) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399019) (lf 900819985864507438) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 7231916385199915925512) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 8707718976887310499876) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 128105521160329) (lf 17047249022) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441187619047702584) (lf 113263120072776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 8707655917696434176020) (lf 1843297) (lf 1843297))) (node (node (lf 1417361) (lf 3375445) (lf 1153055656971763762) (lf 1417361)) (node (lf 91277957943850287122169894) (lf 6862900447727854010392) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502109321) (lf 1004396186398179364) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960348811304) (lf 107763951239216) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12282159239) (lf 900827138058944536) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930803) (lf 112160789856286) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192783) (lf 140753864646772) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 7674593222366639472676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1351717) (lf 954863187500105782) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 1080973869248479278) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 8707745983091911983112) (lf 2023647) (lf 2023647)) (node (lf 17249001717) (lf 1153052357497307172) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 7674674293757002055728) (lf 11208351879)) (node (lf 1053936882281627786) (lf 837761899331797032) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1153027620231151800) (lf 123159127523406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1153024868632461332) (lf 1876163) (lf 1876163))) (node (node (lf 113810124972175) (lf 3178857) (lf 8781505966376422457404) (lf 113810124972175)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893197963) (lf 140752454975524) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 103366441533496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 972861642219094152) (lf 900827138461597726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 6863008542915004121128) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 134149546344456) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 6567833613938326896676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559227) (lf 7822284278442500816950) (lf 12953559227) (lf 12953559227)) (node (lf 14564368537) (lf 8560027918612425900046) (lf 14564368537) (lf 14564368537)) (node (lf 1153056760913395896) (lf 8781451911086266007590) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 92919001325703) (lf 3277107) (lf 8707800048277673082928) (lf 92919001325703)) (node (lf 11879686315) (lf 139647641436206) (lf 11879686315) (lf 11879686315)) (node (lf 125908377215173) (lf 14161182740) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 129753378816036) (lf 7852630117) (lf 7852630117))) (node (node (lf 14026940553) (lf 3416479) (lf 1153051259596275772) (lf 14026940553)) (node (lf 7717969971) (lf 123155503644696) (lf 7717969971) (lf 7717969971)) (node (lf 14832771277) (lf 1044951123838697520) (lf 14832771277) (lf 14832771277)) (node (lf 13429734148749317144620) (lf 17181409340) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12550627475) (lf 918841537642201128) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 131952670539816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745107) (lf 6936723444023752441864) (lf 1745107) (lf 1745107)) (node (lf 141303419314353) (lf 1153019372147982372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 57727649128487) (lf 13423108168) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148511) (lf 9371810782835944980538) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 1153024868229808142) (lf 1810643) (lf 1810643)) (node (lf 14093884494345342271550) (lf 8781695105466144456742) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1335435) (lf 141303419248833) (lf 9002839863767970807850) (lf 1335435)) (node (lf 97318121824393) (lf 15033172003) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019871287689398) (lf 113262583201856) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843421) (lf 6936714443421567451156) (lf 1843421) (lf 1843421))) (node (node (lf 1171595) (lf 3227973) (lf 8707709977384637136946) (lf 1171595)) (node (lf 61026184060971) (lf 1080976070419546188) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 14966833214) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 104465013653546) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 123158389719136) (lf 1237015) (lf 1237015)) (node (lf 4094107669) (lf 100066161770526) (lf 4094107669) (lf 4094107669)) (node (lf 131405532684431) (lf 140751649865788) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 134155988795496) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 999903581552459918) (lf 123158389325870) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558541550665770) (lf 927843783054671918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 1153018270757289992) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 8560172045895129923620) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 8781713122063677227050) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 918817896531591192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 131954818023496) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348688) (lf 6936777493816350752788) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1679493) (lf 3318163) (lf 8781496956978144444472) (lf 1679493)) (node (lf 35737416622125) (lf 8264852997332330070040) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769540) (lf 1004400584444756004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 130853695766576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10330428896601853558792) (lf 1080971123154092056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 9371954882630858309662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 8707529810309797806088) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 9002758795676143108132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95119098552453) (lf 1144014371850010678) (lf 95119098552453) (lf 95119098552453)) (node (lf 7010609527555859234970) (lf 1008919572671741998) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 9003074032256896827400) (lf 2023575) (lf 2023575)) (node (lf 16577798329) (lf 1153014974235623462) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1153022671488221232) (lf 1122313)) (node (lf 26941055131685) (lf 1080956279210246184) (lf 26941055131685) (lf 26941055131685)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1153051256911921172) (lf 1892547) (lf 1892547))) (node (node (lf 7600770206283894702214) (lf 3178861) (lf 8560172059089269456956) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 102264782405656) (lf 106114751733905) (lf 106114751733905)) (node (lf 59929625468997) (lf 1004399485335765034) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960491) (lf 127555697705016) (lf 7449960491) (lf 7449960491))) (node (node (lf 972878684850651272) (lf 10940039198) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010591510958326464662) (lf 7084387486198430908456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579089) (lf 6493992579054663139336) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 7674638258362913259556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819747502366670982) (lf 1080971125838446656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 6936741461720796839950) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 8707691956389057855526) (lf 2056315) (lf 2056315)))) (node (node (node (lf 110510650499205) (lf 3424567) (lf 8781695110963702595632) (lf 110510650499205)) (node (lf 130303739125925) (lf 12483428410) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 950363984912433172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 93469628776486) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3441023) (lf 1153052359242137662) (lf 10134659219)) (node (lf 837769598262853778) (lf 6715371534432717832222) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15906480325) (lf 1071972721602969648) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 129755123646526) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1548443) (lf 1144021519011135528) (lf 1548443) (lf 1548443)) (node (lf 35737953443865) (lf 100067101294636) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8560118002699601379364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31339370061861) (lf 927853686511222860) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705567) (lf 113262180548666) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 93468420816916) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 6936768498711723900970) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099197104318) (lf 9002803834970951778346) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1144026466477916236) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405495) (lf 9372026955618059157562) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 104463537258516) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3506491) (lf 1153055656837546032) (lf 110511187435657)) (node (lf 130304007577765) (lf 1008911879311720512) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302198343) (lf 14161362986) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 104464745218086) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 13086605347) (lf 9003074065242245660740) (lf 1220629)) (node (lf 4094107699) (lf 9371702681051725103134) (lf 4094107699) (lf 4094107699)) (node (lf 61028197556239) (lf 1004407182454145074) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 127556503011396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 120958896783508) (lf 100066497314862) (lf 120958896783508) (lf 120958896783508)) (node (lf 12416639129) (lf 113261241024556) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 7231889363602151653384) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 7010609514903689986084) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 8560136020396645777450) (lf 1409359877)) (node (lf 97318121808009) (lf 16107044899) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 6494019607249497178132) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3391821) (lf 8781505960878864318514) (lf 13624270987)) (node (lf 34637770743847) (lf 1144027564714475598) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455614661) (lf 15973638254) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 130853293113386) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 4093943829) (lf 7822257243650597011486) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 1062972121565462608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 17181818990) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 319523) (lf 1597486) (lf 319523) (lf 319523)) (node (lf 105016045559963) (lf 954868679756480558) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777863) (lf 7231970428395444469768) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 8781695104366632828964) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 6936777509209513541680) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 819742003264143390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 141300197744817) (lf 116561923440716) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 6936804515414115024916) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 43432789794823) (lf 3490145) (lf 8781505964177399201848) (lf 43432789794823)) (node (lf 35737416605737) (lf 94568200896536) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262142083443753096) (lf 950363985986175012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 104465550524466) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10330573028832560971784) (lf 878296495940796446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107957927) (lf 819747494782418984) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 97865662087176) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 6936741473815424745508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1026913085091496068) (lf 918841538850160698) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9224227823600260169882) (lf 1144037459110920238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 96766553096206) (lf 5973385241) (lf 5973385241)) (node (lf 16443449529) (lf 8560081975002093977638) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9740205152082650513412) (lf 3244331) (lf 9002857881465015205936) (lf 9740205152082650513412)) (node (lf 59927477723179) (lf 100065222246446) (lf 59927477723179) (lf 59927477723179)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 97867541135396) (lf 1990851) (lf 1990851))) (node (node (lf 9731956873) (lf 3457393) (lf 8781587031169715273788) (lf 9731956873)) (node (lf 1080969475564863656) (lf 7822320290746845429784) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12249124504285802504260) (lf 950357389721616432) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846282987) (lf 104466221613116) (lf 16846282987) (lf 16846282987))) (node (node (lf 1302683) (lf 107213658374184) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966728) (lf 8707601867903835865096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 6789203550022498926628) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1384489) (lf 1144019869408149568) (lf 1384489) (lf 1384489)) (node (lf 35738356211759) (lf 123157516910646) (lf 35738356211759) (lf 35738356211759)) (node (lf 761883) (lf 1153018271159943182) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335429) (lf 17249067233) (lf 7010564482205951082538) (lf 1335429)) (node (lf 57728185999369) (lf 13826023502) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117047) (lf 109964048269376) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 129752305074196) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 8707691962986127622194) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 918844284810657864) (lf 12684992677) (lf 12684992677)) (node (lf 15503843527) (lf 14161428530) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 130853024677926) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704458261) (lf 92369916657704) (lf 1153051260938453072) (lf 5704458261)) (node (lf 4094058533) (lf 864777994169073694) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929465358) (lf 140752455090226) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777367054) (lf 105564055535662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864792845495894168) (lf 139649520484396) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 6789194527430081380360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8781496945983028166692) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122437) (lf 3350935) (lf 8707718980185845383210) (lf 1122437)) (node (lf 128104447385737) (lf 1144046257687216240) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738222010417) (lf 112163608428616) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827023) (lf 1153014973027663892) (lf 1827023) (lf 1827023))) (node (node (lf 1417355) (lf 3490127) (lf 1153035865762168882) (lf 1417355)) (node (lf 61026049810447) (lf 1144037460319125600) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147913) (lf 2097375) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 101166881374256) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 11363716799950966112292) (lf 105563719991326) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 62127843434573) (lf 1071986467847127148) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374758) (lf 6567788577942053109796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1368227) (lf 878307492667850806) (lf 1368227) (lf 1368227)) (node (lf 138001394393267) (lf 918844280247222318) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 8781496930589865377800) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9003074047650059616292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 8781451916583824146480) (lf 11208302727)) (node (lf 102815948431499) (lf 1144001176435408926) (lf 102815948431499) (lf 102815948431499)) (node (lf 141300197695665) (lf 139651667968076) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 1153022669609173012) (lf 1892581) (lf 1892581))) (node (node (lf 113809185431691) (lf 3195235) (lf 1153051259327840312) (lf 113809185431691)) (node (lf 11216124826914795126824) (lf 7379517368183718068248) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15772262603) (lf 1098994318561935396) (lf 15772262603) (lf 15772262603)) (node (lf 16175145129) (lf 129754318340146) (lf 16175145129) (lf 16175145129))) (node (node (lf 101715094446217) (lf 878304192522305566) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 1080956277062221864) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573265) (lf 114358336749576) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 8707628904894762926116) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88858040197222780681601030) (lf 13087752250) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094124077) (lf 7379535399074901999670) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 129751902421006) (lf 15101272277) (lf 15101272277)) (node (lf 15638143161) (lf 6936777503711955402790) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 84122371432583) (lf 3359023) (lf 7674728336952530599984) (lf 84122371432583)) (node (lf 59927477723173) (lf 123154966773806) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115941660810297348) (lf 1004399483054063624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 107763145932836) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059465) (lf 3449251) (lf 1153049060572987452) (lf 114908697059465)) (node (lf 8855301943827363070096) (lf 7822347312344609701912) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 13758980293) (lf 1004406082808283184) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 129754989428796) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579283) (lf 878304193193394216) (lf 10671579283) (lf 10671579283)) (node (lf 3825655833) (lf 113260972589096) (lf 3825655833) (lf 3825655833)) (node (lf 8855446076609906933904) (lf 6494001586253917896712) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 8707664933691781955620) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956079) (lf 7600923351756606799930) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 8707691943194918322190) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 1153025969352065062) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335431) (lf 17248952545) (lf 7010591503803715354666) (lf 1335431)) (node (lf 92919941079177) (lf 14228676692) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866527) (lf 112163071557696) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 6493992585651732906004) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7010609522600271380530) (lf 7379454317793767399556)) (node (lf 26941189349415) (lf 1144024266179592264) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 14161510460) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 97867943788586) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295441557) (lf 102265521307706) (lf 14295441557) (lf 14295441557)) (node (lf 7852154917) (lf 1144001175226794014) (lf 7852154917) (lf 7852154917)) (node (lf 131405666967695) (lf 1062965523153518652) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 17181573200) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 105014031999119) (lf 112163272884270) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487979) (lf 1008906378532012078) (lf 33539064487979) (lf 33539064487979)) (node (lf 729111) (lf 7674638242969750470664) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 8781505953182282924068) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1220741) (lf 3326217) (lf 8560226092389193351210) (lf 1220741)) (node (lf 6789194545579406164104) (lf 83572547764248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1441187619047702576) (lf 116561655005256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 9002803822876323872788) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1679505) (lf 3391829) (lf 7010609525898806263864) (lf 1679505)) (node (lf 91277957943850287122137102) (lf 7379409281792660979736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 950356289404665892) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 114361021104176) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 6715326495144419672198) (lf 918841536568459288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 113260301500446) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 140753864745076) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 8560036937906308562980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3020234789) (lf 1008913531129298998) (lf 3020234789) (lf 3020234789)) (node (lf 138001528610987) (lf 13422362670) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 8707800026287440527368) (lf 1826967) (lf 1826967)) (node (lf 16577896633) (lf 1153055656032239652) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8560118009296671146032) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 900812294115098664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1153027620231151792) (lf 9371954909019137376334) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1153025968144105492) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955787) (lf 3211625) (lf 9002866895261339729980) (lf 113810124955787)) (node (lf 106114751766673) (lf 7379535382582227583000) (lf 106114751766673) (lf 106114751766673)) (node (lf 8634004080183119200394) (lf 1004399485067329574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 104465953177656) (lf 1925227) (lf 1925227))) (node (node (lf 972878684850667668) (lf 918841536971112478) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841255) (lf 7084369471799921393704) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 17180983304) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107241) (lf 6789194542823244169252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100616656707719) (lf 918841539252813888) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685107373) (lf 105565330604086) (lf 12685107373) (lf 12685107373)) (node (lf 15101272265) (lf 8781388847497343172622) (lf 15101272265) (lf 15101272265)) (node (lf 1108019664322756792) (lf 1153019372282200102) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 110511187370119) (lf 3391797) (lf 8781587024572645507120) (lf 110511187370119)) (node (lf 130304007577771) (lf 12214992950) (lf 130304007577771) (lf 130304007577771)) (node (lf 117111478853765) (lf 14966489108) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 130852890460196) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027202705) (lf 3359103) (lf 1153052359107919932) (lf 14027202705)) (node (lf 92487031319406406267060242) (lf 131951596797976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15906513101) (lf 1044957720908464176) (lf 15906513101) (lf 15906513101)) (node (lf 110016382146554406048989228) (lf 107764890763326) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 12550627467) (lf 12550627467)) (node (lf 4362543145) (lf 139649252048936) (lf 4362543145) (lf 4362543145)) (node (lf 1728707) (lf 7010510420318724866056) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 6936804524210208047140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705591) (lf 109963645616186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 8781505941087655018510) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 1153052357631524902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597579) (lf 1157564758318907584) (lf 1153022671085568042) (lf 1597579)) (node (lf 128104984289447) (lf 15033720928) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751548574) (lf 9371873836529263165504) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832804045) (lf 7674584206371291693076) (lf 14832804045) (lf 14832804045))) (node (node (lf 1269899) (lf 3293509) (lf 8781496953679609561138) (lf 1269899)) (node (lf 34637904994343) (lf 13691387980) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874249) (lf 14161674320) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 107763548586026) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080579607) (lf 131954482741360) (lf 2080579607) (lf 2080579607)) (node (lf 7852236857) (lf 9371765731446508404766) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 140752455172156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 17181769832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 999903581552427150) (lf 131954482479150) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124558541550665754) (lf 1080966172666970158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 8560090965708674318344) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 8560226089090658467876) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 9003074050948594499626) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 1008889889079164952) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691421873) (lf 139651399532616) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 7674647256766074994708) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1679533) (lf 3375457) (lf 9002857885863061717048) (lf 1679533)) (node (lf 62125695688749) (lf 86871619387416) (lf 62125695688749) (lf 62125695688749)) (node (lf 7969930299079227113608) (lf 950360687451242532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 134152230699056) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 10939990040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407855654) (lf 131951999451166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396716465226540220488) (lf 90169080578056) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946225) (lf 1153012775078117412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125905692598437) (lf 1144021519950659638) (lf 125905692598437) (lf 125905692598437)) (node (lf 9224227824150620029098) (lf 1080977167783411758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 81373390077966) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985321) (lf 6567833615037838524454) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 22541666164743) (lf 3326247) (lf 7010609521500759752752) (lf 22541666164743)) (node (lf 33538393350187) (lf 11275468840) (lf 33538393350187) (lf 33538393350187)) (node (lf 565315) (lf 131955623329876) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1153055654958497812) (lf 1892515) (lf 1892515))) (node (node (lf 927820697673220230) (lf 3342701) (lf 8781532987974186729532) (lf 927820697673220230)) (node (lf 132504104607913) (lf 7600923333064909127704) (lf 132504104607913) (lf 132504104607913)) (node (lf 100344827939109294114947140) (lf 1004403883382341674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 102265856147496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353737) (lf 6567779555349635563528) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1035927981128999074) (lf 12885426211) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 7010528438015769264142) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 8781478932684030279718) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 92919001325701) (lf 3506487) (lf 8781713125362212110384) (lf 92919001325701)) (node (lf 12684992683) (lf 1144016569598197818) (lf 12684992683) (lf 12684992683)) (node (lf 7822338331541218279556) (lf 1099000914557960212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 96768163708966) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3473791) (lf 1153055657777070142) (lf 12013707411)) (node (lf 1089973376620322978) (lf 6862945487022662680606) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15906611405) (lf 1098994319367241776) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 130854635290686) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1548437) (lf 11543085091) (lf 1548437) (lf 1548437)) (node (lf 106115288719513) (lf 102266124582956) (lf 106115288719513) (lf 106115288719513)) (node (lf 64327135043605) (lf 1153012773199069192) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 8707691955289546227748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786647049) (lf 1008918479804039244) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638307647519) (lf 9371873833230728282170) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 96766955749396) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 7010555475006696325162) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p30038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f4463c4092245211e445889311f2232442388c72476062a902d205023e232c0c5884f912e213a932ced51de60c8c73552638c36156c3215261868221f6477887ca4bf230c92ec8ef1085496e3d387a30cd5496630e858ea3cf23e48f3524d8fbe4934895920aa3b347640c552579116224c47c88c9108e231c0c585e70c7548061f59201242d47568ea88f6a4ab18c420888050c1a066a917d22f108d494e3f187e10cd51e3e2bc87e10f1d49464269221086d493e31887e5082e202a2c7c5750b1d162e239858aa49b048c8f9524b8cfa1c12924ced7085e3aca923c5750b15491646488c6a48703fc17e5133a2660502920c11f23e5025e24685be812b02540048096a47f1f941ed51e18d86478291ec373087148ee2cb863aa4730b1421c523785e6425a91ac7210e4a19aa919c5e102ad48c61b78340a45718a4915522f91f222fa8f3c62923cd48b6319840d0266066a915c63b117e23e48f3c84711ee479a8efc5e123bd455e0989156a45305c40668198a44f18740c351e98b8e15cc8f44881912e2202912d11f086a488e46392219192224a90fc5dd0d9a1f628f8c62d0bb247c290ec8bf243723e447b52198d9a1e1290bc6290f420fac3f85215820e061a909c1730c66448c1e0812d02660c02908c8bf223d483e08b8186a41b051418e813ea41718a43d084030fe1482620981332245481e1c787d8a40b172c31d52038fe2480647b88f923ff222c21a51fd822a044401251fb826644728fcc62d23ef187432251f5891213128f5c5c70ae6184c8f551f38c560f8c0b2818aa3d7043c8f551f18c3a206c32248a391ea228a8f7c5e10716478a8f6c5730b8647ae2c286b7223d47a62c28141116f22dc47a8840a3cf062c2cf87f0a3cb1f943d286311022102c40251e3824e055a8f0c7a50c621ae433587e30e42200a8efc12b02ad47762ba87970dd219aa8edc8c91099476621a91d7908e475647c888aa3a7049c891515f8c5a457a8e8c5d30fa9473e2e886210b19473630f84730b19472e0509162a3931bac39751c78fca451e3d888048d4b06bc3529146a36b06bc8e383550b7e1a948da51c7835e077c88ac7a72229040e330866502060c0a422c8c91089471637280a10502095a8e1c6850e154706054860ea37f198438251bd8bc21e943eb48df8366237a8ddc0db00a616fa8dcc6990e5d46de04d82a9049546d602d81e0a367029412a51b183661e2418051af83661e34180489f917a227a8d6c85910a146ae221821b05cd46a627884ff0c1d469e277860ea34b09d40508250a347110c17646f58e761bd28d0c48d0049467e22f857f08dd46760d980150601466e2e885bea33319fc36a514780b6078a88ac6a50b7d1f6e01f91468fa71f4c2d487da91bb1b7c382417782ee05d401248cd8d0645f2412c867104a364a410c821000d208e41180068cf71bb4307448588c213f4242447188be19ec2bf847089f306b488a44ed89f213b430746f58db21a4c37a41c7835a071a37ac6f50c9a237447888cc838f1a0c0e35197835a071a8cac4610909464e02d85bea3231a6436a41c1835a00e414781c0a31f01540f0518d83ba077c009865904b1462e34681c3835a070a8b0c1ad22c1237e07f916e905f20bc46f485991e2216242ec1ad00821a3c0e34825904a2172469c64d105e234a28ec46300ae1474350849484931b6c12451898e06461e37086e30c1d46160c1860e83b719ac01281db0cd600943d9813506c9460e42d886591e621928bbc213035a460c0e2864f0ca245da8c1c0090016078432c8254a3031b9412a48758ee21c120e4c1ad00160722414c82910e945fe0b683c0a2fb06b40e4517b88c201043478480a2f306b434181c290c723c4431517783c2004c12a51758b560d928b9c5d122e318842c7489d91da22728b7c789060545b6112916b835a07028b4c1ad00821a3c0e251678dde02ac12b5165814a458e3758254a2c30bf417f800d0ca607228afc6190b9e190a386c2930e131c24328870c9b2706a402482a903a5038e47c884681c3038400980e29b0b06cc0b4816d060535de023869503a535b66bb8d6d1b020a7c6c24d779b2635dc14c8d6e9b270a9c14b8d92a2bb02ac307515b814e183a8acc62d0bae1584321515781a245328aac77905d9454e31685750b9e16fa8a8c1f503d235928a7c62d0bb2205c322514d82ce066289dc62f227512ce25984a90b7d452e3768254a2930f143f3c7e90fce19aa263c1710049130626385a70981451e23085890d1612128a2c1ad0d1e0722374c6e90dce183a8a1c5df02b105ae0b4816b004945062ef815a8d6f230435ac8f5116d192e35b864b0d6944fe26584e0915f39bc1128eb4906320c445745998b3e16643f8513d8c5e122426685410a4144ee2448524a27318b42a9861b0c8144de3f2878d060544d66b78d8f03f2366239ac6eb04b11cce39a86590e6544ce42388f9107d44c61c3912f8bc2056a896c7f1225721344648900877f094412a816d0dda0576377860e82a705742d58152877b0efc30683bca2531a4c36e871ea24f04b40b781a0a24b02dc05a8706a24705cc0cd51218242043c0a1433185e60f2c198511f8c4a170c309863aa23b059c0cd511b8246062a88cc5cb0c6d027e04f80a30c1d445e3328651222b00f40e441bb81fe0c020d2c1a50375) (ReplayFast.packedGroup 6 0x160635b8580a6071ad4460863a917349d428548a988d2160c26f88a911714c060e5823aa5f7455c07580ad01664bea97fc51124ea1fca97ec5830d6a230431c48eb906223aa97dd14d25f304b401252f7833205cc20e52f58b960bda979c5ab22994bc607f8ecaa5df1a2c24052ed899a147a975c7150a214ba62ec92e78c3a190a972c7df07ea44b2966c4cb0a194b1609681048c9b20ac32652b9823e4b32958c0e3117e0bda94ec4cb0a15499e01f8480a4af1c4c20087f4916f22dc2c151ed8e22142a8f0c6d309814776340847ca36f1ea43eb518d891212f28a8c3752589451601880350b19448609a8d7780a216fa47cc479248d190630c864091eb04bc01248f38f2a4772312c62524ad211e3128846877f06c41df48f18bbe4ac2477c7a1253923b640691e091d3184c8f648e180724512198c36b0661236e2e3912091a30cac95c48cf8c5e499a3f8c1b1231918fe0d391b68c5707cc8a8458583f635da124c1a904910636315818c839f069c0e742f78c4a18fa0d5c1ab05ed074e0d381d283a3069c0e8424b8352092a123c1a9048d09360d4824c88db117c236446f88be11ba286c6270a1915ce2b985848b0315cc2c0463d8c4a18f2314c6290fe106463158190831f18ac0c747f38c521fca3f7c6290fdd1fde31487f68a27189c28945118c4e1442285c6270a15143e313850e906723b4419482d91e620b2411c8f31045226e479889a90a723cc42948a991d222a2430c8ef10c1229e47a88a690ef23d443b486d91ea21b2441c8f9110521be47c886e9113222447048bd9112236a450c889114120ee45e883a906b22f441a482191e22082326c8d10c9920b6467864c800f20b40034827904e001a971c69503ab069c0ea46378c4a18da970c123031718ac0c552df8b9618e63128638a5bb0ecc129866104a24b6e00d83028b17174430f858aa5b3059c96bc12703351fd631487f4a4c718b493152a18bc24a82953c5df254d477e1c391dea48706cc92151d38c66474a8e7c575239d11c60168470a36706c48d9518f835e463a8e5c1b12395455e3199156a29b18cc8a6516f836645ba8a5c1b1229544de0d991368e6b06c439a447d88c211f2241c461090504162bd8104838b06b40e241e3835e078a0f2c1af03c909460d882508c8f18b432346458c5a1912321c62d0c851906316864083c306bc0f041df835e077a0eec1af03b916462ba85908b1b15d42c644d788ca135a23fc46108fd120623084808a4318bc29046498c5a192224ac463092909660d8825884a706c412942578362095a12ac1b104a9148e31785228a3f18bc28f45258c5e1492293c62f0a4d202e318880a900718c440148078c62201a181c1b306050c160d98304860306cc18042fd83660bf217fc1b305fd06ee0d981baa26304ac898419f8c66067a0ccc6330331066e319819a833b18cc0ce48058c622012404c63110114ad62eb92b486bf104c1af51c5836247128b3c1b122cd45de1399176a273175c89c51278c66449a96ac0b3015a4b4e01291fd024a0552939c61d0c5a49ca968c5dd0d9a1f5a0d0c63303414b3e1ee911d8c664472966c10f02814b2e3199157015a039c012812d22994b26244854b09894b1e00a811aa58b048488cc5cb0c4a051492f9118a5871b343e851fb8c6210648fd52c1805e023295fc621030e046408992bd815a009295dc62f091216fa95cc325065a3dda914c63324514ade25785bea56b18b430d85530c85228e31685dd102e157c32440d1890e44fc25188a3114d033606680d100494ace09391228c77189431d52b18ac6021c0aa85bb09894abe315811f0315129629884a4a55b475421952ab911610da452c8ef11494aa692f813ca44317340a24843908623bc4478434909b21349108430a54f049c043815491ef23e431488f70fe14a963ef862907ee1e843f8522ba4564a8e2cb859522594a863d483870fb1451e3198419228d160e2b98582a53f4a6c21d52818c564a02252c487094948163d287d49057001c45e882aa38f18ac90251638362458a8c0c11f0281446e3158403223535f631891c69ad336ec6b481ef1af922ae47c88aa828f06c48c0413d828e165c09e529d88024a326b6c0631ad91e3e3e8878f23c14a6e0a09299a4ba223a2c5c5750b1547362ba91cca52f232c44a843a91cf23a447352958b564a4e2de87d4a2cb1ec48b2924ea5230b041f78438a51f21ec45f51359f8e083c89a528d839a0d0a945c8ff10e323a443851d98c564762944c3e3023e4a1e21a91d723e545963f2841502e645941af512d8c5244b2901c62924050d7e319813302e606821aec35d0b7a0d7a896d12d03154a1608b812b0baa055a941c5f90bf60f02904c6332411471e20a91c6a503062c8eb8438a4ff475421b527d810e450293dc07900de0092907c63302ce06648ab80cd01de47f40aa51738aea45ca442c8f5110921ee47c887a9177188490745a191f222ec2d052798f561ebc33551718aea45c293bc5f12415225e1878e68912b225c44a5215911620fc21a81410792485293ac8ff115b23a445652738aca191a8b2d1650785448e3198417224549c620383d508a149be0b3922c8c6f172429e8636a4db035489e526b813e0092934c06f015a47f28fbc62d0bb247da933c5510a4948ee3d487d4918f18cc46348c98b6a)) (q (ReplayFast.packedGroup 6 0x41346ae4f4d9e9a409c7c5825d20c53d367e9825f04d23d327e9cf5f04c6400a6cfc7290ad21e126b8cd9f040e07bc6b84d9f9fa607b46cf545d8062024aa2dce671d0207bc766545981d203dc290545794164eb44f9853b13d54eb629e85371401282e50d89f10a66282a828c5c327593d8e01c916a9c73414482e830d06160c248438e39279e3d927a8cf511f5e09847b15455862e397aa29c3991d5551461848e7aa89f1bac129544d84ca383a826c1fb1e594126113916a9fa33f44824904d04ba3dba824c26104ca3d527e8d0111ff209ac7a14fbf9fa20a641538fbe9fa3412414b8fd0a897512ca268f73064a3862a26c3230642390aa25d0931c760cb47b354498d12070a520c6190b9e191251eca410a7628f2a23c50f288b178c31c5443900e20243d79252a883185431c543f8c2a14ec31c543d81b2035c012543b835e06b411d5439807a01042c654378cba198c39854358c42491aa19c7290aa21e0a9cdd39b0c7550c631081869a37346c460542f8c424f5a836c71320d950b62f6850aa8570bfc3c6878b100950a62fc85fb0785509e24485170989509688a81e4a84716ec09885212843135401251cd8ba24732a0fc6e309ad50762e884c48f03095437586e50f01506e14d82a51d4d3a3e1508e8ea833204c20884569173100445c5417806e00ec2c648b98e3a121c26588b90fed03369f880cca6630f0c99883bca57f05ac95f40cd819a131e9f8819f033a04c42635415a4f22022a09c621223a4fc40b385ab026206742c6809d00760092a08c07b00e200929e2c0392789503e04e80dea81b238411d540b8b9618eaa04c3d508ad501e06a80fb259702cc9655405811203ea42bc8bd10ad500e0b38623030d500629a88f6a7ff1f7c47b53fd82e606729fdc5ab0b76130a9c7d38f25c1034e24880d30a414fe61358f48a7ef19cc0d291ad03a542661e79098a7a702249e953d5a7ee4f5418a83111cd54fde7008ec5064e399a9fad22f25bd4c0e3099302a57b02cc95e52c582de4b129f9c12d118d4fc6096911ca7df059c0c353ed95aa0bcc56e53eb8d624fa6033883511b123263f288c910094f9e28b856ca7cb132c28753e38e221fd297cc13125f147b629c84cb090e47b240ac815265219142d485ab24a94ca62fd85f908224ca49f0c4111009191e30d8646a7bf017425f53dd82d2135c30753db82d20bf29ecc169030d4f5e0b683d5030d4f56702830f1bf144ce091913325c14f4e368856309814f4612e826b04d240a2832c26304ca4192963c009258d4f3e01e93cd8d1a45f29e5c00b0036046a9d5d3ab02814f2608f9133255d4f1e2a48782a43b179431d469d8fea487431c469b8d3a1a6c2df45738c2615ca68dc8a709c9342e13182692011340e6818d1a91ef23dc31c4d039a060c4c68553c58d120a448be53c3861e39ea9e0c1210281346e7798d1b1da14efe07f811aa77b11a42c153bb8f1606ea9dcc78903754ede1e0914b07794ed600582549a370c3c73c4d0b8652399a681cec5062e39aa65eccbd1a36331418b8d02997b4ed4685832919794ed6189830f19a10a061408146a767335468f830f1a1d4ec601b811a9103220448146478ab2191a439c845028121964328872a75f0fa409191cf8c4a10d2417c08b070604ac8a0447788ee04648e746f7905e1bda47bc8f7117d4eb69179392a7574974461911ea753177436684bca74f002c047523b870248ea454c5c511514e9638987f4a7470294012520d827e48340a2830b073d4e86087939f86de05029cec0a104a94e6e93b88bea733006c00680c0a72f119430753959032487a9c9c6130c714e46394851ea71f48bc88f538da2561fd234cc69924a54e2e1c0880510124dec3ec87e30fc24e2634c867f0cd54c661fd9318a70f494c40153858dde02ac12a538390fe21f48ed911b91fa446a915c16507fa1f7c91553818d124dfe01c917ca6fb1a1436f866aa6f7204490253798fca0f029bbc6cf0fa54dd6343848082e305c406b8198a6e712542df52e582464b9223ec68b08f94dc6922863aa6df1f94405536d8256056a9b5c4890a3d4da6922863ca6cf01d4094934aa6cb021c0a953638b5216f40aa5361807611fa9afc5bd02ad4d76243929ca6b71784367838d0fb14d6630985c30a6e11a497e5303a60615ca9abc62302d6061a9aac80d0f4a1f629a9c38d26a302140a9534f824e48a48ab91fca69b1e9440146cb8d9619aa9a5c5e1071a05629a4c68f23294d1e093914ca68b16f40ad5343915a23129a0c12702b54cfe296929ca67b0fd40b292e0a5a704a4969520f824e483a99dc04f04714ce620c819aa66f15d4307858d007613bc9895335915a23fc3fa414382420dbc0a1533380761202998c78d03754cbe30e914ea65b03648a6532b813a0302994c5bd03354c9e09987b108320d82992c1d90f661a9a991c7a90fb14b960b292e4a643012c047531f882e4c763f28804a63722b4425409780a6025a8f4c10f23d14c6638987f2a62f17b43f753158be218a2989c09f01814c4623b84bea4ef038c90d911ba4ee446a320c5cf0c814c3e33584d30e46147a986c17303414c2e05291628a371ba428d84d6a61302c40125307890e1432416c6af105a235a982c6850e09133e267860ea2b3176440b864891eb18748ac4135826a23d235bc5d924c5) (ReplayFast.packedGroup 6 0x221c44291db11f65392a10d25103191496292852309225082403c81308a51ebe3d787ab24a648d4403519b8aea466a285c531090e142a28dc0a70a3551860b981989c93132c72453518aee118c2f087a50b7d4926924842908563aba6ddd03920ea097c872423788c23efc333865d0caa1e642f0823728c24d949a88dbb02ae1b542de87d6846f0f5411b94fb85c643ce40c845a846f0f5405b823708c23efc0088655232e199c3cc86630e0602d4a7e94fb21e60c7c1948f7ea1e742ec87983231f1908de32a80110cba006404282dd2262079411b80b522f953f64c28a050de628b2a7dd0cd1f5e0c6c8794dbb8bc220646dd54f985e6512aa30c4611f7e47c405b9460a9ef021436a5461a6f6041c50b8a23146a53c4502861326b227dca6c8d590a9628b4a308a0ea9df174ca1a5461899651827dfc6211f7d4a4e2e78619248d3cee232866308c619742a794ee9b774a4c9194d699b7635a40fd82071e7553d61c587a5102251f2a79c7eb0c1d4dee1c585e126f553c63ef89cea2174424839873f221553be397851ea9db512c72683091c4553ae3978526a8ff089c0e251258cc619548924ff58e2a1c444d44dbb9b763fd40f68fa69ab3158ca6c462b9ab251fc3158f3703fe35e2a74c30f1ae1539e23084630bbe130aa72c16529c70ff4a70c62929bf167c0c554dd85be116a1dac3b50c1d536e82c901b04d63fea82cc25d04ca41627f8d003052927f63d88ff093db27f4296853713d927f64fe853113d53efe2ea8fbe9a37185429684cb1a364e4aa6cc46108c6021c2ef84bea99315442328463272151fe6ac8d991ebe07b47e353a988c2118c9d4546d845245e28e3c5d3217b18842c650918ba61632828c5e10aee118c3d48ff1825616fa7c0c38b24653dc6828818a9a67380418b8df89a3f479420783049a33346468f8f81061e42f268fc309060e3e3a68ccf7121220c6c84f4cfba2fa0b448cb49d993ae11a44ec4a19941227ec2348a18819f033c26a852099ef20349a64cefa8da1c0c370880299c341bc7f881f303d236cca5c8f9a99bb15248c64cdb8c3216321cec58909050e6e1ce85f107351b2e36086ca998b1874a3f4cb98bca17c48e34cb59972331467082691969331612f8cc4997333bc65c826319b9333600480130181332668c8cc904d209bc67d4cc9997209b46664b0196ce2c042018b56890b00ec34384849347268c4d3866a99632e3c38e8b8698e334cc68f826f19a931ae64c8ca504de32122c2c1b303620f12140c0a10501069e0d3858498d331ac6588cc903f631a2635ccdb18d607bc6384cdb83da081c66d4c6f99ee31ba1e0c6010bfe18c431994c90781535e42b86aea9ab189421c4cc584ba331268ccd1919de09ac66254d38c2a48aaa68c65103895336a668c84a99f028412854cd991a09746445297a52e447aa65cc85194a09ac64654c9869a108aa63c69f03bd53168d681cea987059495754c18d9e207aa5cc683045e526601981c490ab20d442a4cf799ee31c40ff8cc899ef0804a5c4c6f997231bc1038cf699d752645984cd987fa2f3266bccd919d632e40f58cd699b3530465881fd19b153060f881e9198152fe02781e2a97b1b6c12554bb8c665254a5d840507f62c82a5dc6310c662cc41fc8bf4a973083463454b78e222f02a5ac6a303bd52be02a81dca92b5254a5754b3880a2fd2a58c3f108062e4aa57c6310c6652bc5d183f1161952be318863307c60f9458b54ad80620242a55c04f03c152a602781dca94f013ca52c69f03c1019e022806695fb2bf458383ff16b52bf6202840115f94b963d092e4a947125c2b354a187e20fac1f28b18885f3264646842f19292d76318863316ba18c431994a116020ff45b354a18c6218cc1f183e5160d527e20183f716415276318863317362c3c1fe8baca93710841b05489808e5222a4cc3f517e9525e35181e0a92b18c431983ef07da0f845955493808e0752a48c6930d61523e02482b3291152360278024a9172d245a983fd15f52d765ae8aff07e22d82a44c69703a5521e3b187328e6b029439a53938b864e4a5b4c4db16d152163589483917a217aa40c6a3231d51fe2ed8644a8fb17843ec547b863a0c847c8433f87460d5c17f433d867e167c19e547984ba51de01481a4a8eb1a2413e870a84ef1b9413b91b29c7751d471d83271ecd51d6188830f1c3551c62ed92629ef71c743f94e49890e14c42864c438e2a14d42874c33a8e239247bd8315211930b66198c2d0a62310aa39c32106163d52a38d4711c7e0c847b5547186120c2c70f546fa8de0c841858f6ea8df3dfc18a908e985314ec6144c2b8a5e14cc6154c298a6a14f46144c338a5a14dc619546d8dbe1c0aa35ce131cf60c8477244af8b7612bc0aa54698cfa1a143e854678b9214c431c54658b920bda37ac66d0de94c663ef9318a45f164c2ce8639245e062aa31c133081a067aa30c5350e22517c3f785950b3618e49a1850aa8bf23fc48088ad248a142c2c98638a09b1c448f687a12669403e08b86210baa16342c7868b016602dc0568481010e4b4c0aa5003814209627fcc0350d0212dc2404f1b9e423af43a48f1a9f7f045c2c64fb991ce231214fc1b1035e06cc7df900f1f720a7c7fc4fd385c6115a6b7c2a7131535666b7820103ea08346ac4d6f9fa6081c0f78d6e9fa7))) (q (q (ReplayFast.packedGroup 6 0xbe4082526b8b6204a49354ba98e3a2ea2b1dc48f0b7d4cd638893352539559e30a9566ac73045c0a955458a7655129a2c5a926891ebe3d78804ac6f05b42c2563584ca3a6ab19d16b10ba04642c856319cf607a4749439d807e0e72b17c53d05ed2dee1e88b7aac5b1a3c241562ba79246042f3925eac53222442f56278b1a4bbc2c75625890e519445f88ab267d588e9b8889295b700f48b54ad995b62b62b10cd571cf607b4749561f82460fa40c7561da446447ab0dc1b3035e0d9aafcc3e92bf12f4e1f88bd29f733ee43a9561983e65222214c429085a3ac2a02c2e12809585e9248ee6ac2b06cc0d883bcac2700f4aab561187da48e2946c12307fe4a32b07c6870d0a491ab06c1b71cd14f9629680c927c9582e3328704a5d7121c9755531a34254c2b04c04b0049581e2ef85570989581653982c51561580e15e8a72ac031bcc75d528187d2048c94055ff858a0b345a855fda56a30faa68c039014209eca688254abf70af456555f987da2e4223cc4790b2157de94c843aabeb027c26b55f380aa036a928d25103154d76295935cabe311cc7df55ef8796300aaf6c5ad0c1d12fe23985d1234201cc25f55eb908e57a2a85c61b0a86542c97655e9858a10daaf3c5430c85579611581c0abc702fc1ed55e18c1e1ba426b55df816a0f6aaeecec11aae07fc73d48319062224a966c52d259933662018cd8aa7354e430755db84f6557aaecc25b2625575e3d8841526dd57567df8461201d574e20d8804aba312242a5951aa28704ac0458383228542061659080ab9f0f24091920aaa731f94a9c83c32b9b1bbc26b55cb87ae061aae4c32b1dc53496692860eab8f1bcc53252598b9e49628d0c4632341571616583d10875570e01d84be975b0ffc5d655c18b9e505cac855bf85d63aeaadec3f9175956ee12e8f92a2bb45741df552987e254a2adcc0ad016604d2adbc0b5239556d624986a6aa530fb45e348798a5e0324a94487390e621e2ad9c0392aad38ee71d8f7721120c5472355b1a22a078aa79c6670cc61194a7955af88ca13548fe54eb8cba118c331846529d556b6a55815aab570274ad355a9850a4122ad3c04b01b556961b2835d0f5a0c0a640ccd519020c5468755a387120b4422d534980824d22ad0c75b10052b6e2348adaab3f00f48cb559da706100c1a0559b813a036aaccc6510ca61faaacbc0ff060556560ee81df2b27016488a55918b9e49649778cdaab1f078402c8360ab1b05e4307558b88863c0aac4c0ab04b1561e1348fb08bc70c3c7c144e787b21c22271c4e30bc6139aac2d50d09ad560e0b687e5078556061ec87091e4555fe3c387eaaafb012c046557b9dbe383c09d8d52aaf30a1c3845577a17e0c9c7c155758cb60782ab9d42927ad55c613a955ea8df51bc7258e2106123902ab7c7b1101155b61468708aad7169430755698d0a1a1c2c85567899614b438e9565a8be1fd2ab1c52d28815586344917ca267100c899555f81420302aaec2e310261162aadc24f078555663279196aaaf1a348cb4aa181922a8288dc84922355556816900904d23d4aaa9c4910a4d5546310860eaa9f0b8c228519b8c5e12248cd554d884a114299dd33b0481552e1fc94c2aa930c9c73d4807881e201aaa3c6fb0cd545d62d49174a6774cec0474d9f9b3e1df2953d34f254d55162968c1a81fb059c07e911caa8703548a640fd833a027407e552f8c2a14dca9755418912033aa9fc02f08a20d94079821d2a7b013c04845818a6e11a42c08638aa77148c29384890ae154e631887e522ba0f0aa9bd51525a954d629b8a92aa1f1754a875533891a546a1d0c3cf048a0e82a98c073098954be24e84e68c5332e4314552d8c2a502a92fd25f281554ae1668a5ea9770b2c21c4bd387d20f8c5e954a1a94252ec59555298e2a4f92a93c0090016036a8fac5d70a8e47d298dd31b0a194ec61e59288a4170fc48ec85f1240544ce0908141226620fc2f8921b241542960898119004942763798c04a00b4ec40c34d2f9ec241948024d2b99f234ac3a18d2ea05340a481790a5072e434a814d09d20520e4c808509d87320e5484e53dd88c615dc2df52d3803615ec9ee50818de61d4281fcfbf0baa4bbca8750078b564b4a7a8cf51200e09ac12e903ea00f42041329006aa4b049408255238b4616c40ab535f8b524d7aa90c1b3035e0d8aa8fc5af0af254761818362a9770f8ca5d551b898a12fc3409194aa2718842ea9512a15f012c0178090a07740ec857839721d101b629d852f154101ae47d8885073d0006035800100d9546609580850706056a4a5c94b129a0092a8bc95d12be0092a8ac12900ee0552a89cfbf2a1e1a2ca0b8480aa23176c30e80f50c85543e08b9170aa1b175c2a38642aa17169c32155098e2214bc3a854058ac65012a83c54f0c86169c2d585212a0b182c0cc53bd8c2e4ef207ec13101fa0092a5dc3df07ca2c7a28dc5f70a35527e1f5949ea9631014a58549da9765272616cc29185930ae29a8c2aa4af1e8492b54758dca51d2a3cc1ff28f151ee192947a895f169c25748c9882e2322832c25d20c9236e1b788daa6a318c49a8439d8d160e72824c0332091540e0528250a67304cc99c51a583624692a80c78b0cc2196c398878d10154bf62e1861325f953fe09388c699b7173c66d542d8e2250b43f954e5873e) (ReplayFast.packedGroup 6 0x1bf43355145a28a589a412c619228a5642214d617249210a476a463f904a18fab81c7a510115c06ab485910b1e13f42e89332adff1ffc39955c9ab92381477983251da95726ae48e03063e3842ae4c31d2b915bf626d849b08d914fe39e853e855b370473682ad1cc514fe282853eadf70c5418c8e78a5ef327464d85bea36b3e44773839307323a6a850c35323693e461c983971d393dce35281e300b216fa747d2f708450a961528ebd1d1e3742152cf73054a0acc73f4f739b8e0a8c6e14e439ee64284b7d8329061e390a7b9d6fd1ee63e4418c8f689ee70c441958f72adfb386470e83131c455bee8508e3d062e394a850c32d064e0c5485048698026002c046483b819620ec434486b90be21ac125c1d3000a092ab7ccef51e0610fc76041a18c1a06829e0c37327815bde0648123031d5bd63949279270d12fe2ab8477239a02c408984bf21495bce201904cadbb012ca075507914e5b720b7c16f03314c6e2a79506a45f03241f6818d245e4c6aa17c117285d56763d0959ca8a73c0ca298ed2ade30d1417e56efadde0c8418a9094addf393c1848e44addb07b40ff8fccadd7384c18a8ed2add35ba4b758e2506223dd2b75c327061e3912b74cf931caa0c5485156e79b62127487056e58d164ccab71c4d30a4d29a653882cd14d14cd600a801b01bd14be2979334ad8b0bf4921810102a95b0642e91970d06130a123d6c12d890746123918303a15b869229392adbf1e2417f56dd88d21382b6dcebd0ffe3b02b6cc1272452066407d816f24f506460b2812307ea0642b3cc66d0d2a127c3a386b0ab4f19c40d3846d1136216aa9cce6b04ba3a6a85fc7e50c6254e2849c0e7013a023401295a702de5492376c6ed04ad178e2f18f7321420c6c84945e38bc63e4418490be8bc70c1c2f1509985e64262b2fc15302b604542d885b70252597a67dc1ad2cf233eab6bc63302ce4e5a686d6731a19143e455921b0a1d5b561bf9284a717103c3d888110ba64e2ab69d2d927de10f48f142b7839a0adab68c5d90c915b3e28f85230922036ab66c5e10fa95b2e8488798ad9300cc0e342a181260e3c3d487cd2241012602482a103a55b1e7ab8f7d03ea3cc2b62ce651cd2082c7394e1b9c360c647c156c382ce0672b60d6c1040207f476e56c19d72081475756bf9cf237e42bf8e6ead7b44549b943438f420d0ab5dc6ed04a546363c395990f3115062a0918c9cbf397c86883211f6d5ae62ba85790f314e961f793a4a4730f9c91c56b782ce10249f983d527ae401408c80fca62f1ec4405450f8a22143c2cd9316aa0f0354a8385f70bf61484b5ac5bb03315ace0c7818d0b3a167c2f785f10a2649d43fb4fed880207347f656b18fca200ab54c34d2d515abe006800b075609e412b96ad8cc20c0ab55c49d08d95aa610a81dcad4f014c02b85bf02a2174c96354dd85fa0bfc00a865b03c94da69b492569c9b0e24a6e4e479c8e39341948e1aad4b15948ac56a38bb2203c32256a18f4a20349ad565786f210d2ac7c35d0cb61eb4ac7564582ca0f8c0c6459987e21662364c12b0f521b22ac4c36b08611b261c395208d7f1b2435f9252a54705943ef92a305ed166690d80e30b3152860c7818d0b2e5912a23c84b288e22b42c9851091f31e5c2e988f8a5634ac4a6153b186f24ec25e9cbd32941146e305851a8ae7170c2b9551582ea595a9dec5c5277942be07390aea93b177ca8a5495a92a5272377c6ef2b114cde310933691731e8445c52bf81664afaa11c12d2845034629580d0a427585490953df891e149a09fc47308ee47342e880b1020e044c8d093df027d5a7e3c48798a9c7059490d80e30fbe538ab43c4050e265a1ab4ec3f10e22537ab36c1232cd94c0eb089303086d5a6e1bb8b44ad330dac21c56978b864c0e18e831f26055a5693b967aad271b0c3eb51e787e2479a2ccc18d031e17c42cc4bada9622eb45ec569186d6482ab47c48b0979591e0649646ad1b0de41b78bd6a75f0dac9d7568ba39a1252b44c6cf0fb15a1e45f94df81c6486c3f987f50be2537ab42c68d0f315a0e1f8888b1126189490d92452d0348742cc567f86d64802b3ec3850fad59ee45f863cacf30044335567787460d92b3ac6850f3111e69e6847922f959ce2bd85790601481640687a5240a1f44367838eace320346be56638192598ab37c79111d1502e2e58373275d23be41f925d01c6230ca05450da68614321bac37511dd554e2669552a3b749148ed940ba816179c957512d8b96047c20187a1273632e42f3912cacdb1e84896566b8d9a13029b4d369120159a63df8240a2a3018c8a85667880a3deaaf6c11f031d151631784cd0a8a57b49765665a4460bdaaa0c0c50e361932362c54b2a811aee36286baabb700e4aed566387da063a5e6c3f917991aee35d866aa72f15dc9cb56618c0e4482b2fc16b0c1d5966b2c8a80acbb14c454255a18ede5682b2dc3cf17e5596629e8a88acaf0be4a925655899a148aafcc3e32bf1594e26695ed0a4d11ee23d858caca30324552564f8a7a2a52b26c89b11ad592e1fc8a72ac9313342a0936aa88b212c07188ad117e511428656479006201438783dd288e06342f385ef0c724d0c28756458bce18e2b21c7b1081e2022b20c8ab2c7f22fc96f54479096038c45688bf288d4e4626685452721142e2f6850aac7b)) (q (ReplayFast.packedGroup 6 0x5fc23c4675a89a398c27dc25b1ec5075618c8e9706020ccc1a38e7d008e1a540fd81d488f359346fe4049a89a398c12d803922d63a541368e9b02fe096ca268e63007201246a18dfd08e23a7c8bd962d09f611e2238c25b289a398c01c8e95279a3aa433a8471113e2364466964c99131a0c9bf48cd83ce08541168e7d1d461a5424e87490d6111c6013825b289a398c01c93cd1d5219d48cf849d119a3a8a024d44d1cc61bc412d803329723a8c33697c51d2a1d241368e9b279a3aa4be481e7042e39f434a86af11aa235c42c889b00923714073804b1912023ca87817f09b258b46fe84711d3d5f2612d97c7806645aabe2d44d1cc6412612d9048af871124be0c23105c95efe026814d01195ee626c846ca89b09943789635289a5ee4bd6544d84ca5132bdec0f705d55136a268ea90f863aaaa26c6f12c6a05fc196944caf770ebc1ed57b9836a0c84bdbce6904ca3a62bdac25b2f671a349bf57b1913622f423686f30d615ebe7318e7504ce39aaa26d44d1bf945ce01d848122e64652b1ad7af04de58d2bd7cea504c63bba0e9c69503a55eb60bf8dfca8ff00cca3f57ab8cc21a141ed87990c4205b48c357a98b721f42bd3c7d10f521e8c18057678cc21e62ba8c44905c959361928e98aad3593432555398cc21c2a652cc8904b63294a6697512f4654e40c2817d2ad2461c3855539aece097ca9c5569830a55a2bd1cc8b04ba320aab4c17f2ad237fc12e8df8aad31a14ab48ebf065a3992ab4c17f2ad21a1c342825d2d7e2aa2ba8cca5299a096c6448c871d2a398c1348e9b02fe06140be8dfd230e1c2c342832d1d5132969e28c8984b65d446448ca519463a9412f825d1dde39d40bf81850072383c98980c1279a006c79197a706323b3a644c25b04da09ac1308e6319123a6c643803902fe0614060931300364f34bd397a31d2d5e9e1d7878d06055e8e6fe83191d515d4612d8e951d763234645826504ce39947588039030a0304989801b02fe37fc01c97a326fe4f343298ebf06065d42bd2c3251d5d5e8e0bf8dff00720ebc9e68ead06323afabd0c0852f254b2e093934f25960552bcfd15725794b3e9678434af3b0fc4a6f503fa07e11fabcdc02f011d22d645a93bcaf334be42df51998f52178495091990fa95e5e08b85d502b15e4e2f09792a5ff1c7497f57958fbe1fcab85d70b27255c6e2f6971aaf270e340ad478f8f4a1e3aaf1c5e10f4a2034b8a87d0a807578ca0156d38c42045c2ea96d2af230734749578fa29a006400f80deaf1b059c31985772dae0ea4a794d2d8e7e1d246965093809600bc84948b5916a22ac9ae578b901e5e263d2931caf0f05cc30746498bb2206c32457858f4a203c98f5783880a0632bc0c69b0da95dfe1f79566aefb11a4837561dac3a5c761e5971ca793043c9e4577b8bb2190abbcc5dd25755c8e30a852d2e455dde2f080ad01665dcc037927b23fa5dd60929232aee7401c0ad577187f61c743ef87f6aedf17742624b078a2e1cca57fcaff07f20fec5834aff95fe10145b0576d8d1a567c1de94290f122174b65576b836606bc1ae56ab8ce25aaa819c1730fca105c1e1424b8d2e1b74155824a83a7074ca4186ae9b1340cc24e8d88aed3081c7cdc49d1f355d9e74a8eb104c63992b8cc7132e325842bb2d7150ef5594e31786232ca55d8e3d483870bc24a843ea867f2d3d5d86b3981bb0f1a183a8a0c08b22814cb6094932ca5534aa431d575f802e007406f575d87962ca2badc4d101bd5d662bc8302a95b04ac1b2815b02ae013ca565757824e06625a7c2c7169d5d5639d8cf8ab9705b4ae555f9814e037a58cd5f92eaa2c641f08b0aaeab0f7c1f38b0c93fb18c44fe495182ce254c4a8816aaea704a46bb575186323ab2afad5f50c1d5d3e0f1814d22292e4e5cd8b0f07ea2e4a5c8c399054e0cec5c8574d8256049c20d470d89ee1c32935c12524d55d2e3bc82eaae9305b41db915cae8f17349e057458c36453aba1c817198941966be96bb289e200a241c5d309053e367c693d120ca3ff27c6cf591f1a09847a3574181aa518aabbc7612e29391e10181f71e65234672388d12aed5cfe1948f66ae7b0c4c2f1573bae760c341918f68ae773ddc18b9088aab703fc0dd840706054dae01281772ab51d7e391936a8cdf1d7cb8a457f804e19bc24e857f08de5ce6b2686b281db053c07651ad8052524c8d681a4ae6f05b41d8915cae6b0a0c82440ed806208c4076957ca1434284aca573387560c0ab98c2a30e3d51860939460ae5f22ac90d929d0b361fbab96c3810f520d8207ec03701f95cae0958360abcf186caf3527186fe49c2b94c40908a95c9e29d863cae4b193c34f928d8f321f5a40ec36d2519191e40e8646a9cb1f7c0b283fd29c901ae3ef83f705e601ac95257238e3a132ca2f8f7aae43588c21b53718b2a4dc2b8fc5cb0c76232c44a9656ae3b0f9421a571b8b36144ab8cd4df11155c5e267866aa3af016c0f0443187ce10c48eb96f6ae2b23b43f08cf6ae271874b515711901e3312b87c3cb250d5c362ed92e6ae17143c45f568391165a0c423921b262b165498a570988264b62b83c41d25b15c16099911caccb04a403b9140a4030dcc9005617a3aa4a92ac8d0f51f26099481652a3a546538c45f52ab86f2172cb328434a4930fc4a6f92aa909b0dac42692e08dfb) (ReplayFast.packedGroup 6 0x5ebc024826108be3992238c68126650d5604d82af0a0a20ec126423383ce083c17387611ce506a60168001035211e476c825b00724f34785817f064a38220d4c0010092099c12d88e11dd100b6000804904c2099ca2686f104b600b4bd78ee91d6208948b4402d805a4dfc0e0868f115d00b6119866d1cca39bc01d8471035239c427980c1030a05fc051809d1b8200b441081e70436398434a82a9034e217c45e8355092e1aca1aac47f25de4964b1385710ad2169c3b38526835311c40d497c31a7d0bbe2df83552b6106a63a38471089219b424f82ef1b821ab40d48e61107a39dc2a082ea907b1a4c35888d510b20aac0d341a9843606a2356c1e703f606a473042ef80ba030c04d804505dd11c633680f301d203dc69f8dc11ce2026c022874705df11c473b82af0a0a44a417780ca88e334fc6e0849f08e2398410d844905ce15063b28e7a88e31a540fd86b12906364a119c4711ce608cc73742ef911220f2119ce65089208cc356854105dd20de01d91a726251ab634087c502fe02dc8b9447190b6238475a400180920984a26825b08e20004356883710b6322475c485b844a070241bce651ce61124119854105cd1ab60008471289a1ab4bdb8e73106e119c6fc830b1cce216c44cc3251cf1216e33f8789030a5b2a41bc17f08e11ab600084710cea05fc12d8039279a3c7476e83251c1919d612d8c888a831dd473d400188e20124130944d04b6000424e849902fe1504016c02d038208941158d44805b399469f8449005a5f02325c5d5248d1506000849d08e20124130944d0a8237e469d97351bfd1506a2680490a8200042388499093a39c412d82611cca00b4a428e7a8a83000424e847100920984bda85412f4a1504b9a83251a91150675f97351aa900b607980f71a9d0006238804904c25134000802d03823992016c00108e20704016410b83f6192a016c0010d5211c42338049289a096c0858e61035237042a0802d055e0ab473b843f296a0b941a680f301ee5edc69f8e710982083c5b4402d8d5219d40f086a3005919d623380090026013c06080f71ce2130426d8bae805b00b473b867509b639c407b86ad05d1208622482ef0d5b1de473d46758cee11b4349873b113e23643564541a89a096c2388001016e0b9422fc44d1cf506a604e80e92be60b9493794ae8217513434a810b035234fc0fd88988353042ca268049000211c412d80f303525d4473441a9805e1a54354846704b60da40fc885b1b26370404e90af009655f406085df02fe478c2a080dc82175134238802d805a5932000c47100925134000802b005a59340858261044e2332085c26127d23512000c47100920984a26825b00021a540858e651cfe00e410a919e8217000434a847104b606a4a26804904c211c4000810b0d2a45b402280c30d26079c33b825b1cc239dc10d97b708be11b4b7e86f31ce21d9c07b82eb087e0ab45e4445f914220dc034813b2c99042e349869503ce19dc085916d08be37047308e7701d20154a0785171ce21d1cab496fc88bf1a5412d81a9844a084c7418039279a3a440bf83251bf5042e34a825b1cca371c73f81ad0072027402a8215279a3abc75f8325061a4dfc6ff8ead0caa03fc012400183ce11c40248261289a096c0008e6527d200e446693cd1d7e15fc033c17f1bfd00060338dc503ce19dc12d80010426370c3598039013a03a446b80c111365ee2000d44d00ce37148b681e708e219dc12d8dc11cc203a410d97b7000211b444f88d90d621ce473d844d05d5000633b86f302fe1ac46fc88d9027620d4000406783ce216c238867708be01240d4944d0136364c33a88d511ae236444d883508de019c8b6804500d22084085962d042659360bf8df8ac5b05fc6fd406783ce0124130944d1cca39fc10b80671a8919d60f38674a90b1134ba5516da2da35041098d3ea2db08741138e6090b719dc42d97b110bd37160f3916d0c9611c433b804904c2513412d88cd27d2371426c973908d94fa612d8e65006608ac8cfd3cd1d5e05fc75f83251bfd45b60f384710cee0124130944d04b60aa415582a7113223348b686b111ae226c23684d909b6371465280f51d6d45b639c874722da089c7368e711cf603cc21f974aa2db371c75e8eb31d6e5b6c5834dc5844e370401780f32655233612d8d3f1a8a089401c8d49279a05fc6aa83251a75226602393e90ceb19dc35944718cee01241308267289a1bc412d97af1d6200e423881e7044e08a41098d4b1dda3a14015849d0d2a192c1548dcb013a03a406084d92e725aaa325c695093a00ac33b95a7034e1bcca4244718de2513427d97ae83ab096c8b54049a89a096c731864b1d32012474d803904da45b474a40498c963a6433a8e9f00925134731825b2f6a075411582251a8611c4bd641d59d5219dc24b916b0386003401e80330ca61a0c6fe8d431d46371444c885903a9192ea268e6304b6192cbda8ea922d600f41928dfc8c97513473197b50c96233474d464b83ce19d474f944d1cc6096c32597b528da5cd41098ea91d46350c73e86950afe5eb2325d44d1cc619d474f86770092125c0f3825b1d2a00e49e68ea926fe1a0c75187490c96235c44d97ad1b8b00b48cf4675a89a398c23cc25b11c10126a268e63009219d411284791d363a64bda88cd863e3aa223cd7b51d52)))) (q (q (q (ReplayFast.packedGroup 6 0x38caa58b7892ff009c5be840f12fe3c0a5a2c40f0f620e0440888af100913860138b7d00be2e3c9378b0909c225fe1fc8b7889c3009c5be840f04362b1c2e594c31e06038c40988bf2c5e2e3202fc02716fa49bc584922b0c2a25fa013cb4500be2e2c2708b0904362b1c1b78026968b1384584821b158e017c5c5912d171e0fd41f48b7f23ca2e02270c4e11307017c5c544e1930613845c7840116f113862708b8113060f74b61833310222324a158b7f2a06514a4c1c4e11702260c3d08b8f08222044781498384362b1c1b7812109c22e042e589851302260c5c6916505ee22fc43d8cb106822dfc178840907aa4a0cb5b498389c22e045a28983171d2d1620888131e05260e2708b81168a2992270c21b158e0dbc4c18b8f0f420fac270916503162e328b2c53b0a6a14f45328b85170e49b45c149839306086c563818b171a45945bf83cb255614ec4bfc97f14c9459610d8ac703162e341b785cb130a260420b8b792472223c449925d248a4f0488f810728262e225a2cb7904362b1c3d08401168a2dfc952913f91fa21f4658c12105e648c25a2cb79016e10249fe8b8501aa559c5c3421b8436299222fc45f071a478a4c1c3e716f125fe05b8b848437086c5c0898513020e2cbbb484186fe4db2411d6211689086e02f8b8b1046086c5c788411612049c05b97092a862de45c28b7d170e22c63d0977e9083086c5c7805f171626144c0900f1712184c2e1939b16fa04ac1c391df24fa041c05b8b8326b22e1210dc21b00be2e2c4c289811046403c5c485c3171a2de41628841171e4acc58483ed223e232c44a930290832de45c689851302403c5c4805f17161c4c41c8b09024e453495380b72a86030c616970b170d20e6bce92109047017c5c58981130a208c58485e12595208e5bf898513020f8c4118b7d201e0f2c5c492250bde5a6a411cb7f02ca0f8c4c0938f2baa2e222f7c5e12a310d0e09193830685086e0c58ac70bc22034b508b4504362dfc6be8b7d16f22104bc8421b884e0e441e583db1de9062e213805f171604e41bc818b0f4a20342f7802716124c7c5bc8b7f07b60f2c86c90c10832086c1c745ef87ba4c745bf83e116f1062e0c58b7889c304842e582f7255622fc461887b24ba0d0418893c0831729945c7805f17160de40848b7d225a2c24090816707d61e8409c8427130a26040c595430aa203542d585bb0b7a501c46782e10ec21d94903418b971e172c5c38cb12ace1fd45c2921b0c464852084cb79171e017c5c583ef0212009c5844109826604249048b7e82132e3c1f787df2e3a222c90d87f31962550c53240cb8bb2205cb44405f94ca298c2ec96a524c62e345c291f10c3a4b9c5c096a30a9e2e3c5c3805f0e2247b4243904d0a5e22c44568b7d0b3e213c47f87f30be21f7c5bf920903162c2202fc05f07ca2dfa02fc3dd2f162e3c8fb881b22da2e02013c5cb2c56043c5c48621023e23bc0a2805d0212041c8d385d321223c2c233913f004e2d1402f8b8114ca0b74b34946a80bf172c08f88ef028a0174312916508723e1415c9668804f18842e5811f11de0514b158027020e18944c1897f00c6017c5c191cd170a1854a9688bf1182038c453818b031e530c2f7816316fe208c9eb8839170210e427082c10a5a032a89fc5cb2c56043c5c485d3023e23bc0a2805d020e476c43f86250f8a48845a2806314ca2e0c8e692c9170a2e1c30a952d0a5a2304453913ea4430e241c28b8116fa10d421c831105724c0419e51a7820e043c5c491938ba645c28b2c11f0b9623bc8c08625064e10d25b4c415170226048b283c908764b645b450af81165e4a531cb83215e47c447a8739256a1c245318b812326467e1628b78a327571c39c95bea2db0fbc5bc5129a4fe1fca857c8a31719427e1bc92b8a08f1064ab74f0ba8724f3276cc36b086139de8c996bc9c131e8cb66415d82ba0f1a6e3c8df06c537161b18223294d370e0958363080e237a6c9c12b2b5934ee3d386b90fb132263d387a30f0a4df43c1437582420dd244bcec3112e3b525d7c65b0f660c0c1b04b6986f22b1a09bc019004604dc9ee48cd8ba61f62457c7a50bba1afc3ec48a19fb608047e0489f9c8e35d2433c2f306da423234cc7a52e061a64402485f8f4a5c54a3e485b80c64882068c46901a1210631894b52b2a20ee302934c906739841008e8a904315ec2ba860720091ace1a694b48d5b00c408d4541829e1f6c261445f824e45348578154874f05440a585be855b067c0ce85bd0c1a4f8214ed18b2c6508ce1ef923684370e245c0838516fa04844c08985071a0da420b8b7f07b60f2c179829d240a1e4410d823317110a762e585dd0ba62e0c5c4810f2782299442080b70d6a4ef45c2421b870a1e5c3ca923505fe4d3484f96bb201a0aac14e8fcf0436411a126c10f116908ce30991e8835359049ae413b8cfa1d5c382406587460bfa024c3a7075246a2016c6df0eba1c1a000c25b0de2513401681a92f5e5edc0bf8df908be0f6c00083a30a810006378944d03525ebc12d845f07b60e44024802d04c23994bdb80011cde05fc6fc817d030a321464186db0d5a0ebc41b80f301d203dc69f8dc1055a39c4022813b004e026c1aa824d1cee219c119883300c91ab6a2681a90de25ebc01697b702fe37e42a0c30b1ccd117ea2681a90de2) (ReplayFast.packedGroup 6 0x8de3f680dd1296283c331865d07f61c7439b8923081a24ec4a38633046e030c494813316f22e3c2ee8939126a14c4b8549298e3a0e4433380230cba0064182892f03ca282c122892b05ae24a41798fd49253073414b8929209e0e2419b905a9417198c1c8801f04b22a4a11bc6630722007c12c86670046197400c9463060a24bc0f2823714162a4e179901294170914154829b12560b5c7e542379bee378411b8ddb08860a5c6f249478cba198c39b801f141e00640728946881b1fb432e86630e6e007c5078019081a039438e840d128f198c1c8801f04b23a9c6e882450192506c4a382d71d79103638e83fb1416103477f4a0b93760fec3d0913f2ee108de6f58df1066e376a06eca0b07160e44011866701ba0ccc18282370bc2118400886630caa3efc54983d922fa1e649bd87eb19f6370c6838ce329f1341e1c880230cce0ccc18285b50faa11041798d0699f7049cbc74a93941603745498d2907160e44011866706660c1467d8b8505e6422a67dc6630cba282c06e8d2926f60e2c1c880230cce0ccc18285e10caa4d04179908b19f65532845c5e320165cfcb9d500b8bc60c7cb9d4d2988c23efc33386550f312a4e2308fbf14160e2c33385e10caa2a4c2de928c9527198c50594f50cba08dc06e8a930e5a11847df838b0722008c3338333060a178450786551f025e3c21287eb0f321f5c2da8ce31a52370e1fa83f712c534a63318391003e096448f8ff52062429c1cb90d499c711942bb8c7382f64612549c4611f7e0e2c333865510321e643e94a0b846e0cc448c40dd846e0cc448c82370bc2252c1c88a0f0cc615dc231801f0cba00646e1891513fa41443d48b792016037412c873719c615bc6398a0b0a6214d45494ce381161b4ca734c739a5231cc6718ff5055e29c2805c81926b5370e11b83911b853d9e40897029b8724541c586670046197400c812b0f520784a8e4237866208dc4f24d9386423b0a50bcf67208a0974805495990320e2c2f087a923be364c6e1923a92970cc48f889e486630cc44a0894b142e18b482889ba9297285c4ac894b0662422cb8892e51469422e19985d90c5a04dc3d292e512893fbe40788171461285e50b8a2292b3285c198839112b224ec7f0c5d90c6615dc30e816723f2203ca794f8386e20b3421949598c66414477c842707225c1a4a5ca0f142e256419889272e86256c00c801f0022008c316905112960f7c21383910cc61974b8889630e5a107c3888efe942f3e0c50b895e9faf0dac9124fbd87ca2ee250bcfbd1fae28d49a8811d23e6038c45f911f08c23efc50b4fd787c6283c9518535196332c45164fbd866225027c1c3311f063be44a04f838c660cc41c886630cce28d44a087eb20a226ec9528901248a3e0c30896d69f07283ca3389f70c7a14a429a8cb129b22ac277cc12726a132c650785310a524ea44fb4bbf8abe4ea2252c56327510cc650783310722198c33393b1177e1f7c1f2895f0fd65b5c30e862314462814b9189a68947121c29884a5028a128c338837d10592efe1988a3497731f7c38887f296d305949c7433186624ec44af4331866247ec4dd433187be0dccb89833114460f2c9124331942e0cc41c880230cce1e942e98b69060a18c4230842708ca15dc0b394ef0c42183c3e187fb2d1a26ec439c2f307be422a198c6310f4a174c9ee811d16d22ee408385d308c2109c8fc94ef0f225a3451189bb0662172c4394bb988c242f25dac7e5176718b430e816d272d2e3e2e987a927b92e361bc961c97171e9498f924f101a50da5c4c16d083d2e1ea2594ed06160c547c14b85845e5b225c1c5c3021e04841b793aa96ff58d4bd74b7d9022104422a4b798f522da6319813327b908de1c58236961318142ff85be894b172425242838506462a563c6ff2a8d266e346969e933308acaab499384f24f32433c0b70e111926090939e897f555c3e840ef94e603bc56584111796102432483dd097e2e82324c40d173103be09380ef07163e0411b934e81df10244c5840d130e06cc093897f071617844b2864910ce056c077914c8c93049c93e8a650c92264c5d98bbd0a5602dc5dc499394ca049c93e899305c626645d885351769266629e8531177d264e093927d14ca266c4c985292db2039c8974993932614c44cc4a65824e550a324c5290c91266e4ca8531133526169db82550cc20c024c1d501060126060e683f31fc23f5c7de8fef072e10f47f5497f824e5e82312c3732471138616291288283172c21a888b111e224c90d925d248a5a040a0421ba54a23f443e83f7043512fe95288fd10fa086e3d08cb0831723fc456935c821307ac82b40cb8f520e14065405f8f521b3c1c287d8804f260c02f8b8104362b1c2e5802716fa2de40c58b8d058a12fc584916505ee232c44a84e116fe2da41bc810889c3086c56385cb00be2e040c58b8d097e2c248b282f7117e486c0138b7d16f24c648fd8b8e897f086c563805f1702062c5c68b790b96047c1f6862506f2584202fca6500be2dfc10d802716fa49bc8f28b8f07020f542038b09158e02dcaa78b8516f22e34b43952c80bf086c563802716fa49bc58485cb00be2e3c20784e1170625fc4098b8d14ca12fc5c3853517160bda25fc21b158e26144c0854b16f20fe4aa58ef901c614ec45f911f170a12fc5c44b8b917e)) (q (ReplayFast.packedGroup 6 0x4ff4061850f2cf5031e29686150b2a166c31c9343253903160628a0f0a6a27b42528a00818b03744e380c517162822062c0dd138e283c331865d0fda031c50084a513d606a44eb8737132e1c7406241a9a8ca22fc455921b132e1c741f7850b1ef5031e3f680dd138e283c331865d0e721c4439680c513ae265c38887ed07de031c9b4863d136622fc1af80c30a1d031e31a85e51219031620492091dfe265c20089b280c325ac030895f018a265c5078a010a6a03744e3871512f650dc50480c90f4a575c9b789b307ba06a2062c06112be037450786150a5a031c062863d117e22ac43c898c818b018406380c512be1e94507852d286e575c9b783dd134e26ec06487150353511cb7b40c7818a283c296861512be03744e591e513ba18f445f80e3286e267caeb80c92c3e2fa2062ca0f0a5a257c0628a3112f6267a062ca0f0a5a18544af80c50c7a22fc45588791351031633386550cc61974507852d14150186491896b01ba283c25289ed035224cc030894f12921fbc4b14061941e03744b58923094a27b40d489330c4e20b44d6894900c203144ea89d713d226bc24385c90246100c3d09563117e038c2d085eb25c103164b58923094a27b450780c5141227ec4df86150b92048c3268638818b25ac49184a513da03144f589b10c2a5a52062ca0f094a27b44bd9465117e49dc4c440619292129439c845d1226172c08f8967018a079c482897b0e361c5c1f88cb905ee476c47788bf1182230c480859923ce229c4528629018e142428385e702c21e744ca8907132e128c26f8061094211acaa049059412558c326c8bf01c6598c4d440c5823e031450489fb12fa1854031837d2231031608f85cb08ba25ec38d871707e232e417b91db11de22fc46088c3120216648f388a7114a18a406380c50a12141c2f381610f3a27144ba8973120a137c25180610c9a11ac25049c586fa0514031899492272524489896793d225ec4c849139292244c4a2897b1259244e4a484a512ce28244fd9465117e22ac4898e4892cf17844bd951920a20e1c4b38377192926b625289c7138a1724ab188bf11563924064898c905b129440c882d23ca5c0cb2189c5131a0f744d684870b920324a2296f6905b12945be882d13a625ec4c6482d8b922064171882d0c2a558c45f88ab1c92032454983d508b60e2c4964a9390320f547e98e4d080e259c8a88988905b20b45044933894a2a4c5b48b870b9258944168932970f12944a48b7d93f625ec4ca4b69894a2da20d4c4a513da0374507870f152606a45b4c9572c4a25520d4c4a5035227ac2e489ed141e198c32e89330fda1cda499ca090f4a1f944cb880d2c8d0716a32979d117d06a625289ed141e198c32e81a923ca1cda0d4c70f094a071423086151f7e1884848810716d227540d4893296d318545b488bf118622ac92e935d267e24d42c9837923012da696f8940838b1ce45b488ab117e558c9c985c903892da638784a526ba4f944ca4a93938e2714427c5c926ba22ac4274a0b92f6268a4a4c7a5101a5ac2416c97b132d1fbe38e89488ce31854265945f2e5e1fbc45f85950c71137e41686710cda137a261c5dd0985273e1f3923c92f7032438e8405288e5aca4b5c0b71245254638e8711133d252e06e89ce928f0faca164939894a267a495c0c92f0524a630f909088b30e2c22c491f8f4a203498f491d9d4a3a3415482971b9e03a475d491b8ee23c5a48ac71d080237da489c0c9135124365118a052e4628d2485d025200209a47a5458187be2da20a0c3e50281159ea7e9082881f04cc0cf440da05a41a413090f4872f336c9e79292834310648a3813303410cc62e18580846f3b9c7c88ec6838b284c25289ee81bb0cc411b80dd12960714485891d124a172c31887a5072e0da41c08915081a243409b816507ea174c9e48aa8881b007c00c840c872f0cc411b81c5124a252c06e890b141e007c00c8397121a103620880df2d850e5e48e85cb072e247c29a82f7117e038caa58912872f1e9440885cb243e244c48d954b0192121c2989444838b0cc411b8a35016a198c1c8801f1296037412c80b71022004432e8655003224a41cb8381071207940e2840d05c612947e98093082224aa1cbc6630caa1c2c3d288110c6203744a586670046116c5be845505c6103c68f94fd026e1774a2b8567207243941cb90aa9253198c05b86550e160e4400f894b01ba0964008866700460c0c8be840d05c61294494955d07020e2449c80190022024c32e81e5125e26244d88d6d12d524e61798fd1004d24ae3d28631026e1f3c315897a92531e9431880110cce008c32a8411081e10f409b85d3023624663cc8809970e512c18683171c35103633186550e161e9440886310cba1cc4a7e96431012104409b85dd28ae159c88743318662279211bc0dd12960cc41c88a0f0fbe08dc4ed89331232172c2068953125226bc3d083f712a6276c3f68a0f002200644a8893913ae1854a0089dd094a27b449549398c6615dc31194f29253276c3ef813316f217744ea84870a6244748a683dd01864bfc4c8484f917e558a206c0dd066208dc499894b109e276a11bc237125210344a4926f1311103610d840c9257185447b4929881a08dc4a5899d109f0ff40b285cb255e038c42788bf1206283c5dc8cb105ed103611b80dd1259) (ReplayFast.packedGroup 6 0x26b6b0989ac933f267c6ba41d983b20d9233fc5d30cfe1e5c3e849c3a66a44da33fc6810cfe491a4dfc6c9137126ee006809093670c2c72a48af8c621b2482888ae933f267c7f346a18d4212524d8c79724b126b642e868d2d9526a61f38ba0915f1f843f186050c6204ac1c385e1254222bc42f86cb0d3646624cfc2071e6526762bd975893331f7c1f2843524064dc4449499796a6100c57d45778af215dc9c449958dbe4c124c8c5170ec65bfa4c6c5790aee4df24c4c217295525fe2d885a302b525f611681c692f71dbc381497785465862356c14f0d5925d61a694a8925b12744964973805e15dc2bd809d2c1125be4b78ccb04ce32ca4b7c26f04c6339229fc5a32ad5136e26d853e91a31a5ca47871fac521c7a459c6852d71227632786510e5d20062ba9550869f0d3c1a88b088b33166445f46778b72200428f45198c5e16b428c860e81b7029406d424991a20924a3d8e1d0646394a2f1c6772e76178a33bd73d21150926468947b06360c7c71141cf839e460c12443b78f521e9421143b5876e0ed229fc67709362274459853e86af0d5ca6e496b94de0b14555442d9cda39942168e6885170a2c175496782e64de24afd65114e525461f897188a9b15348ac494f893a36da4a5c76d2ad9251e3b393e692730fc4b41493396322e4a496c02b2b4d24962049408855b104415648258b9e209248ac7b120c9244e1ea97288cef19dcb7e490d90323932198c615066121e62bd88788c53098431449078c2a288a09dc6df027501961a280648ebf039cad544d389a61d7a482d4eb00c123e679d80608a37180c28d48f780662662471c28528d923361489448815702acae648b98c3e23e2454d4c900c1076ebb581da914b172cb1548a18246567243cc5b12a3d20b630b88a8902b1724b1747ef8b96460230cc6192b811cc61f88cd88d3f1e9c34f947c8e3723343cc471790324862002c6230c424652001c005000653140d246718076121427e941d26e9193633c81a48c530a6c04d94bc8c4f0c5418c8fb688f7187c23d4205840a189c7ae81f51f3d189e0f781e920e508167f98fc504023cd20fec1fd040a44d410582091af108160fe8d731f8208347ed41fd83fa08140f981f51b4508160fe8d8f03f6415a0fec1f103f207dc6cc410983fa0424b6381f103f23d7a0fec627114207f41028fc68c4f3cc4796820b1e6d04260f481ef021117ae319860f0b62066a2f4c6512ecd1686a2a8e248acb14b4551450f947a28fa285c1b10016007c05284c68a1319e4a3b45079e36141c39f87431e31141e75d873b1d71137e2ef808102a9128e18a8d92894304ccad244879d0a3ac41518ef0854b3bf47678ea517223a320d4cf271e2e1cf4792418da24616f49274137881203549fe40e5871617849a040dd81920fb40c640cb8aee53ca062c71d07de1fd2030c06112be03144f291f10549031615280dd018a032cb8989d28197031415280e5141e032c39c81371469032e316905108c2004400c8fef1afa25145189745177e032c50489fb12fa024c2958063124a15943208a191b65031615281a91246198c3f6865d0e721cb45078711054a17648929263016a0312072c0e5137504de15286630cba1e9440787312d6103964d380190cba079400f806101ca0fa421382a50bb218b406e8a0f0cc6199c01180c9090e0c1420d82591bd237646ef8337039a0aac6f6896f1bee0e3439b87a5026d121e50780c907d2109c1528bb5003219740f2801f00c203941528a0f0cc61cdc21189151bee37647fa82a3055607345d98a311bc6377c4be82d5229511ae243894688bb000475d406180c2248a0d4c61d229e28b2062d4fd1e41018603080dd141e198c32e8019018a06a44e489db02e653fc20491e5245a24ec51289b7133a1cdc0f2871d08023fb44bb838906de431a0d4c0dd035211744f497851385117640a8a34835317645bc92632d4a037450786630cba1fb439681a913ae28044e389b30812206c38890fd0802265a0d4c5d916f247c47f08bb311ea4b9c4d787dd13aa14a445c8990818b018450780c50352136415285d92d4a2de47f08bb3016a23d497387dd29fa14a44a8972f11c611745f4899f117227ca22ed5092102467a152c061144506a60d480b713fd06a62ec92631409031603080dd146a2e2c7f089c880c3283c331865d12d6248c03080c50352252c22e891f0e6e482432e801903ca247c30a852d094a27ec2e489a90cc6007cb128639117e22ac72480c3055e0acc1528e7d05b6095222ec0c512962e2c22e894b141e198c32e8a310e5a3fd44d4865d0c66006490489bf03ca11ac4a285e1024e25fc9ee897d06e207347ef87bb1fed11ae2e58625244650fa22ec94b02e6283c265845d171628c44f494ff081206744a289a90186172c6219343287d117648f89e908120b8c40c9408835325ac4918061018a06a450780dd0a5a1174a78867088bb1c744c641a992d6248c03080c5141e14b430a84cb08d612843d095650f4211ac0d4852d0c2a189c38884a30b96048431c88f7117e17a42d0848708b9128e0d484a30b9214b430a8639117e22ac72480c328c224b2251c92d133e35644ca44a1835248244c4446b87ba06a4296861527fa474c49680c30b9618e445f88ab0a1e3924388845d927226520d4c52d0c2a1c74063956707ba))) (q (q (ReplayFast.packedGroup 6 0x208a069c1ad0366390a049c55101aa04dcaa185bb177e182468380d30c16161409988cf0e52067420e82e3099a195c00b872314ca024c38b80b50e15024e171890d012603ea09bc0d5229a049c06a81370aa2341c4fc858d01a62b048a681330b7a16ac46787650ec2281c9034ac1805e03ea503cd0705c2504407d436f86de0de41b58ac086df2d5c1b78ac293f31ca446749b58b964aa22c6c13701aa1544467858d01f60b843b08765229a16ac2de8133024e481a2c6c8cf026e035498d95430b5616ec0998127177e17dc264860b099a067450f80f3035a06bc2c69405071e1b3408489788b1b0f7438783c9136a0f742c649b593ce281c4fc8d791285163632b933302fe163450189f50b92185429b94410d3a23043d09507136935e629b92aa826f0354683855105c603ec01780d3026e233e06a85510a46233c30596b481a7035401294232a0a034a09bc17f0cd206b432b87232e8204dc17e855101aa0b8c07d83d9030a02dcb61870b088210f43c28ff92d9620226b9cea91cf2097475f490b921635e41318d729af335e47c44a0b941642547ba83232169368e05980870bbe4b54aea95329367368c18389b29b47428c18e8e449b273ca41968e129417282c7c2831721a1363e023869527d536066c882631b01341e2328d069af3242c12f8f5c9ae7409412e90609adb35b46b9826304d23a526b9ce6504be398a6b6ce6b1d3609747584d0baaaa342cadd90689a17342c12f8f649ab3118c232851f00c134be7c68d2f1ab2097c1368f4e9ab33d841338f409a5f3e349e8826f1a5d34a6231846500c2154456ccad90a3d347e2d397a895b34c2c9c2852095af2b6456b46dd8dba3ddc80a825d20a51b7636e8ffb04d23d1236ec26304be3d5a1aac6dd06a9341e2318bbf00c12ed65da8e1699f758c47604c439ea6310c7b24bbf8aa214825a9cbbf16a533962f0923b0256477c46f972c99c7000476f4b5396a63d5a5c7d5a506ca03fc9af4b6196c22e3a271c53908d2138a659c00119b232cc75d4cd980023a92659c25d1ce902a6128950301520662658c03329724f343e941c984a6094432881c896f32de4b57917c99133c2c9234c4384ba09847d84bcd8dbe1d5c8dc4b8f971e3d6a5dfd4db1e8a09847bf4bb5969e098471049c5adde27147124bb381161b4c1204b938dda183a5c8cb91172638cc18a904497270c841848e3097233d5ca398e16971f41ac1328ffe97170c3465d4b87865a38cc12e8e2896fb397c5be8323064a38925bece4f065a3e125bcc6510ca64b6c12b4b69821e4d625b0cb611f2a09748174b6184c24fe25adc2ff05fa198400d825696ab099471a4b53a0b23fea5a7ce2b1c4e09ac70a482d899620b25a4cf191e121264788472d8e5a141a57fc2d108a12bf60b683c287f348ac3098aa885af09d4a1442d187f22bf416b8407087e0b4444b8aff169257245a3862113352d2644b955b2772194cacf89d295ff572c14293b913a52bf61fc843f05ae0b441ca4afb9482331408d4395912e0e544e988df168d0e561ca8897912e2bf47628afb06360c7c73396131da12bf6184830d060e0c2c7798e6b2c26381244bced51d86225c18883131c06584c7714afb9d863b1418e8e009193195c334879889430ef48d783c287f30fe4464844d05ae12849f8920915f609cc1de91b115f92bee1fc84a124122324226817305ae2d1c13a933089430fe4464844d05ae0b4457f8afb23ca12825a3cb471daa39ac1908e04968f2d1c73483271c052d1e18d831d1bf12bfe168844d15fa09ccbb64afd850a274e93289d306520c7c73449d39dc60c6c73c44a1960a2d442028b7687f30a141fc4395872a57248b7800d2aad0e5601e95970ca6465a11bc237236a274c1ca8e9687f3232416b82d115fa20441fc84a107e52bf6464844d05ae2bea488d0b71f0e2444191832121ae237c7284afb9dce3b5c18d8e6c922342dc7c38309212d232616b83d908a912869f88133033e12845d7918e900b1e9440243f995fe522a16bc38b05ad0fce1f98b4716920fdc5a942d795fa0b4416b88c912222bec58283ff07f22d5257dc2d115fa0b5c4648449089e110c4888aff0f62201477a85f90c1a1f840c39597050a294e9e18ed291930b5c57e82d115f623245a48911a3ca0e044cb48c987ea0e045a342d785a22d4457e844f05ae0b4448888c92412294c2008a6092232bf4168891107020fce5a783fb07e62d6a5a7cb5508022d824b4c30f1da524462279329055a110c9f88afd08920b5c16883810f4a49540988193200a061c0578911214a25b41f9896895fb113cac5499795fa265c5a34b098bbe4b22551c2ff2dbe1e2cb664a93824e055251fc0ef25ad28f63f283c6945b0b2c5a7487386d621ca507c73d0e8a3aea505c309061a3eda215d0b920ae10ac86249ed9cc239b419d8e6692672c6449989ed07e60ffc59049ed979a2c6a4f4d04b20aa0c3483c484782ca0f8c423843493bb17743d2880d2585117e2f0845e80cb1e24032496790324ddc16f8c890fb121961c486cb0fa51a06949926724b118a620b8966834b19cc10381a489675ae43e844838d0212cc24185be859f174c2df429b84c20a6c3148865059d275686c902d054e3faa4e9d1b51d89271e86c89c7214527263f087e3246a50524e3c399205927167c2830b1ee9) (ReplayFast.packedGroup 6 0x5172177d7bf012212b425c82ee953b193c0f045658aca2a7245ec2970d2a1ac445e886a92ef25dcb149058a27f02d412a51398e765242143c689050e51fa89bc25b2ac12a3e547853b2a6903e607c8570a26b096c3844a8f953a14f4547512f8d0e4cca19cc33925c529a62138a689c370de470d51298b8e427a893c08927a61b44a064fe1886a5e744454c578f42482a620d7631ca930c612d80c0985700bcabe4bc7adce43ba5decc2b186214e46204a7b8a722a6a38ac7150e262ef238acc570e2a2f1a52aca7b00c62952528ca6b00c6294255cc1651fc1040e081860e956f2ae455d8469156d29261f28a489fbf3f7c57c46ef87fa0fc45f9467b8dde19ea6e8cc631ba2312a88cc74903a719b40e9511597f20ff459a42a580020a925dac653237d2d560008f20969f2ed45a7825d16a9443e0008e0ea1eb000477750f384b60baa868c02f2675431eb078f40a18b07cc79f4bbd8e222ef285ed7c722d600f40a9469f8d3e4662785c6532a71192e2ea88e11e16192a85cc1b7059209c285bc40512561c749c650ab95ee1bcc5764881984a1bcc60b482d8de620b240ec7a124ae220440e50a786320c941a05095880659b2486d1ed24ea24326e2cbf917ee5bcc5fe4c1b871604ac3d488412ec637149504ba997522e96389871117492ea65d48c1aa123206402f4ff58802431a15bc2c3056d15262a48ff523351bf640c86fc88a70b6440c8452a1170b6487947b3888a111c82941d98f66076259ec13523352c56a948b1516792156014806910aa069273bc2bd1ced41e603080d51a0e2412832c2bd14a1418612d825d270239aa568c1cd06792b3e567846915a129a61608a689fe703740648ff31095416e16293a507de4ab21a1c4030685412e406904aa0b31a5cb98494783da46b2391d4ff0e4514966ac852489b700ac26d40f181e2251a805c369201520862fa8820a0af07ecb3c4e278fca389a0d2c029034926563ac89948bfb0154b5444d38a92134a28dc5fd0a35415639287210e520184335504f8c2e541a41ec65b2e4915060fd883c82a305442a0485f901a217a825cd592ec941162e393c88f1f20343c7501387ae5cda800c5b724d53fee24f97689ff32f84a868bdc898b46842624ff79fbe2d0a067c0cf17960f846044ff58b721eb498748d18a0a0acc4684ff3915a3e323d5c1290b7d0e5e470839683171eacae940c58e3a062c0624fef8c5e1eccb1d4fed8a2a16fa7c6c4cb1f192d5e231846516ad3f861f19250975f2ebca554fdfa76230220aec7e702ba19aa7edc08923c11cb632786510e593b1e7808e6d062e3b1a7eac3790fdd3f4e7568ebf062e39927e5c3ef2bd13f1e03085511ab13f162e4863a9f83174c3cb96929f6f0dac58e4f91823e0de48ec4f8d8a564c1a58fcb1f07d60f9c58b4f3b87da57aa6dbcdb7004d187e79d8a728b174cd489345538bb244e42a984730b161e543df968f0c3d0d7e0b9863306bd22e63948cf686bf1ea41af461f8aea22e430f87e72e2d133e3d3925b0fce133a727d25723aa48e2067c3ef1c9d024e06780929ef70de47b0d203086a167c2ca929a980f1c740c58f7a818f1c74063977e97ff301c5d1871517fd3d762ba960f23113d6e02084c09e9f14840304f41a30e1c1245ac71111693cee3ef84e082df05bc0494f3787da0af4b904f3587de0f945864361874a0eac1b04f279ca20d9278dc2bd08b92c561f783f116292c2e1f78b0a9bef049c319817101b237dc0124ecf857a29d2762c5ab0b7a1f42752c6cd0bba337274bc38526ed377e1f7871d018a5c6c7bd435f9bbe0d7a73bc43323aa0312674cce92b2a3f02585c42707d652c45854e5f8f525caa72ace5106c5394e92b91d51bd929961b98a649bef37dcba94e518b7e44548eb4e4f87ca2e82726d25714e53926b0b8f829c6b0bc412183bc9c670b14b904b1f963e0fbc58544e18e260fbc2704959899614b491745338a662562718c3732bee4f02715d7a3190d389e20b8173078d13d61c380610bc220343d286310d9a1f14476878f0af2389c17e44eb89d613d43074e29838e0a52713c015024a4dca712d5b30529388e1b58ad49c370dac56948af915e4d3270bd25326990cee8448fd9067642da70ac1072cdd37de3038198909b0fa44264df18bba1f423a9c6ab0ea537b616283e7086d37ae162853b0ea537a629d875090870dcc42193c081b305c406c80249bcb047c9054ddf8c3616fa6edc5df010e57426ecc12902b5374637980269b871d247874db78de6317a4e4d53b0ad91ebe4e487ae9b675aec9a64d79870e1ea4b664d3b810e53da37ed2a10d9e0e2c2f08d3b0df9339620c89c9228d256606492ea8dfb256467246f98df21bf2516c2bd14592efe341868d0fad2ee61408d0a96af149c0304b09871653ea561c7a5101529961f585cb086a29949004ac1880a1c4ca6f4a658bca588a4b3c6cf12cd281e1bc843a93f31c4c162924886b7021c584435986b20d6c73b490d87fa2ee2467c82318b61c545e548238e2652da391d6b707aa1024b0a47178bb62a4a30dc0570b5a183c28c95f88c17186ca85975b0c1d1636319830105fa59cc3c697868b0b0c0472141c78072071a0cec53728c904de6d88f93040e43ba049c13701aa15444678727012600240078ac1140e0b6c3ae876522c6078401c802f16fe)) (q (ReplayFast.packedGroup 6 0x23ac6338a3316ee036490782cd119e468c75e48ebae22187496c978d0e2e049cbc993470bb64d0489888eb14564d3c98d81af035a25e44678d689457109ca9591a3083a52bc1eb8adb1d7a18ac3898b5091d71c5c0888115024e5e4c9a392d90bb64d04b868a2916ea03649078a6918b2468c5e4871d1d7920b6175881722625c342949711079211ac4168a33146a2d0c5f583e906d623ac1eb8027059610cc4468ab328e223d42a7900f189e30fc62d8c610996413a475d71122622fac1b58b4302460fa49438c08905b44c4b868529079223ac1eb8027161610ec1b48153020e045c7db890d28e223d42a7836b17ca2f7c5ee882d17c124361658a77086e49dc445443b96160b2cb868529121a10cca3888f50a9e544c445888d0876486c3888be1188a30d462892170bda413a486ca4d05960fc4219888b24ee29da475d1312e22176c2138bd3083e5b1441588eb0a6714cc1b58a7691d75c34a3888f50a9e23ac9268dc491d72f445f08bdf121a2f72415cb29163a3924439838d160914ce21a888b29c649dc5e8446bae222cfc6338be902461e84b4842eb91d6205c299882b018a203c40b82ea8877222c44888ab2436239c8408c45185e11ac5ef42eb8bb20de41eb80270c3a18b4175931b0d6e1ccc4678709194e404c5aa42eb87ae009c16583c908762acc445921b084e18741eb80270596482431683c905d6322c8098a77194a394c3d083eb2bce4f8c5e049b1aa1a1ccc51540c5901e319c558920917d21e8447a931b0d6e30f462c8bc9018a3132415c53311d620ac407861d02ce18b4065977b17fa23d498d86b7019e26c451992fa93630f244d88c071116595a603c8ab24363ef45fb91ed17f12ff61e4883085130a240134a2b919e0bac75e4a2784b60f6a4d8cbfd0fbe13845e048319566187e30f8a7c905714cc40b8c05101e319c357c3e50fbe2f2455888f526361adc61e8c59180e3132299c80f11d61abc2ec882b07ae009c4188b4306f2571444588ab156623d4973854f187e316c2998bca90630f5c01385d9079226c447a926325ce153c5138b33166a2cdc1bc95c5106247b2513c2cb119e49224d8c61d2ef6150e1eb8027059618741e48a4d249248b43888aa9154a150ca868618905723ac7fb88170bb223ac357861d07925dec294882b24c6153c1e4837913624a241f287df166a2cdc21a87112e5e222a4d8cb2917fa0fc4b4e91fe90575814526854914f91abe30e88170c5a0f245138a2b167e047c4078c6707e24ec4602816d07ae009c1bc8f91245a10d490585f102c2058c62f888b111a223c2ca879d0f421e7c7b0857501c65e7443b925d028a041c08695ed24b226c402287910f7e1f0c7a088271056001c41488d903560cbc0dc81b711a61abc36c90ca91d7205c4078af924620f5c57b80270596176491a8aed2156290c47a92e70a9e2bac57891ed11d65422918caf90bb22bdc56e9231246e2bb491d88ff115a290c47a931b15d647b4578523ba6322b2a91bc5d9246b498c5215231957e290c47a926325ce2bac576854f121a2bc255cc1670fca105c0c685eb0a365b0a2a4c11f157111d623a854881a3185c068522f87f62c3a916c3f106f2043c7c885f11ec118660bf8618a447187488e85ab0c85488630e92f30c8544f60008d529b4f2cb4598871d161d2a0e29d8a8294db29bc5388a6b0a6a44f45364585801a00dc2c24c299b4e30a2629c64f18a5486634482910e1515962b28aaa9817302c6094c538cb21c2a606c04f0bc25d3a605cc0d0a6e14b46054c49816e02d43844c398b4e16e4a344c2d81ce5b72295cc2d187231242958c529be31e946f8410182020bf2614d0e31b52127486d4bbd98522ef204ac0952afa177401a84bc9713059c5c44f4f88c611947a7521580264e9a048c6cf0d9a024233bc51f0cee123c9c34c0d981a14ac60c51a7a4f2469a908c00f0042046a7acc0b123fa4d5a34bc6971eb236441039062a1bb066ca93505784b609526bbd0dd2029215e284885720ad01360268d76a37700ccaab41d3808e074a3e7c7bd0f9e5efc95b919ea2d7070c8b58651276942eea57926f2be53f6680a90bb04ca3dda723cfe5204a0aac8734da1a37246ea44fc2e7016a0bb2347c68f113e3f62347c68f03da391c7bb468f9ac207ac6d040418d1e01048cb82d522f9437619b900ca0573e3c132902a94a3294451b4b4d855e2d326d3d21121ba127c6d352118932126c6d55207829e51f28e9cd611b5a09946c14e1d9c7a3da41858e1c9c7b0c241908e3ca1cb474c8725201a0423e1c13290d2a3af17841c7499fa3ae267a8f9c5270ad1479e32880049b6725246d951d7a3ae07bc0fd8d60834b19cc10394d70349025e04b940ea3af3e2c6d581ed1fcd0b3e2ba82cea3a740941328f889b6f36dc62351bf8f2a474252eca5d14d22a22129c25b04a546e63199798a36b4be48a650d1a1a209028d7c385264546b609a8362a34f1a9c9c3471b8fa64d343d287e10e35467e04880950bc25d4a8ccc6d911a1092e431824aa1d709ac87542ef809e00bc07a82ee8d2f1a5c6b0820d1f151a5e10081ff1b551a4e34986971fcd462624b84808e3f1a5c38f9488a30b06c43f386eca3071bac8ac516d81e60ba28b2c49f0a81456613a939ca2a3188c1df413b84b604ea37bc6db052e1bdc43544b9829e) (q (ReplayFast.packedGroup 6 0x291a1a1c1cd0685363e559939b14ed35060fa8d4083ff081c10081ff1aa125a677a8d8f1cf606ec4b44d8f9dea552470942fb85f6563a6b8c3010bc51abe3d486ae9ad358549b549bb91be45bc4dd81589abf399c1858e68937700544dd445387a6114a403c2d9100d34865608a728f671ecc8604d05864637e2675c83d03c1331e2099614994f1974331872f1ab10ade15b9256950359745404c7d857e2d2a62dc7b9256d316631b853d0d563ee2615c7bb0f9616fc3528d711eda3cbc0fd8d5e97fb514476949839dca3b4c19b8e9291d71cec83b424f91d62ac20b9d61502e604b497c824f0941162e2c589828d5f1abc1b2416f8f865ba2049c55102de16ec096809282df0354914816e930b26142504a2b8dfe3fc20c6c18d145640ca5ecc74122c90bbe11082ee977b0b8489349b1816e26c24c8c5af13212ece1c68bb28a572ef42954bad863638f25d4c66d22711ece22087b2974b0b1c8324b8781ce30aa5c0c3871cbd2c3e3d191be961701dc9134a9d89fa44ba531c0f501ce3d3c05980ad23690d7e099835e899f16bc26744f58d7213d22a9c62d0aa5256630a895892cf0e244b34a4983f6363a4d8d4d91b4526462d184b292730c8c5c3491991665eaa41ec7a71079186e2d9861a84670f2c11942b7a5160ada486d4af03ba04c498648eb94ee3934559482d87e220b245bc5cb1c6120ae0008efc8dfb0fc4415445985c61bf440c842508b115163118544916b188c06593089147170c554483187ca2922416c4371057222c49c80e32436179c2f294e0904b14ec5764817952a018c52f473187da38ca357c5750ba6394230fc80d289e36ca30cc1650a7a3dc230bc41925b1171609392c509be0362207c419081d150e10581f11d1514ce0008f2489771b7c98b44b18a725df223ec47d23ba1f4a068c5c501a110ee2e6843a88d71f7c7b0407780ee47da21dc617021e11a445b909e87b70de41f88fe085931ea4095838706c505360b29044829329349d88a7c818b2f4c39840778592206c03b8149018a54445714149902e052440d8077018a053447a8618829b309447a861d101e5dec2a788b482931adc062c07710362a2a040d521291a46b203bc081101e2acc03b80818592187407a977a80ef05fc06285430c3e18b4164881b0c3a1fb42ed80772a1a0204af38825083e0f6c0be87ed17a6032c017828f015e0524a91815726be5d4c0928101004a195c3348918829300bc3dd838d233e267463e8d05062a331a040c7a902561b248ef83870d5e56bc0bd949b133a14ca03bc81b0fda205c2a180c52e1a176c164862d079220ac2b5808b00ee12ec256843b0102053c0a4814d083e11aa0a6c7a90fae16fcb5c8a9d10f1020621d80c52e1a0b2440b882b0ad612c47df84ad09760204030881b0fda150c2ed862d23be2f4c20f814d02ae4d7c3eb918d11921874800414d829a1eec3e185bf1a42267463e83191a0910ee0bf8817018a5c34415856b07ae125c53185430792477c21d446ba48611aa415c61f017e206c1ed46af809e21e4ba945338c1e1e34acb446b8fda2f4c23585331055187e1eb80c5102e150c1e480270876182e0bf91de88772c2c235843b121a3eda2acc12b0706055a2a1c5430792205c30f8ab08a870314b8692d9268e2644164804b02ce206c1eb83a507525d2c3168027194a15643059605191503163f688170a8603141e49231105a29f452681651f21150e16488eb114603141e487ed10621abc60240c5902e031430e8a432ef6150c55840c58592187447588a307ae206c062849714c60b2c3f689b092e30fc479a48eb91d60064bcd48ebaf3648540048017009646d2175c031277d0b268f882eb102e30944b888f523e21874164836905d623ac407977b0a9e2c3c5718619116b308408788b4961f1874bbd854f11ea58e40a98107116923ae35b8970916b309c6108c0f183a22d460b472dad1a2b8a164c80f05d647c440b8c2523e21874175881711d60b243e5977b12e223e407b92fb035e06b4a1d872c92e347c41758a8a92634be488e472d8c5625c2386d6fb1da20cb473342c9a3e20bac16480b515150b2647591f1102e1874bbd870d05d62e04498872d070a2a2c07b8ebb05922d92396c2eb23e223ac40b87cb0c3a5dec3868b8107b62a2c2a78c2701ee2c3c396937e961f47c440b861d2ef60bac4988a8b01ee1c3475d82bf0a9e2e9458783a519652c3e2a79487161e2eb487d4b3d85862eaa498cbd91101081e6a28eb9040e3992475cb3d11d647c4175881712620f5c30e977b083a04cc8a6899115164c6c6138ba91dc124c62ec93410c3a5decbc68b8117fa05fc54586b725f62204abd8930967b47c440b8b3d0bb20bac1eb8b8111d60e9430e977b17fa0edc60397bd16a5301e5df937e97fb1874bbd870917b3156c5454b3d91d647c421048eba3e20bac40b88eb184e488cb61970517ae2eac58387131fe92c6e5f9821b17ad1cc63988ceb17b11bbe3778c2694930ff491748eb91d647c41758817149129a62ba90c6949317641eb8b811516498c38488811dbd23ae8f882eb184e3b5c377c6ef165d1cc639888ea94574c2c9fe46c58d8a2cf2475d49f1635233e1f08b16905b0fc4524471786f24a7a175c2eb2e1a1874b8885db102e20b4093871726824b649a39793022a04443e5978d1322) (ReplayFast.packedGroup 6 0x18bc4838537038a1a7449387a120a22532480c461126e255c7df8839188d00664808a23124622a483c80110046007c00c85992a2d240649189a71a0e030c4549079144a258c05b83ed2bda282407189070a6e58fa3f9c9f700c2118475245998b960fc48ed8cb912021fcc3878d5916ae14a4061859905ed2d162e1861307965c82584c26f1ec92bfe204942888bb117487a4925883e0314763440d924a103480482672105079632e801903ca269c331801f04b224cc7ff8fc30552378a568c0011dde3a6c8308eb0957f2afc5868ba307e22e6a55fcabf07da52ca55fcb2b07de2c82467c3e3119d0e7e1ef82f3086a222c4498883248a0e7c31d4aab82da22ea548c5df010e54da547c62111e645c2540c80d1de929ee2b1966a94eb230c92e81212741299e37e83f10869293eb758e7a948f1b34bb74a458b86184c31d88c324ba44a222ccb0907aa1162515c36b2e1d1e9e3ef83cb2cfd0dfe095837f0f5244c43d3808b2a7d18e644588931106491431c839f8bce17941cf49b5acce44acb594981a2ae4afa4b4d15f09e6336a0c6c4170319259e1c491408e870ae43a1874c924b103412f826d208112d625584b50b7d2436ac8890d1f62099c7a9490d84c609bc82048eb822e4fba3a3c27f27391d063a0907320f61cf483e474191d61d1c3a0907e91d723ac83a474da2161d143a591108e871d0c3a6910c91c32a0460548db912a5842463cd051c05117622e825f19b1228e18b8e688d3f04ac34f487f9cf65be412e8eaa8d3f2ebc34f483f907e09a41378eba907f39941368e74907b2d1c70a89d2900f3abc1068d48897718c4534960f0c1a12ec38247f7a99e34ba3a9c8e119111a7e0958b8f06b918663d4812b0d3e371c6bc42c385861d4a031c0b500c5165e006802301fe46b223bc0610a963562229ca8f152229ec55543d99c762eb418e83071c310dd61ba87f6849f179484a4063a3e2018a076c5db108a47f2031c063049e49bc5264063955a24844918807023e172c1ec8ab301da29f4915816529c60ff43ef86150c2620fc45f91db153e2aa417b88870ba614a409f920d152a018c29e8a5f12ce2ac2076c24f100e047c1ec8ab301da101c05f8453153e2ac4a968d21117d0f664918921049e0f6423b91e5168a4e2c5588a7d0b2e2a5430c8aa8900f093c1ec80ed14861784b6a91df1836422c554810710222ac453985c3017e2acc54f943f26b222fc54a921b105e4c643d3840714f91e9e3d485e102565b548988365107a52aa23bc0ed100d093e8f88a77155a0f64076908b017e093c2e587a715661e845398ab1153e100438986150a761a72127c24f017e0f64076908b08ee1e845398a4315622a7c20087132da6185429d88a30d3911de3d38ab2849f093c5264207840e22ea127c24f0f4e02fc53342d18da642bc5d9808b26924fea127c3d908ee0b4423b81890f4e0f64127842501da2bfa127c8190f4e02fc521824f15622a7ca1789010a765b84554447783121e9c1ec80ed211611da168c0ed05a2116a3d3c0ed07b220448f295a307291b0632d86c10f4e4a3233dc67b04b121262f19243049112f623184610979211603a8dd886eb0dd45228401148d1fde53c8a4f07fe29d22cbd64b14f907f60fe91bb0211143e1b28cf319e2394215bc4010e260ada23bca4d156629cc40e8ab088af2e149a2441198b65e021bac403148d0b660fc8e7e8287169c2dd815a81e318543098c4681df043c4da40ed816a0e241ec80f105b21044a0c816724de03b41c591f11032115c1ee80ef14be050c156cc0317ce319410d8af482872acc53b8a7d0fbe1e8452185cb06ea21fc43e884511fa1fdcbb8870f154a0ab454a806311b6050c55481072861104605a83890822297a222c651037e28aa208c0b506d203b41c08a4d14fa29dc17983f5267a212443e8ad114e50ab636693c6840f045c23b88c681e303c405a838914bd03c605a91f1155a02d41c08a7706d203b41ec8381071647c410380bf016a29f4078838904362acc2088811055a50ac7b387352902260453940f195aa2bb428793ed0c2a03c457c87a1254a0fdc9ff88fd0b2e4982078c41110220ab4a158f6708ae1cd4078903a840f02d45588389070203b44868445088629dc1038a72921b47c41c5838101da243452180bf124a2f7c5f38bd117d6534c58e4925924a2cec60192e518c92496559912d149924361c083d91022201422b87e1050a25a2103c2c3040d231ea4e816a8fe3490c9ec82fc8967400c7124207839a081a250c1e71d823a4c67d81f32376355a103cfcd0fe252d4a579009210a0abc6f341ff840e07fc69f820d1ce50f4e2908523091e47221a1cdfb03ea383216bc34305ae5bb486240eda3e203b20efc1df298e565432787a709650d0e16b8d6b03d235fa16bcd9d2dda3d92076c0b501da2ab20b9c1df03ba196c8ce40ed868610241c4926f121a4ff49f9816d07a612840b9892505a209cc16b80ed2c4105ce46385ab27e61024a7f816d07a61f0c0b992130bf240143918461286905ce463926f08120f4c33380bb02e50d0e1c08343016a29da1a1c34323ca2afc05a8a4c957f02fc05a8a668fdf497c3f74a678b96363c8968615189d0d0e1a1838b15a90d0e8f2834307162afa1a1c38906d20e2c5658ac506862be216bc3d305ae4f5a523ca67080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc7be89090de90076010800f15f6457c3bc861d06d61e8403b82b9035a195c0d985e329de1eec2799267003a543425387dd290e454c90b811d11fa240c43e8895068210cc189830f1f66208c51444078042003c0f28afb02ce187403b81ad0366232480285e32e1a4b643bc838d23450ffe07480f724410fee45d88c91a050f6607b92e68467287c03b8049036206cc1ee83bd07b2279c4e8823307c626f4b82896087b306c40d98a1f00ee0f741de804907b227041fd898e87b306c40d9807707ba0ef41f783e513150a7e14f8a1e8677189c2d04335add21f0c721429f836206b403b829501a7187403b86690cae0a7c2ed85cf0f32034a00ec61d0c5a199400e86571002561434040d3a422034a14fc6650cae190c14f8644857706b40d983d91c390a7e27b897a852b0a54697802684ab06c40d983bd10e62732024c6650092195c0318461066a0124225844d00c6009c0d881ad0366076e5a98fd102fe0c2c5a7404980920e24024833b03b60cd41ea81ad035e08e403180270cd206c40078657036606140bf88092d961b4c97784fd016e3f44179891680930cec0318027035a06bc0d9804904aa06dc4f6425580920cec0ed833512ca0a7c17983d512d9012619d81db066a018c013843d0092259415d83ff04ba09ac48783d50cca06c432b81b312da0bcc12a901087ff0cd421e81db00c606cc71c42bb835a06bc0d982bb1e5a3d5419b8f56857706c40d681af03660aec1ff8f43066e3caa1ffc1ad035e0a5c79f42bb836206b40d78f31052e3d12024c665036206b40d78657036606dc1b68cd716a6285c7ab8cbf0e160bcc15d804913150cee19a833b087a06b40d983d782fe271219dc9b907025daa0edc011066a19a43328021001e007432b843f0892076c4dc8335089206bc0d98982866b018c01381b10366101c1de84630cca06b432b840b066a0f5c1ff89c71ed2099443a9028866b00440d881b3077a19a433281ad0042003c00e81af0cae11644c58465089e24440ed89ab066a0cea232c1b1035e2752231c3cf1399118640c8704880f101c205c1b1035a018c0138d2f0cae199438580b71241101e2318063004e19a40d686570366111c22184610bc60f3c3cc8a1f139a50bc489840b080e24fc4ae8a33225a26e2231c669035a195c0d984630886178c3cc84471481118e03180270cca06c40d686571a5e1c14323870a88c3018c01381b1035a06cc7c990a3205a342c184825d08861eca22cc1b103660ef40d79097201a35bc7e743ff87ae018c01383cf036206cc1de81ad0732244422790d887af018c01383cf036206b40d9900d1e8e0c2480a844f138d095605b870a815f02bc01341e58c3a01dc9f741c5816a009a075c88f24ba222c90d80e3255e4c548c040cb802206c49d14061a0ba407c13090ce80470044bbb401f87ae009a00cd2a511f622141fb8063004e0f3c17980190736057c1228a3e80330f3c035401188ca248c231806128b211641ff8019134e004400f893d00320de40e28a1b0b96248c05b8a01120e0f2431d88cb112a281c21a82bd07c2009c1eb89ca803f00444d383ff124602dc00f8a05058a07141e48907004618dc4658895140e071448380230c6e232c44a85c907923f2c3988ded128a249c8fd892e804714ec0e289070c7a0b141e488cb118a22544738023140e24d2011c92300c217742a58477097a1c3c3548dea803f07145114011934e248c05b81c50032018423080111f7e376c0118a1b13e227fc50882c5003e12c2011c923016e018400884611f7e376c33380230c5e41441808019019628044f98a13275a11a497e8ec906320cc2065c923016e018400884611f7e376c4d382c5003e3adc29d853d13d5007e4d382c50cce198c2a68ef907fe008c030862f20a20c04065801f01d6145c2b381e502da0f5c12a8a3c8acf1e941ff80cb124602dc00c865508361ffc1eb8cef0acd03ae49180eb16ad153649180b700c200442308fbf1bb618bc82889a707fe032c00c86630cba329c39790790a52108c2a680f10b3228c450c82c51d6916661f78599058a41b22ccc95b2d2a2fa22a6c3c9038a006450d8a251ca626da252c3eb1fad0ffe1ff8923003244921ffc923016a0ffa22cc0cb13c90ffe331801f04aa117401340cb92460184232846328b2006449180b70cc619540318707004e007c12a80cb081a204448280eb194d032e3318063003e095400c8923016e1954383802700c218bc23080110cce008c1ea817d030a05fc8be830329fa032cb658b4f1fa2204418c9112838b006449180610a9e23e440796d0803301842a683ff038a1fcc00c8923134e341c06188a920f202dc22c89db12a6275c20289070a6e4fd4af64459924602dc45480610c5e0044331865500c6009c1718d290e1645f469783d502fa061406543ff924622a451a41c58032248c4549079038a24ec22c89da838b1fcc00c80611246269c45490790aa218bc23080b7128241447df8459084626bc4eb89d90a6e43e41ff89528033248c7e3870f115241e42528461003227c44aa89fb0b3220e449a8fbf13dd006621380611246269c4549079094a18bc2308019038a25144b19051016e3efc1f6842314323bda0e2c0191246288c0e28fc70e1e22a483c80b71201071600c80611246269c1f78a230b923f1c38788a920f2) (ReplayFast.packedGroup 6 0x47f232ec01111e5195600888ec8c8f0044929416b802205aa322c0110fcd18e600891488c4f0044335402580220092271c8a709c5177e44b89d327722d1a2e7d4cd230d16861c585998022003cbbb454d84c215346bb81da8407195cb0541ed9ab63cac0fb8f4483d709bc0f68da503d635ea0f6c20303da3f722b3c5671f1643ac83145678ace09a4137907a8acf3e941368f5e8acb097c6ad454d84da09847dd451180c64e7227fc7ff1139139e6378f72897b018c3fb8026896306ec5be436f86de0db41bb837b159912ae0318b7f004d05de00885b70b62014c0bb915b0049128e41895bd166111de1e88b6488cb119423b8321113111de771832d1cd111ae23584a31abd11ae7008e03061237e2232c8c71c21118e342969e88c35964543445988b232fc68983171a01116622c8b8b199d116618483231a1110f62f087d682070a049e2843d00c6040c982817f08b1117e05880bd087d1166031802708b239947578939064238da22cc063004e116412e845f1272407222fc25d064224e4716445980c6009c7348df9064a35ca081c6e10ca24f140b784fd09e213fc21e8063176a009c1ea817f2d9653340b78103101110f69e28063176a10f4b3a844d14162df41ea9596887f0044498443d82de13f40bf89288207188c4ce810288174fc41d192c4880f112c1c743ff87ba018c013887f07f739ec1318eaa83930c64771416f82de018c1ea81c900c6009c00084e71e4a018c0b797b307f50f7e33091c70f310f5e1eb83df211e0c6486643fb8896139c76f817f09ce56041928e0e87bf0f5c192830b21610f5e72d8e41061a392a1e6c0c10ae2028c6938d24853f018c1ea80ce82df0f540b741db97d21bcc5ef416f879a05fc0ed806302de0b749cc844d08920f7a0b7c3cd089205fc0318027053e06dc0b783fb07ad0f7e8b78b7c87af018c1eb83df01e633321fdd16d02a50f7e1eb80f325810f5e22484e700c6009c000957b15890f36031802702de139c659429f89ce0a7c73a433589560b3a15dc3251ea10a7e031816f0002009a12ad09d17f1076e273816f04aa076c22683d683b7018c0ed802684ab018c0138449196505be03194ce823b2cfc3798b34819f459c050817d030a2e4a036c56500da033c29a8a9a819f01b454c40499232470a00ec0011e21005e3d287a90839003e02489e1003a0f2412a800f002e2734067893f023a05bc4ae829f057626fc1b58123275e10d48ec85c911261bf42f389f5248a28ccaf8863d0fca280c45c852d14190a7e0b681b103660f741f88a3d146505be08e80cf127e4b6417a83dd057504760bf801c819f0de40078017139a00741e48255019e2574a0589b92ce2299c51940cf802e273400e83c9001e06bc0d9811d14ca26e420981330f520d9a00bc01d0792003c33486650cbe005c1c8816f127e172c9d88379073e25744dc863302ce034c09980cf0fd628cc91287df1ec226649018a15020e18543cd880114060b3c266968a82df007409c816f12ba0a7c0bf82bb05eb049c31985750baa543c7df91e302aa117c3db84b482df0f8c0b742bb803a0f240078669035a195c0d98799142a0aec404401d8cd206b432b81b305ea00744e683cd12ba4ec419a893e879b0bd44e6801d020e09541e583cd137226fc3d480d3026624fcb0d8a3306f20f7423543cd879606b40d781b306d60bcc8518fcf1ed2422440687cb1466426c10d81ef127e0e344bc4335822e1e64681401d835a06cc19a801c85eb003c1ef82f52c2a0f7433486650cbe195c4ae86fd079a009c1e88437057a268a1efc2f52c6e1f7466389b92cfe0f4401383cd816a248217ac08f14650aee1b49224817f02fc013425584aa003c02489cd0576257451486350cd2199432f86570366268c17a83c9011e207c519872f12a21c4c18390b285eb0b141f6816d036206cc4fc84371466224c51e924523b6105440a911f127e26e44fa8a151db2177ca878117124228349b280870f8a4b2215dca290c6a19a433281b1035a197c32b81b31c4e047440f89a30e5e0fbc38990b31f6a43f418784131ca626e212ac00f0cd2199432f865704aa28a44d183cb07c20aec49f85cb06f24aac1cf85351372283449081332a850aee4df93470186049c16283e107960dac17984331116248443d88831156550c19e839b141a0aac29a85110b2618e214fc3dd07be0f841f2829f25b2250a14fc0d3130d09564ae93b107c624fc0b7c16f137d08ce73d8ed3062e3ca20d1c245079a40b20b7c123145504760d881b31c4e28ca007c00f143d034e3d881af036610640998366811f1f94b1b401d835a06cc047400fae26003c00e408f857638ea00ec04913c1003e14f8a1f046628cc007895d146608cc50f8077053e0ae400e8379035a06cc21c80eb020e390c0b78e3a803b0a7c50f82331466003c03b8049035a06cc49f8cc50d9200744e6816d07f500761c883cb083e425c7c38911062e1f0c86b400f87fe101c010800f03ca2bec00e8049035e06cc8af8779137204cc3d4889f070a0d8a00ec021001e079457d83ff080e457c3bc80770c3a23ac0b3804901a600743e187b50f7e01dc12a836b0f420ccc15c8665035a068c00781af0cbe06cc00b841d113e1cbcbde9637047a346412d87dd011e12b490b915311fa240c08e887d112a0d04219830f05ea)) (q (ReplayFast.packedGroup 6 0x924e5c11723bd271e04e8662925f490c46f8d7884b7096c497491984b62462067c25b019d270612d97bc937f096c5bc49bd84b636da0c6c25b0319237612d88dc8967096c785420384b6080a024c25b00910a7612d829c804f12cc01344bb84b612ea3a9c25b0ea511162228026920b2414013406380c6009a4dcc25b18a526de12d932a8c3f096c30f498584b626124d7c25b180d26ae12d8a68934f096c8b549a384b633324cac25b2931263e12d8dd09317096c5da498784b62ef2325c25b0c9523b612d88ec9307096c7a0414784b6051a4c0ce29004d25ee12d8ad88153096c054497984b632c24b9c25b16b525b612d924a92d3096ca67496784b6265243fc87f004d219e12d886692cb096c56d496384b65eea4b0c25b238500b612d802c906f096c41b495d84b651b24adc25b2e91255e12d918a92ab096c9bf491584b624524a9d5cb004d253612d923e928b096cba546ed84b61bb24a1c25b2d75250612d9384927f096c9e6493b84b64c1249bc25b276d240612d8b7a91f3096c8ae48b584b6557a424c25b19c11fde12d94b88fe3096c8bc47e784b64c2a3c0c25b22c51c2e12d87808e13096c9e7470584b64cda380c25b25b913e612d84f88dff096c8d946fb84b646aa36ec25b239519a612d91688c33096c8b0454d84b6452a25ec25b222d0a461488026837b06f401344ab84b645f2149c293004d0a3e147802684f709ec013427f84fe009a142c285004d0a361468026817702ec013427d84fa009a13cc279004d09ce139802684eb09d401341c384b6070a172c25b05c90b9e12d82e685d3096c174425184b6094222cc6fb004d0b6e16d802685ab0b5401344518e02009a21dc25b0e15095e12d8256837f06fc01344258dfe009a1dfc25b0e090e5e12d83be85a70b4c01340b5884a318c2288c2515ee176455892e7016a28a434e8b3e816b176447a86b70c3a01dc31693b1189a30f4602843b02da02d41ec8c5f1eba009c1cb883e88a3318c07cc0f9198902e605c8026884b47c463143cd82565e841c391df24fa18621bfc3d12b1103060608c2481f3030400780e5184a03e45f4913123be19a455840f9ae2203e41e88027016a2ac207cc36b0246315c63340c1871620442d0806301823e049af81530252003c07c83d5285e05b49eb83510bf200bc384955f078a12aca5c899b087903e60078f81025204942db838b02a600bc0b580f9116a17e40b7818681f30e2c0a98f81005e4d7c2f087f7030a018c6038b468183204440d80c1001e045c08a838b0b42018c2f0817f02f206041bf845117d20ba442286630146028499887f101f24634acc917d109103e6031884506a21c242d080270fee1f9c4b380f908a6426412a83cc8183003c1c588111036018c01385e101ca0624220844701821094a6787a92262301c25e8cb5126a1c248908350818306040bc800f022e04541c58063004e178493880c101620d4443a8075217a11641408bb50dba06ecb3a900a88b3018c01384ab19921444ba492dd0ca25ae422c40c18716168403180270bc21c2466680c12abe12ac0518f63180e4f3416885bd0b5e16d42b88453284a5d846dd89e904da1532072cb3f268e003c06c91ef01ca045408889071859036606c8c2486a302f447c40d981b22cfc21387a50bc218c495991fb25b21fec0079347024e0d448f18155071a039c0178c2d12e624da1a8d347013a003c09381670d0205fc92181810cc6186c02585bf2f264d0444f8a5d0f86240206cc351084e2d045178127268e207c0f28115022203646169131127524f603b950f1f7e045c10389692dc90d4659f87ed084e0d4449dc00f12764d1c0938633103e178403b81e5022a044404e8907004a30b49a097930f861eec1768a5d2d4e59cc480cced19ce0c4c67f4351ae12109c3f6893b268e4b64319800f103e01dc0f2970d0bb60454088809d160e241c0128c2d00ae4d041c1835105da29744808cfd19da0f2c5cf871d17f524ee007868103ca207a49cc1270c66012ca3081991d1e005cb304937a576467a49acc87126a097c12e8cc2926b33b41318cb6926320fc7588e65238a098c74a492f806e05e48d493129253099c7ff492788ca45bc2354923800239d2125c8590495246605091511999245e0c0958c907f20fc7778e6b04d63ac2489c7a9026a0d92008c011152124460088a8e81db0044076490f80225e7a484c0111301081e0088206920f0044a1e4905802235a22e2c0110b89020600880808d8b00443624475802211d2481c011234d19de0088676920300446d048f980223d62479c011288523b6008918491d700448dc48c9802246d2463c0111c2d0576008815c915300446fb45538022154a267c011099d036600880d88df3004437c48998022339244bc01124b5219600888648f5f00443d7487f80222b1a34cc0110d31217e008885e90eb0044bb9487380224be2411c0112bc51e3e008878e901f0044abb47f7802240023f9c0112e2919be008866e8e47004439147eb8022424a3f3c0112cbd1f7600896f48d77004435d46bf80221afa3d9c01125791e6e00895b881fb004407e47078022401a365c011214904d600881348d93004436546a980224afa066c0110199131e00884c68d3b004497d468180224d3a335c01126ad19a600892688ccf004493d46638022) (ReplayFast.packedGroup 6 0x3f7c34f8ab2843b001c1218391084e289c0e28a7683730c9488741ab901a2742022c1ab00ee011457a408b868a1e3a022c6e9037244c41c3812b0f52178400383910312109c21086310aee01141b1804f0116529472a81e1236e193cb5c408ba26204ac3d4838706c6013c03b8c630c62178400797a101160874111821712d651f48db8b910ff61ffc33182f719fa22ccbaa8cf485ef0d6426a8c72808b06e400383910312109c2108077008a04acbd08aac808b15dc3189131070e04ac3d480450222477a022c99d0bc245bc18180452d9906e61c3812b0f52178400383e3072201dc5c08365133a1a7c0dc8e511a220ddc52d41b982560e1c3d483652262001c1c88b810bc2088c8db88df23bd06ae9d8800682c701dc556416182fe054a0a2c17f08c903aeb3b8362800f03ac3058006821b00cc5df84aa81d7090c32e824314ee03ac00f80070486003caea8be50c26170c12183c91e6e2e62075c24317a2001c0a28a7d0f6204ac31885e10aee0e1cbd083cd021a03ac1bb8363192639420a2cc0914fa0f242e48a6706ee001c086824317a104362f0951916bd03ae4ce83870bc204ac89891df11be565c022c43d0ca61042003c705000e0114086863d07da03ac5e1410d95e603ae022801f0792170c3098f37148a2b2a022c24300ee0f240228ad317c6386c5cb811f021e171c00f82bd253d011603b804518c6007c07583792b8a223c92e912918b903ae03b8af4808b59c4022818900ee2c5457a807707920de421a80eb021e3172022c07718c9001e382807705ee12ec37d80072ce254a2003c7050df612ec17b800700ee0bdc57a400787920de421a888b01c657b4447925d111a21dc7c8816102c6047c12180770ba659c45108a1d18ca007c31083db1bca03ac2ca879f0f3a041c08681450b1e01143c88007104e20a40d5832f0372234c38c8bc48df70bdc374c2430cbb01dc5f344bb85ee090c03b8be700ee0bdc57a801f00ee0bdc63183790596109c00f86210ba61d4c0b680770aea134432e881f0f8618c4aeb841509763abc67186e922b1197603b8ee51cf60e140db8b7289a3174c0bf917085ef0f2432e837914ce047c31e83dd07da2f2c3f284d10862007c0b68bc90c4218c41bc85cb001e0f2416595c5253e224c08392450df60bdc29a872b17811976310801f109a2be41218ad5082a18c42ba84270ba6197425d8acb20260fb4415484d87920fc437e84372bf6007a412d1870d0e10ea32ec62102da007c40696710cb91c1656e85c90c7a192e1f68ba08c7b0f242e5811f06f2473a121c64b0c7a090c00f836b02460fa419983c928164ebc91284350b2a222c43d8341001e4fb460095d514f9192e1b5812307d25c3a31ec36b02460fa4b878243003e172603b8c0286ff06dc0e68e6084870dfc325800f2baa090c1b5812307d20f249d791d9086a48942e485e71126491431e8529136230da325c3c90486502c121836b07d20f2438292250c951c161e4836b0486299c57c464b8e0a2bcc325842702da0ccc3108825101a1972412c37f04860dac09183e907922bdc8ec84350bce224c92280b7104a18f2382c2430792502a32ec5d3001e18c44a6934d240a1c9432e464b884e289a1bfc42706fe253442f82430c960f2442685e702be0dac31883e92e4248942e0870515510dfe121864b07d20dfc37e8ab290bf090c1e4940b1485192e121864b057a0f24a058a368c97217c16382b90792090c1b583e9275e299c91285c914c22aa454b86210c962eca42fc2cb057a29c4b508ba48df7174c32e917088631e949b74243915e109c03b8c65129a10c412184d1901a2012121c43100ee22bc5e282bd07922ab42138c65129a18c4513816d06d60fa43d2880b08661c3c445888f10de497437d824312820ad440081cd18ba2dcc89484d115e91bee03b8aad0862219c1f4882a886301dc4578bc5155a31943188427144e05b41b583a50862217c62e86210ba626ac6718f1b00021bec48e485f8862109c4578077178a0af45568c65129a18c41b583e910be2bd4894929906fd217e03b8bc5144e0ccc2f084d116e602dc624898f10bd134600780772f424d4c1c685b10252049408a818318e656bc331817718aa13440649135131e37ba218c8af00ee31942138bc5057a0f244a6836b117210c462a48af8f420dacae746c18c9e1b022bbc80d0aed217e0f381cd05ce33a467c90a11f9115deb5087a50c62178400788af02560e1c9508d7910be1c84aea8577188127564068729208d1c1608b87048d3f17841c391df22625464088869e93a31ca43f994329387172c95841a1901a411c0d09147264e1ca44e148eb820a009202bc1190aea1b2c464805711d5005e2de80172239217e3d886310256003cb5085e1070e217c40693550e4235e490f857713763952358c66d0d2a07ec358492993a224a4835825f205d24a6136892893a3434c810826120bd1d3634488dc8e8711e47ed81d48e831d043a187490e99221e341877e8bdf01dc61145a1816e003c310817f121e4b1420585a124de5b7c17f85910ca645ca2d0c17f001e243c20595de874302dc59a8c4f00ee312c1e485ef182e018c2d083d515da2fe488a8cb923b6059444383a1177517be37e83f1086a0de41bb836b15da2db42f78bde939b0794099914d0226046404e915300ae))) (q (q (ReplayFast.packedGroup 6 0x18c66c806321ea018c1338f18807b00f4152c039226e018a01ec7d7042614fc223844d00c600f418195730c320a92181c7d705ba018c4ed80630fae084c227844706ba00f429f844d2ae60c0c3298954807b1f5c1098227088e113c0318709007a13e41ae917501fe210423c9435023513e629f8447089a018c4fb84f9077927de223853f00c61f5c109924305491f5e27d80628a7f27dc03144cf8a7e133c3eb49f7a2b219444aa49f38a5201b489d845292633a8477582631ce10236026808c91a73e7c13791088d1f39c4788826f1dd507deb32835083db24c490041eb91a61a3c0f589ef03da07dc1338f3893e343944f8826704de3d2a4f8d03904c63e824f7cd5b04ce359a4f6c0011e3127ae75482631cf127a681e90f104c63eb2286c96902da14324f3c0fd03c9279637286890875250e4a08943238209424f0c6e51395276e00d800d1861276622e89d904d2097c9e28e6293b33a5413193c51cc9142e2858d0a926324c413382631f2924c67a4826f205d13e627c8653037512ee34284fd0975228e5bf89310ee21c8e1fd8ef48a174f142064409a7e649bc0b380630e46102457f850b1309216e1f584391116224c90d9245243a485a423cef51e4a09bc73d47ad8142415a2cec2951992167235dc0ab283e0a5233bc37d10b5167614080a120ae0e5c32888a312aa32da286c187006e22d2265c8b90c122034394904b0a3e30e433b418f899614b41f680c9108e063ca50859d0a19134e20b93fc88eb134c2ba85d123363fbc3d684750d7633724ebc6152e4d27460fa9118821b21340864913aed6244a06ec16f01b9033e067827e87bf19441ef45978036165a222c2d50889161601c8584936b0e1c4da4339a0060a520fcc1f90671226604396068093012414940d381a622624bcc84d12f101560d78054937f26fc13c496192c20a4a4e5d05700c523ce1a593ba80f301e4037816b030e04443d941b383661e2431348bd8d02049c8a680e702a91bde13086f68f9f07d445e44f5801e13d211ac2350f9d19de33b88f2936b088460644cf8b6a133a393c0c90e3a26d235ec7270d7926ae1f287df06f2043c1e58f6086ab00045aa8cd9003a0d546e7497b88464cc24b9c657035a199421d8d2e92df041c0f2496b9b0235724accc8712b2097c1338cf892b333b41308d1692531b44113804109812476062892891a73f644698f4504de406a469c26304ce3dfa457c8a3196e332c1368cc29147228c134826f19f1228e68b826b19d922364b78c871a2e0994661488792821e04b67487792820e5c2d6897a90eb21dc44388751ab9221e135826d1ac121de6cd8d6704d236b243ac26f1b211af624786bd264921be2559137110d015604e80550049217e8e39684909b08acbe4439f87960e7a21ec7a908790c26184884d1cf20c2619183091da121361868e668763289c1d88c72908f038c45f884b115a558c2c992cc906346c49dc97749053321464a83091921209e5fe8ee48fdf525464e479f871a10f23cec13302011cae3e991d70fa11c664068e7a8213079c084862b029e0e3a1f0c01f07c1128e00f842087c32afc251883107c2001c58b470da92a348a382cb39000e308237dc7c30d3d1ba61a381728d3f1c346998e108c7b343466983171a6917561bc8e228b9317848f145959dc6228c761458f822a198cba988748aef29d496f44d59a1e335418b8d36875b0eb49ed44bb8f125b2a23dc6130fdd11861a6838e879b2c140038b6486770cec7ba83cd2169109e062841f082343fc7cc831721510f8e87f8f99065a395a1edcd931cf50e861d08fa31ed60c6470f43a1874242b418a8e58879b0cb472243a1862e0cb471f432f87420cbc23043a1950e14ec544432f87420cbcb248a8318290cbe1978a888743318c6099649065f2a1c29a8a84843b001c59f415daa8a14d46084045808a11241448001043a0b4c0e0832f07560572197c1c1065e033c4ce8363990631d418a8c8e865f321464e81b716b90b4e14482d300020bde1ea896885a70a240008045044a0e141698a2702bb0bdc1d8821d02fa0614007828922b2250432886590cc220040ae8799190631d41968ca885ef321463b831519210b4e1d58972808b0a2400080450512090e4aa86510e8d08761d291a48357001c58f40dd9102001c08e40458512000423583ab12d1001e06e80450792001c1f182d3244a0ddc30985c32e42090c10e83910aee44c4b0280852bfe2dd206ec007008a0b4c88f88bf01c6184c1e483e30b865c8415c93b1048605940078acb1e7603740d58a4285a70cbc1bb8007276208741b182d313962b2a169c427000e0e44513837727620bdc5218ac505a60e8405c8aec8743001c9d883c902ca290c1218045001e18544ac8f3b03572bc40d58af685ef18841bb836904860874003816507c60e4400783c90256575408b85d52f2e297c8a191450aee1364b0282f728410d8e5798b7102565e84554432f800e01141f183c9108e10d430a888b01c60cbc1acc0f1016e2aa2197c427000e0e44513964527620874121800f05ee02fc57642f78aea18c4aea950f022e3efc2ea89fd12be2a7c23d868b099a123c248864702d62002121c2f7043a001c1c8824285ef001c1c88189084e108410e8045079248aca72861527620bc41d08b811485090e0c484270842) (ReplayFast.packedGroup 6 0x176c316866301da163c04082a500a252b4301856b0a4e13fc8c8969f236d171621189c112f624722dccee71dfa09bc73641198c42002408c85648b5310143934207aa1e3efc10396e48b2b04548ef4417830a02ec55c8a2682ef1f9420b912302ee5b0a2b2c187282e05aa2a2c019156514fe52b853714b514860198f5a8a272034b814501807226da27cc1b70885098e8e989ef04de098c6c644c785d235c2241cd1d19a609bc698445f87a2596a22acf890ef23e4a227d02b13d111363bb87790fa503be30980ee888f39d40bf804488873eac79f81fb1ad5110600c8a8c8813003c44b83870e550a76310829c87ff01dc00c8aae87fb3ce47d281fb1acd0fe601e8944829b30845f9814d165d0fde5c288f70fb10ea652a8a388703303c19cc3cb17ed09161e58adc82c7058c19c421b915a144a0b1c6eb0dbe0a5209fd75d1641005e2e9801700ad01ae303804d02d5006600c813f241201ac526413f80320f5453b8a8b02c604fc1e48a65148504fe00c8163001e0f240b6801f00d604fc5269709024e4b649a38a7707ba0e8c1d480c30f420dacb018a730866394c4458893156222ac90d92451bbe1fd4552870f265a05c433185c5152a06742a28a9e827f00641ea8a8a80d700641ea8007151500661e4813f14fa00640b2806b14ed006609f8a77149a29f417983f707924a9447d888507360e04122821b027e28dc3f680192e0d0e0609f87ed00c65c1c0318a7d04361e9c51d413f94fa0e040038a4d0fbe0e041f2813f1552058c5c6860b148504fe09f81630792289c1fc82f514865c7c1fdc615017e2a7a1fcc107022e0fec5214381951604fe0b18a7d24de29341fc838102c649bc52683fd00c6003cb6a86210ba6290c3a985cb2456047c1ff88ef1386185452f8529153e424409f964f15610ffe1bd81b71ef211047c243fb87923dea1f9c36b29a90f4e1e982850b5e168c4d743d3850a08942fa81c10c0e25940c34375852e011c4e8435d815e0092180c6070c0a15e42bd83c3078a104c18043098cca10ea174c24901fe178a0b7c3090b29014e031805302de0b8c89a420389821214338848d0d5105be101816f00a611242278ef5006e55c49e283fb00c5080e0b780530892110c140957302de014c2248063226a0a0415c93c51145014e101828100a5080e101817f278a2ee403141eb92d609a40f542038502080a12dc347297d080e0318203278a35b40be81851166173c4b0420382de080c9e2844b07b5080e0b78063071223346b641eb8aca35720b7c28102de014e9e2805282df0a049e2816f07fe11520b7c16f02fa05fc0c281eb1166258434283df230e4ccc2da939483d74f140a24053807a014c03181d793b22b42029c0530896035e40c810280a700f46598062807b035c02982e300c6219c0eb805323e20b74171803d088e113c226806301e603dc07491590ca219640f586d50f921efc0508969016602dc0b6893702da15344a081b118d62004a8d91a101fe09220f5c063014215344a083d312d202cc05b816d03d631ac40041eba32a1304295868e83af014c01e844f089a035c031896905ba460caeb85de81af113401e805305c6018c6248b7e80a700f4223844f089a018c40d81d706ea13e406b881300a65b0c88e85ab0b7607ac4f881ed136e114c01795c283db44742dd81670c46133497687f90bd507aeab6820308bd014e317805316fe55b41018623099a02f4b2a85210ff216b4248825b0cd5014e174862f013a566c3af95272be6014c4d18491047a188c26692ed02761ff444684830a01035e27c837503ae00f4227844d00c6035c0f582df03da0274acd875f2be614fc248823d25da2f345bf41ed96fe55b426696550dbe131a0f5c375007a1134031835d05d1035e204837503ae00f4223844f089a018cb6192d924de035c2d482e9170e42ec3b881ed03d60fca2d4c447223a16ecb6184f903ae0b7c29f845f25da197c332872e8a7f0b7c27c8375103600f42268063136e55b4017803b23c2114c4f844f98ef20dd401e844d00c613e427b8b7e89f355b45bf440986ea075c40d803d088e113c22680632c2a50a41de8afd2b064f5c3c686090fd200dc07e80ff0812131c3bc84f92a76554c058802489f31de444e88dd16fd131e2908523091e1d943974409813a1d7caf984090eca1de4b67440985d21b2411e4375889a018c4b4840900c602842a681d70c5e25044b4816d089a0a048c1881b007a221c3bc83752b360c0c48c4375aca654ea1aec77116fd075e408881903ae206c01e844d00c60d742b6806d0d1d0d7631180b116fe31ac1cb83039946320c1378c9683af206c01e8447089e11340318771050255b410184f705d20c0c55896c30e66018c0eb87151de20d745258aa114dd075e03180b1017a0dd409a89132e5a075c33580ff00490dd639984c709f20dd486a44c78e66131c27cc9310a6a14f45368713154d131e263826306ea40c2263c3751f2d0d766eb82631bc10c0e070975f08bd0a9e9f88907098d0a96b32866281b716a42dc884501b6149a113c95f149900f6031853f0fae089c152913d089a113c223853f0fae00f415283030426018c1ae84f904ce338c746806304ce1364420882b054e24b418f97b5220d210623c806289f30a94031844d0a7e43d21aec53f054a336403143038452)) (q (ReplayFast.packedGroup 6 0x170c3d283c9163a2934043835b02862cdc1c68535160a4e4c16688c11196231435a889511ce160c7c1846707ba2c64260936f003e155c387811d0ea10aa659d86130f4a18dc46088cb0d6a22542b98791057a1e7c58e8b05059a31647c1870f07ba10c458c42a5800e0bcc0b880cf101a0aa4083800700ee0a9415e879111d22cea154d1df054b001c5a1800700ee0f2459d84a5163905c60b8817f101a17849a3812725b217248ef82d082e3003c2f088bd024e4b640678077103e036489187ff144e0a4c152817105121d020b8c1270ade15c499681710cc6500a152c12700ee207c8918a2705264b643ff87fb0c2e1e9400785e1117a4d1c31980cf215e0bb4a578741054a46f415481552806137c256856d0b7e15ec45442a9892e0a4c00788bd268e049c0b386330272060c0888115029e186c48396c10b7e18ac04e8d2b01be34b40218cb718da215467a42a5801e4d1c3e185c9013a0a920a1c08726ca49f40a1889905510bce00382f31672543c3e1859914990bce2f0800f117a04fc55442a982964fec3ed91bc83232a2c0c88c2700ee207c0bf82f5165e308c00780cf11e257548ef8c0f18422f5c20181230f4202dc60b833126b2067494790a6832301dc61180cf101a030454581910a6a14f460e835b181d06460bf8a8b23be2f5c9a98b6506da003caea8c2105ea2cbc03b8c2307924e4c45f80e310f6220c1808bf307ea0bcc0c8839b067a0aa45d54301801e2a2caea8c2100ee308c9c988c110da05fc9a98b65101a030417a83c9003e02dc06e90b885eb178400788bd15150b460aa838d001e10741d187ea85930de40a042c38b960e7a15ec38708790aee3838154856f324463b83191955072676181c91c05093e1d589be8423084412790b1062a396a127c32d062e3902108cfaf1c420c647b741b99b4a36f41928d3c833f06e47914199ad2a179c127413b82fa0614057813a82df007c03180cf001e0bfc17e8101075a194c32d86610f1a00543ee816f038a503c0cc416f85fe1e2cae9413b817e5782067c7bf0f96033a081c17f0d3d033e08180cf051e05ba081c7bf0cea05fc06787cb1011033e3df813b08960f544ce8103137e05fc10880ce820704ec081803d0896018c3df8675033d0ad65708007157908b6147814482771f2c09d817f0f7e11920abc1570256040209dc13b051d07361bd837715c504ee0e687cb0f721f243df8a2707560e8c218813b045a1efc3e5895d028908b64d7819e8423084468a8cd1064231fa108c21106460cb463d421198f20c9466041e580260054b568256839b1f2c3df8145051e1a0c03b94c10385067e0bf8b5305762d3a081c44b0ed2040a0adc51d033d01a6b0280691792054616581c480d3581415e81c4805719b43a48695008e00ac24e86b111aa235c46c8859113620d4a49846d08de01a409084dd23d104fe08b82f48253184c2e1857715c5043651383ab196503e61b5929681db08b43f840db821e290a040d6a726e501d600791a102a101ae21193b922fd014630e8077001e01ac03c8051151501ae007806b198a176c31680db02a625fc040858e80a3003c07c806b0c3a453cb88807700f201440b6842108520bb403a807f02d5014630e8077001e01e407c806b198a5c342ed97110c5a2c2c040866301da013c8aa842908460edc02882c90b1e02fc27b870112b1020600780f9015e02c4028808081f301ac2ed971102ce079496b93412eae24e44e3406b85a25c441c68387198a1f0c30e914f01f204a4aff83692e1a14a4086815b00d604fc5f581cd07ce3e0c445888f10f6218419e831705e6084415a86ab2bfa020209fce530e260fbc82d84330b36222c44888ab2436239ca1682c31ff101ae30e914f071a0e1c66287c3001e5c44a8780f9025257fc086815b05a21eec03587cb0bb601dc31689a117862f2c4d28b990f261e841f58f831116227c90d8d9119da418c34b87f5214207ec27d93c50dea3f22086c2d12e220e341c38cc50c3a453c00781290f7601ac3e5970d0bb601dc31683d1079602bc15a813f021a2e8215ac61d00ee02bc1689711071a0e1c662914f001e1eec03587cb2e1a176c3168c09021b05b405f8953038a227c05d814b0cc607fc086827b0b7e0c044bd413f8c3a01dc09483d1015e0f2c1689711071a0e1c662914f001e03e4aff87bb00d61f2c1b4970d0bb618b438983ef027e2f4405f8953038a227c05d814b0cc607fc08691970b7e227467e413f8e26495c0e682b7103a23f447f80c310fa21c49a3833d056a108c71a813e85a35c441c683870c3a453c07c812916b22ddc5a88e5307a2071452f415b8bb601dc83383d905d904a61c385db1516498c04081c480d7176c30e80770c5a053c017806b030d043600a8491234215aa040c61d229e03e46628077226a020406d810d071a1f2c17384fb0ace21d42ce820d145a31f2086c00f2e1a176cb8880770c5a4d040a9815b12fe0454094858f02d602842e240db8f764d12040c61d229e44d4007893d2e1a176cb88807700f243cc0408039109a13ec255810d05a201d444e85bd26be15ac0b5866302e21714ad780da8103187403b850d0529014630e914f2e1a176c03b91310f521d7c02880af014244d408689c10529014630e8077001e44c403c91df02220e1c3d4812b0b2a24f48a78cc52e1a) (q (ReplayFast.packedGroup 6 0x1c5d340cd8032033405e80190085029e05e8019014e010c066c3cd059a2cf2053c0bd00ee207c318829301b21f343dd84070f86002c0678eb91d761a54336828f1d7e322c1998fd31cca0d244a3832d1a8a37fc02680a6817b002c00c80cf101a02f41f084a31df63a1c75981f5079902f606c87cd0f76101c3e1801908c20d4c37480bd00b616cc2ff860125ee32ac6489495062e0f1c13c8c84817b0f8464d405b8f9a4282022c0770569010e10e8c2480633aa41968dfc80170a240bf818501ba033c06c8019144e00c400587710ef2011402d880d0f821ed405e85e909f60b9400780431cd2583476f82650e8e321c66f9017015a02cc4cb81351e4d010e06e80cf01b20064513803100161dc43b28779008a016c40687c10f6a02f41c8836f05f603343cc864f02520d94675918f00860d52094c0d9008a0dbc172800f0f3502f63cb80bc819b03341b040bd8c4215d427d82e502da003c05b80b3015a03cc05e976f098a16ec2d9963d20260dbc734960d1dbe09944cb901681bb011402d84fb0289016e02284fb01b2002c3b887650ef2011420387c300b503362d885b72025029e0c182eb09720cd4923405b85ca289c0b6800f02fe03a43cd963d0f66010c1c8810307560d52022c00b0ee2011402d87c302fe0b4c2238e0f065a3c8a02dc17f05a6111c76f83211c1d011600587790eca1dc401880d9019e11e48248213044a24a40bf80451e423bf45a48e8d2af60ac4564400b8062289c15c80d900ee0f2440f84310e1e43cc173886702fe270405b80b301e60b4c00581b52f6a08943a182712af606e44368af711ca1d3c3a8849f15ca14ec574400b85ce002c0bf82d321e6219c491805b221d002e03b8a27103e00c421890f310ce0b9c3f2863102da006406c83ab0f022504005801b1002046c05b80dd014e08944c983d680b70c841968ce30f863c8a018ca27074605fc018805b008a029ea3787c30421016e27d97b5044a0b4c1eb40318ee2312414540198062016c06c8129101a0da40078019003e107405380bb01990066096803100b620341b4800f144e00640bf840b121d00661e48aa9151600641ff8ecf252d04b602d87c309a104a60189209101a289c0e2854481f3351c69f83171aa9029e2208a4307fe006453f82c314f1020e36d87ce80b7033c06c803100ee029c07c81290106016c09981670792066c1ee8af515c64894579405b944e1ea409986330ba6168416791b70f2a016c096940f229904b63d48fc10266003c05f8475017b05fc99991c6810703e409980830f5204a431980bd059e033c2e991b70f2a00c451382930b4218840b3914d0c3655fc373812d0a2a0a243bf412da81e016e00a805b2a3902f60948083017a01dc2f78c5d00ee31944d58c02817b04a4513829301f204cc0538083019e0f2409680b7223a0f7405e80f12e3e3082096c129144e0a4c04180f90266029c0b380cf0792066c1ee8aa9017b3b7476f911f23d6489445f879313c6309c4ef921b0dea02f2094d20901f3020c07c8c2701b200c405380f915c604a458d86210ba615d4319801f0ea6404c7348ce31d321dc412e8eae825301dc6118bd71706308207cc0a7010600c406c80f915f201dc6328beb02522e0c63041298b422aca07cc0f900ee0f2409482ad17ce007c1f587a10032024c62a8e77178904a61e48a65003202dc0498bdf17c2031c5cc40f980ee0f2457a8ad507d6489457985a11485029e06c80a70baa1cb2053d7050826289c14780a6817b5e545f940a7ae0a104c05e8031144e0b5405340bdae0a104c5138133017a15ec43c80bb00aa453205ed7050826289c3d481330c66036406781c5229a02f486880a6817b1774bbc8096814f03640e68ac506f22d9204ac4ed1049020e406803180ee207c01884d3144e003c036d14d017602bc439403181f204c4096800f0f6603e403b881f0062253400780bb017900c603680f9032e064c09985bb0b6201dc40f87a50c66003c067880b0106007c3ce80950c66145c2b793e70c46500c30780a709d210fc01884c2812b025405ec09d10e5025603b881f0f4a202c00f8735017a146c639809507421f0c619409581b2033c29081bd0066353c1b784070752423486183992031020e3d2880b001e1f9c04a8083054d0256513858b1c4d020e05e841680db03e40cb8131025a16ec2d58077103e1e9406c800f012a04a4405808300da04ec3118a27017a05da041c529001e033c03b81ed054e114c0419426827716c4319813a825314a403b881f0c121fe44a6851f017e01b204ac00f0f65020e041809481f305fc0a180f900ee207c89180d9223a10643ff85ef28060574610812917ad0576197954302ba30920a1c077103e448c51381670f4a18cc31082cf038a44743fd861a81f301dc40f80d9079203e457a8379259e01dc57a8c5d0b8e043c447925d278247ec32e40f980ee207c0b380d90792447499c83dd01f20de4b8f922506b103e657b8acb15e62b5416280f881b3064400380cf00ee0bcc0b882a5103e03643d281431676184c154935323be2c1416893930c6e14d4599835b166d0b461668007163a01dc59d83c91196231444a88e71f060f7458c801f26de02dc3878b35023a37a2154c0071499050e083800700ee0f2459d82a91666050cb3782bc8287001c03b8b3b0c26) (ReplayFast.packedGroup 6 0x3640008533278a0234a35400d82fe0004030800d28d5018600680d900020a3cb9a93c500c20a3c9e297352f6a04341928129024a5cd40334129851e4f14b9a97b5021a0c94000817f1cb9049614793c52e6a5ed4086832501b20004130817f1c5d043606c80012086444c1309086801b57940068063011b1124046400d801a03ccaf281c5011b03640008eab025239ea006c001001a04340928cad195e00bc096834b070a1f1c046412d80025794006810d024a39ec06c8eab071e5b7c118801f025309747604125800257940bf8a4e821b00040bf95e507b5040e07982e481b309fc17b80d90206289a06cc17f2f6a0bdc51383ab01b1040e08683ab02050436121801e82030f4461240ed92d202844c240eba3e2014206ec3d11841035e05786cb0ac9006e00d8941128615340ba860e806b1b941df402b937210ec3238721100500567cd8d4e801b00ac000800d2ec604ac1c392a10f52005406b85e1001e44c4aea8fbf096e00d44dd953d01d5003600a80d700565b7c00083a32f1203742f080ed2dbe0f5400f82e523620034aab83ab2772276c0c284bb196503b6b6f83d5003e46c40069557024a0e8c1d593b90f12003c00095d52cea05540798b6103562c040db8c4281bb005401580dd2dbe0e8c96c40dd8056000409f9762812317e43c389ac8057005406b80dd01221f141c3955700121a340e182932376584c141885d06d2217c32d81e30f2200047928f1f1e1a12847608d5700563a4a06ec17f01b3000452740cd816602b407a82ba8123058400a80d7237600044134015802a018c06b800107161f4c3f896cd0f4635e4258806300021f4c3f88a0a802b00046bc80d7002a007c040896501ba213407693630e5502060bf800107b500560008d7901ae1784513810d0102033417f8aa3133a040417e86530cb619843d18015001a102409496c5012234ec06c8633046902460e280908253035c2f0863102de16fc25786d4819b02040868001067502060868001125e282c000892f021a35e406b80810e561e94b83892481031ef40a58001125e04346bc85e10c7a135434d85e102960004497810d09aa35e431e85bf025a0454088817b0306003c09493472e0e241c30d80cd010104a60008128825b0004497810d1af2178400788bd0253106c4998410821b035c0e040dd80025b3422b87d281b300046bc841f018a109c49783e281af1784000838d02fe035c3e9929502b208bc5be40d782fe0e340a9800101ae25e40bf838d0bc2156441889c481af05fc9b3800f00fe05ac06b952506b9035e00f817f071a17840ab40cf900a17e43d287af0cfe5c0cbc480cf02c61d844ee8691017e4d82067c8050fc25c4c0d687af0caa1a344ee80bf038a0a146cf40cd8d7e37c205ec15b0b7d029e0d8897280ef2b8c5978bd7184644b4613404980c612ac3288510807b19440e140318092028401e80630002278441f80390062272a024c03d00c600040eb40318ca212aa00cc7690eb256d437c400b9b0a061c07f9004800f1f94376400182fe001c22580d7000e112c01e8063000211942358cb329961e24b99857b053d0006bda800b049e00040244007806205fc00380192f6a002c1278001278a01260cf8ce280330a3c018400b8392002c708830b1da1002e18683251c01001e01893c50062001c115821502fe079c067800b2f6a090c23c910f000227b489e8e8d1e463c2434a857e8017002c0038031042a09e41158019019e0e1400f804880b7174cb3e40499266106c77d8eb31d3a3a1c77e83751a99010e3178fec806305fc018801f00920a4c003801900b61f0c1c280431266381c1968f008087002c00c80cf083e1ffc021405b80620a4c0058185017e071400380bb003e01144ce801901b2033c11c824108ca249c99d87892dbe1ed40979779067e1fbc25a83df25a655fc3fc8043901a141c02140498062007c018827f008a033c7398031052639d4336800b1cca1d2400380d90176071473180bf030a05f436d804900b611943c4833f1cda10b414c8baa80b7320c64281e7068e0bf417f81010f761f34330878d053616fc96985191b8101267398e6503ce08ec73086950f9e18fc24b93211b81011637d846a8063002c0bf80450df6002c0bf80450062320c642805b144e05b400c83a3075604341d78e6d1cc646a40c2829900922094b8096bf01b90116513846b08ca0614022403182fe1bec02d825d02fe289c1d587c30061016e0bf800b1cca37fc190832d1d5e1f0c75f400780320f3402d80070016033c0fe805b000e002c067824710ba584caab885f001255d202dc05b000e08b202dc0070016289c0bf818509f61194235804587560434a6684bb0091001e00580d9001e1f0c20387bb0f9a001c513816d09f6016c0e58045196653340c2810306920be41d78e2b230e16fc04f91a90c1e329426b84910f650116513816d07560e944a080450d3e0d9c2db83b080b7002c00384fb00b639fc730826b04ba3a341408e7c80b7001c513816d01b21f0c23086e9008a016c65582b71922259418b8c84808b18146548c8f078e0c5c4d38c82800f029c03b80bd103e18c406c83690016006406680070aea016c73f4007879204a4022812d000e2b8a096cb2f252e2aea094c07707921c140948b2f252e2cea094c10f000e11ec2f740dd9626))))) (q (q (q (ReplayFast.packedGroup 6 0x2a08cc00102310e26000844e86f700044cf41638002058a0f5c00103d50dd6000848286df000422a42078002081a035c00100d50db6000868e83ef00040fb430380020c0a131c00104c50d9e00086ba80f3000403c435180020d421b2c001178d0d860008afc811f000404741a38002068a1aec00115550d6e0008908804f00040134359800220f21aac00108890d4e0008e46869700044824349800242fa19fc0010d250cf600090f4867700044c0433580024eca197c00113650c96000842a864700044e9432180020e5218cc0010c510c5e0008486862b00044854237800208da186c00110410c2e00095c8860b00046354301800210ba17fc00107810bee0008f4c85ef00049ea42f580021aa2179c00119790bae00088ba85d3000431c42e780023cca171c0011fcd0b4e0008f8a85a300046f942cf80024382166c00120450ade0008ee8856b00047f142b18002436a157c00121bd0ab600090e6855300046d742a7800243b2152c00121ed0a7e0008ef0853700047f442998002330a14ac0011f250a4e0008f46851f0004735428b80023dda144c00105290a0e0008e0484ff000477342798002325a138c0011931061e000818684d700041e1425d8002438a12bc0011b55093e0008ef2849300047f2424380023e2211cc0011b5108d60008d7484630004758422d8002352a10ec0011da908460008d90840700041e241fd80020ef20f6c001204907960008ddc83af000481341cd800240b20e5c0011ff907260008d828387000469c41c18002372a0dcc00120a506d600090e883570004877419f80023faa0cdc001218106560008db0832700048514191800241a20c6c00121b1062e135814482ab13ec1c48154830b000428541838062000477a818300c60f3c53e80b700a5060e0c18001108e018a0c1c039001e018c255893f03aa19443298864813b180404e403d807a094a0bfc26d161105f6000872282f7000477541778002340a0bac00103ad016624985bf00b21a9a0b8c001177105be3f0818a82c30004540415d80023e3c87390ed10ae36ba0adc0011d0905660008ef482af00040c640df809621a406f40a5814a06541da867a82ab0004018845a82a702dcb72414580023bba09dc001081a342c36f921881631d743b888028033000400c8709050244d449d8cb5126a13c437089168033000400c87091771006600087090d0a0a0465a893502a610ec0a2865b0cbe1ed43e08019016204ea00cc65f0cb6564c00c41538dc21b8c48b414580021c241408935196a1a1421d84f1122e1e1c007862682771b2cb3a41318eb64f7c2b4402d8002071405b802d00a603cc07480f712aa02cc0078c49129610ec170877104061b9437192730902148c0a1902d1bea43dc61490e9055e14145d840cb800202b407b81c5026e255448680cb0262415c04e89410a9a20043bd85e9011904de00081c5001e194409d915905c213ec5bf800101e603a407b82e10ca245641719273016e07143ae876d0d0e080c0a1902d1bea43dc61481371699050e1e884771846305c60781b70a6e3e7c7fd8d4e827704ec32880ad227d04ee000850b038904d629f8a588263000436e890c825f0004776412d800200e425586510f5a075a094c00108b904960008d6c821b00043548113002654c2076ca4d14fa4b9453b40db80021032065c00118e1019e000884680c3000441f800100ce0924030800f006e0204050896922b225042a6957102da19440c084ce80370004b398701003603b2033c06710320b941c2880d0002032c681800116fe3bcc7359159065a19840dd8e04819700041e8845f17ae2eac61384010b722dfc1d98d0280cf0004033808d0ef6460c48640a387160e34172409d8bf6181c0b68942812b06c428f85250922032a033c00100ca1de404680670fa216bc2da80950c4602c41cb890c812b00043e887a30f521614ab8890c80cf023403287791a3e1d9c2ec85dd00ce02c404e80a323e5019e2d285a300ce00042fd839716fd019e00085dd0bb216942d18065089a02343bc8ec51a3e1d9c04a84eb1862276c2b480371c8603648ac806721ba5b8a06cc0011219025600080650ef21534486408d800201843e586cf0fe2211a040c00116fd019e1a283b3060a198412b4065800220fa030c0010d9e003c3f8824905d201843dc87c90eea332414a88af00ca000405081790302163c802406580021ae436180a111da1b3c3f88249006e003c17480250d9a178c0f283b9100253bc277847080c3000436787f100c2474458787a9098d018600086cf0fe2092401b806100020ba412484c71c12046a030c001049200dc1748d790235007e2988576801b036c5544001800205fc030400182fe0002001c4d923110006033828f00ce0a240008e7b001a036400080031d5500360008ec08007023403380810526007c00680011aae293caee80652dbe3c0c199834705323a4c792867928f2214443180032979023600f8a2700020a3ca354067944e007e0bf80011c26025400f97b5011a02542f4810702da000403384632cea22cc4b08c810f0e46a204ac1070002019c9e283da811b041c00f80010c4202342c8847907b50236083808d07aa007c4b191c70c4215d40b6800100ce32bc04a406780ce007a046c001003e5ed4527406780020364299406180c6) (ReplayFast.packedGroup 6 0x481c39487250c6251a400c875b131a191c22883a70fb659ac3508013283e245a02fc7210e4a016402187c50022007c40687a52e26017ca3481b3149d017e3948631001e1e140b18289263a05b406680a10dba02fc1d995250ad202ec1b191a10f56009202cc0430f8a007c40687a5007212fa021c011001e007c40687a50c624d543ea86550cde1fcc3ab85790cc21e1c3c484cb2b6611ac0b1828902da060436e80bf2be9010627a83b3051213ec19d402b8766266c2318288802300c4406801f0f4a003c40787d10022017c020895705ca245406c9469016e00aa020c80d002235f400f805f0f4a003c40787d105b6010c020405381c2089c6e48311061e36fcb098dc08087203402f87a50fb20e1c3e88631026610648a3904713aa034c2078605017a1d9c34580df098101064068159019e22e42fc860d0fc202440c3959714a500464068159001e007c02980430c6220343d2880f0fb20e340ef87d10022010402c80bf01190106018880d003e1e94007880f0fb2014c1c687d10082584c346827307ee471c42f969f1526196c0b780a382da0ba2021c0310f4a22e426587290c0a1f94289841b2e9a010c9a3408d80622d94b8983cb16da2dcc5a88b6f16be063c48f8b0480b3003c00f880d0f4a203c3e887d900a618c41c681df00b21c64187832703de516c9dc8e0c80b3398418783271d024ee46fd401180620e34051895707a211dc008837f1755014e018880d003e1e94007880f0fb20e3c16a82e102b20f44545401f80b2023407c801f0bba17842e9971300a61c3c6258c3b15ea31741268c5480a7007c02c880d2e26252402940f9803e0164406971311721f94029d5ef02b1007e02c85dd0ba6169c406801f11724e443f280f8803f2034098880507ba4d34387801f228e247c02c85dd0bc2174c029808d821e0582029c0f100a60234b8f8109188d04c600f891f00b217742e9880d01f21f8c406891f00b2174c05f8253026230040d18bc28263203402c891f017e0f442f087e304a6061415c80b7252e0da41bc836b03422b5200fc0590bba174c406801f0fca03e40ac810f87a202fa07cc15900a70f2c0298c00803f01642e9801f01f2311c5e18b39031e3142084cae7109e2bba07cc01f101a174c0ac803101ba02fa00fc80d00b2007c0ac83d10172033e07082271ba5007e406880507ba4d3438780590bba17842e985c10c26007c6be80532e3e48941b4847d059e2b5c55b816515d62bb45658ff315e1014e01883810796014c5fc401f811a033c00f8c2f176e30d40c78b32803f184c0298aed003e3112067cbe117be213c5ee408d8c265c7c912836906d611f456782ce80b317742f085d30b825c4c02c96710fca22e4018808d181d02c60188c22811b00c45718c23184230745eb8613003d016601880592cb6058202cc0bf0062003c0e2805909961774b8988e101190166007866f101a01643e380f9019e1d9c67b87e1016103e6212875b0e350166007866f0bba169c40687a52e261f4c02c80cf084a1144ad0875b08b21ebc32389030c1204c42fe835702ed033e2ee880d2e2602fc6cf40598062003c337880d0fa60da42f085d30f4a1dcc16a80cf0e560f7420c80588163174c3e3879906aa0c82046c0310bba174c9b0880d036a440c1c0808d08d2305a046c031184101ae14e81b705150046008800f02990046008806b12ca0712035c0110b32053c5ac806b01621f2c11981bb01f2531c04640f9816e19843298b590e0607140db81db1f6102363e582d70eda023416d40b180d600442cc814b029e17840888b5901621eec0aa8c6906f6042407c810f29d216b461583131e7a07ec7d44109806200442cc814f16b217840358051022202c43dd815506f6042408b81150376194c33080b7232a050c38181c5036e076c1fe414380620b6c3bc8a7b028505560a586a502e6043e17985bf038a06dc6678cbb06260a62058d7a7046501ae00885990296053c2f08b590f861edc3e293b900d602c435283350b7e0dd40e240b186f653a4221406b8022045c2f485990f8a1edc3e1814b029e17845ac96750d0a15e43c3810f00d61c0c4c580be80d700c45ac80b105b601ac20d870d1ca213e2087c5790cb6139c3154079835a06c40878080802300c405681c5016602dc0288b590bc2003c01184fb2baa0334008903f02aa199c03c80f30af617cc4da8bdf17ce00c40bf8bd512020b1c118417f97ba14dc23488490409055600785e1057505362f088bc803700c41c7400b84a2051c82b86610bd2018432880b701664654032803100c202dc18280f701e60b843ba84c1001618740c0814308ca0004374837b16d5002e1dc801b057a002a086c5d10219043e32b830881b729dc4508ab280c70f2c600810f048901660a68ae280a70cc4195935880931e943188059118d00c60c58155016e014c018806302fe036c01c80488317055401880b700a6018c16e87d700cd05f60b8817e82ab00c4031815500ce018c0aa828102f905fe16f817f03160a520bfc17f2b0d0b7e0c8817f210505560aa87d683072334094415580c60554031838b030612f428841838716060416f803100c6060c0b683d3195e14cc3448982871700c4031818302da00e40c3862300a622d42994001800230a2067c001019d029e00080a681af000406b400b8002)) (q (ReplayFast.packedGroup 6 0x32141388329195500fe005847900ce05e401f817701fe0364007809f106e00948d0856300e6291a06fc031007e23cc07f8479001e565c17e96f1133a19843c68253010213f424287ef2bb21b14afa40d988f2019c01f80d90ca6120405b8a9d00c1036623c806702ee002c6c29597153a02041818305077623e206bc575090a0c0a069c3bb010213f441240a3801611e405180cf830e0bdc0b4816d22dd028e345800b08f2003c3ed803f0b12028c3e181f72d721e64b4f92c70f0e20a40b580b7106d028e0ac8031001e17a43cc969f08be196c05180a122b21c2a033c067049e0a3c196828280cf019c73c832b1bf1019e19483271c21002e01886230c4218742fb80cf01a6002c37891350eba1dcc3b8852302b20f4406e8c23182e346c60e400b819e188400585e92f6a4564040400b83020c2c0c080d3019e188400780d70102460c05080d900ce018434f800b0195019e018836d0bee02048c1852301420604311861d0bf617e44f9852b00ce02cc07987cb103e1f34bb78ac3098a16ec8d283b302090366311861d0bee03dc03089c881af089427d40d3819e188c06980e90a01034e01880d3019e188c04080e92ae2060437f803b21e60f7c03040d38062033c3118621226a12cc9e282770ee259d40ac8181090a03744f583292d7d033e05780cd825a0192057c28102e9015e8b880af00ad031e08380c726b22aa457986811671031e54f8aed0d022cd2043c087002d025e01882e504e5010e02180938982005a048c5a90be203242d4892b216e17b4425859b043501f62a5848900fa1ec4362407d8ba201f4988408d86ca1dbc000405180620bb4287401780a230f4008801680a32a540288b33001e02dc04b809106b6024c1b9808d187603c42e5863b1196225491c8bb681270534575405180a22f740188189012e0fa4028809308360ce413f4093976e031c5758017011e025c1628093152a0fa409195d5186e170c1f940c7812e024c1f48053058a29ac049809707d205440294093802e5c4c61d409180a22f72046d713002d01460288017802e30fa028d71300a247ec5998a95012e02349d88bf6811b025c61d86310fca05b420a826b148a30dc036c80112820712028c9f515d62a541c38022802f005c04b8051265e024c0464051812e005c0488097187a176454a81c507b21adc62482cb2c0230ba00bc031012e2fdc1f287df002e014457580c706724ec47b0896f1665005e01883810062005c3f6806c802f005c15c8097265e30ec0668621067220b45fb8b3302ce04fc0c38aeb020e0b22066cbf7012e4cbc61d801705720f945a28c36802f00c404b8339001e1fb406680d301ae033c61b862104fe107c5c48187002e02bc050817481af025c1f583e5179d034e0668097265e30ec19c80d306d2299c06b8c37019e0f741f297051645035e0188097265e30ec1b48a67070a0c3400785d30232056411882710f861f2c1509193286a04bc116885d041a05dc581834501f9034e0668097067208741bc8aea819f025c9978c3b0672184c04b971f15d5033601880970672003c3f685e1019a477c1c387a902564db42ca811702220c0413c83210b7e013436786c1087a12548b788a92935033604b87ed019a4b645e9827e819b00c420e40c786f2025a05ed25723aa273a05dc3d10289025e0188c0e812330ec0488bdd012e48245994097987a2edc56089f9117e0f444eb80ba8123025c0488b32812f0dac04b8aeb0b9601a442d408d98762f740488b33011a2a5204bc9f50bc222f454a409186d6062493b8a67012222fc1e8911f017e544c61b40939876024cb848b330dfa025c54a40bb817e30ba04bc12b2f422dac5db83772521024e61d8aeb24120de45998a6707a2071454a4091966644b4575408d812602dc61a808d17b6031c5ca408d985e22c45db408b820e061a03ac03121e501b640f815880bf05b405b834880b30dcc42d40538246172c1b994d4809300c42fc86451f82207c33f402b8ed21dac0154043862a0bec24f81eb000101061a3919d03c500ae1678195093606d2013c03116c9007e0c095f4803305ac4754013830a27940b840118c621e9400f801100261b3c40691af00321c943948027123e1f4498e802b02da1f9410195b7019d00ae0b6800f27722444015402780620064394880d003e1e9400986cf235e003c318802706aa1ebc4c8841b038a01b40cb85bf012e1472013c011101a009a00cc01f101a1e9400986cf0fa20044007894919ee20ec3be87e128d259d40248019004f187c0c240198bf2035a009c0310022003c00f880d2e26010c009838f00320104013851319ee1df43c187e1069e02fc43f848b091e07142b440278062007c40687a5001e010c009838f00321f446be80110e42009ca3480310022010c009838f101a35f400f87a5001e00643e88721004e010439487250f5e41540d980d30d661e54029827d04b24f2c52740538fa201640e2805280b306440d581cd033e0a5c0fa8b50808324540c2402782c6255c0134019901a1f14361808b0d31004e0218011003e20343d2800f0026208c3e8878f0e521b0c3ab80410d31004e0218011101a1f140098cf70efa18343f082eb2ce9004e02c80430f8a004400f880d2e26003c02f8111022a004c14480a10dba02fc03a81c51b3d004e3d2880d0f8a) (ReplayFast.packedGroup 6 0x1c07040bd813a071405480bd0502019205ec1c501660752054c1830249029616684db03c9027607b80f3016602b40e2816304e209e43b88775067a0e5c00091e722b102360a7828c811705ec15b8499025d00ae015808c80ff0274005c00b030d01e615482af093a0a9a035c235056a127417140018982000400b4059991609e41368ca2803302b48ab801900b202cc21f88c9121e03a406a8a630d3a21cc17a80b7038a01ac9e28147024901ae035934912aa19d4327865109821cdc00b886f0e820404000406b8af618cc1b38289014a02a41d981812589016605b80790389007e2b180168033003c487857b015a02cc46480e901aa298c34e8873087e455c17a81c502ae25a40b393390c6602dc02c87fb00d6255430c8651003e0062035c1c5051231243b484850085016605680b3119203a40e2815712d2061202bc285029e19a407b80f30982005c02b805909363c1a02cc285029e03dc7874057850a053c0798d5080a3127400b4049820e05ca00dc0e102b100360288ab30296003453b801b0f4e29f200dc01b15520124556932f016a003453b806b00a22acc0a58a7300d202f2024c06b0b8e0144559800d14ee1e840a583eb00920da45328121223d006e0288ab3001a29dc3d0814b07d601ac02483691242006c526807f0c66174c3108575265e47e44f387c30f76015c03a895b02e9006e024800d00d604e400d816d00a22acc53b87a102960fac1b48921225a036c88d8de5155a4974188932f016a5d1c899813d002e164c02e86d30aa647d454f852f15490036035813900920da40288ab302960164556808b018e05b452683f1114a041c0068621030d031e904808b80b22ab4024838514be01ac1b480511566052c53e815507ca1f7cb0e8999028210d49018aa90c2a041c447859f153e49748e68677002d01663d4806b00a22acc490814b00b227349048aa9135629f202cc14b265e01ac02c814880d7290c0758aad00920e1c1c68a77022e297a024ca7300a22acc0358a7d0fbe052c0248ab102aa1382035c04915620144559814b00d629dc1b58e4f14e501ae024805995620144559814b14e61c4c02c837912a24824526405980a22acc0a58a4301da03acb848aa9155a20e45264049a65e2ab402c8a770092290c0768aa9223e232c44a806b02fe297a035c0511566052c1bb929114e501260248aa900a22acc9978aad029601ac5c68a7c80d701ac9978aad00922aa488f88c10d6a184c2e5813900b229dc3d4814b08260de400691eb01de160c3c892d1002e205c24e849b0d9e3a5c8648779064901ae9978aad00922aa488f88c324ba052c8948a4c80934cbc55680511566052c3108379009229340a483f1114a05b4045404982960de42e986210aea016453b87a9265e0144490813300d6031c209835f03b20122063c14b02aa0872035c14b06f2016453b932f155a01445598a5f018e29f40aa899900d60fea063c1330c66104c3574059a65e2ab40288ab30296031c52f81170b96044c02c411782960dc40288ab301da2aa42e1885b02270b0453940c780a22acc0a583eb265e2ab4490836b0226290c08b80ed1552170c912939b07a229342e48127017e4504063801681db290c028813f01da293208bc0511566179c2f28613212a2aa409f8a4c8227052c0288ab306d61e841f5932f00ff2ab42e58a6502420f441fd863a80a3052c0288a7706d601fc5218011156229ccb898aad2472224c922911f13ae20545548a9f2be2005a03fc05114ee052c539811311962254312807e82275c4c55685cb1242447c97a863b155214a430a8a9f022e2a9408991cd002e20542658ab082275c4c55685cb029618ec30a8a9f022e2a942668611223e2aa40288a7706e629cc1f38107022622944218a4d02aa163418c4117ae262ab497a853500ff00445584051a3f6052cb898a4d155a29cc1f6807f14be0b040288a43023e172c1be94d480a301fc539814b14be0b048fd8a4d07da1ec409580110bc20e1c0a68051082a05541bb81b880ff052c539801100d247ec526814b07da05e4521801115625c4c0958aad022e4d9c9a5914300fe005c40a88cb112a10dc0aa83d10fca545420a834a822f041c08b8aa9223e184c2e188e911961cc418f88da82ff17841c18921105e4a148ef8845002e2aa4083835126b22a7a0bcc14b06f20e1476b821d082a05561e58a7c81db2acc521814b031205e453e80ed07960e1c3d4812b29ca0bc40aa417986ba290a0bbc5d7002d05ce1e887168243048445f88c310f649741a083110c91040e1b982c2806700ccaac8988816b18d405a40318062040a080c0310201037601880dc82e300c422f4077806201da0b7c031157d031601880c482d300c437741658062369a0b1c031113d0586018888082ab00c4a4d415180620bfa0a7c03105c9053601882ec829700c454541438062307a098c03115bd04b60188b62823300c45f7411580622cb2088c0311831043e0188bf0821300c460e41058062309207ec031182d03e60188b6681e300c45f640e18062207a06fc031184d0366018842081af00c45d540d380622d2a067c031174d028e0188b2e813f00c45fa407380622fca033c76902e100fe23c800b007e033c1ce87db0aaa028a01fc47901ae11e4039800b02ee0c8c03380d902f2037c069803e80e7))) (q (q (ReplayFast.packedGroup 6 0x39c00640a58166003204bc0ad001901be037800c803300640064005800a003202fc05f025d016e02d817a8067085c019405387d2014a010c0210b2d022610a86e8807b00f413d4081892e11fa00bc54b002d01f6368801680db022400b4023801a02dc59f80972e26318c03e8be9001a18c4626802315ee54b445f80e3248230143f2816d082a0d84522806d18bd01f604b9713167e0fa4631807d15ee01a4029407d967e28a4631800d010257540ac8c5f2d2e01f204bc0b501c2318c0078b3f020a319c1f886fd012e2bdc052857d0c26170c9cd8be91af25d8c3c888e900d2041c1978438814b025c57b8c5f013b57540064097820a318c1bc8a6707a202460e2800c811b005c2b0800c810b021400640838e3a0242040c0c1001a318c0728023801e57540118599070e2fa462f807d82460fa42e1806929a9008e0078369004501e61898ebe80870a0402140759b12126424f8d8680d740dc81a849b1b1500a6260801700d601d40148d9680eb126424f8d9480d7130400b90731b32126c838406184d239ba02fce7304d23ae202dce7104d23ada02bc6e30a4501461e880008077130402840378a8e005a018c281015100b61108974802b3c44789873f1d6d001601687790eea1d943b882db05c203a405e8015006206c48d291590ca20012018c02d0ee20b6c17087650eea1de407480bd002a19a404040158062130400b80150076534401b8056802b00c42608017002a534402b8d8904ce016a00ac4c1002e234c02d826f0029016e4a79100807700ec24f84991ac609bc6da403b807609bc7ce8fa71aca136c6ea403b9b72126c8824037893e12646da82671b0d001605b80b302da4ccc8ca8005021a061a016c0cb026e00b2015c16912e2233c0b74029a0de1274839401b846208b4106812e8003006c015803711c6000407b8075005600dc00d88e3000203dc014814e806f00ac01b918300761d8419e867d11b900ee01580370036000407b876700e900de015801b00b6000407b803b050201d48ac83f900c201ac45a803707bd016e015805b01b601d202dc02b01d203dc01d805f03ce087c140814500b603b4154873d0471016e01d802b01ee017c8ac86d70502051410f81e701d2006c14f805b05620b4415a873d11a1017e05e815880b7051407480f702f6136c0e0403b80b600ec01580750076312202dc28f005605141c48265039a016c07b83f880b70514132802b0036098c0e6800103da1dd405280e900e900ee00d802b0ee61db4000402983ce084c1128229005200ea00dc01b005600fc03a40078142001a01dc1010335006e01f803b0036016c05b847e80b7006c03c81450056003c47a80f7016e26c400c8161137a263c08e8a452155006e03c814500560ae42ba862100b611cc47a8161131e006c007835b2baa04748558549023e502c2e5837904aa53540ed83dd00fa017a02dc02b01ee054ca878079028a00ac15c915f02b2006c8c987a5020e027405b847100b605844c790ab116e076a03cc02b09fa01e489a87730eda19c203cca9d09fa00ac246848b0952129c89a8771011a0784170800c8057033401584850aea2a7427e803b226a029c03c80830ce21da436887f102f9020e066802b153a158c00640798d0e00142d9848d02d62092015c0cd001a312400680cd005629ec00b406b8aaa0d9400b4029812e00a43bc85630aba02f403c823a8053025c3b787630ef201ac032828f02b608b418b812f0052031a035c09700d65d142af8079802e45ec03c406b812e01ac2798555002e01e6116812f093a0ada035c0970ef21dbc0a287630e72576c035849700f2056c18b81d3025d01e6108823504ae07243368261010501ae00b917b0ad201ac03c85030db20cfc05c821103920a8c82c888904c221aa05cc71f12ee0aac0e54097812e003400080bf007e02e205fc001017a08ec8bd89870389025e3b2877101de044c0a78145017e125c0938113029e051404b815b01f20a140ae40f981f2015c16980290c9a09d4428824b03ad03e642b8116812f053c39c8249055a09743368ba90a82235c0f68853012e14241b740bf8226053c05f8120811b03e404680170356065424f81b481f306ac0ca81fb033d023624b80010e72023416d82e10cd206ac14a819501f2067a046c113029e06ac0ca819f036a0a14046829510ae0512090c12d0226000423f81330c820482099c001025a11fc089903f029e1d9413a915f026a08e41a98a50825b00ec0004121826a06d2089c001007e0b52080c36901b6040408980010242053c23c823c8243036c9978101022605643b881450eca1ce416a812102f6125c05f813482430484093c23504ae0aa45d488d5049609d40e4412182420a6c1718ba911ae214c142850905cd048609786b111aa235c42c8853034e142408b8353012e090a08bc66d050a09d40ae8bd90525044e08080db0e7214a43bc87730ece06ac0ca819f028a0a9402386950cda044c16a81171752150446a81cd10b2524c0fc8337031a1c040c94117807e0d92089c695032a1ce40a78285034a0dba080c0f705c20b6c06d8739000219a407781ab032a067c0da8295093e03e63398029149103be17080bc81db08d415482392332070a06dc77502b103561168d4706263552069c0f901a61c7409640c7808e1a540f793f6800f) (ReplayFast.packedGroup 6 0xe440b840538d7a008a027c39112d1013639c91348017023c005404b8e720582023c7e5001501064068022807f1dbc011403d8eb2008a01dc6cf004500e63b48022806b05b4005403385f2002a018c73901c1009604287f7004900b6140878100a500a6000802904be00b2012c785004a05f2017c783004500160028022805b024c03a806a802b005411840258d122652010c3d1021100460108011012100860108005051a02dc89a4021800a008c04881a9230614ca00ec0872261004600a8ec080073c5c0018e7102f60ca418d8f150f863b6a001c02d0006008400e828711c6004427e891b2af10086142800280233c3c6a7803b1e09000e0168ea100123adc0088015037e06f40128d4f05223c4436d802f12fa085478780211d1219b43e78695093a1bdc0018f04805f3adc00a802505223c446a78011037a00240168ea102f63b6c01782191d120a5c023831f063a0c1c78a8e0b1d96237c9dc83910666073a017cedb001a00440bd823f00aa0c7418392f11c15009675b8015002206f400481ad005a3a840bd8217045e08ac7448f0f1db60a5c34a831f063a0c1c78a8e0b1d9603fc46f93b907220ccc0e88099013600940258dcc805b00b475b8015012100b605c8dcd005e00b4018402f814206c464f817b19423adc0068015005e09ec7388329061e0c9c18d8f151d96382c76d80ff11e600943568587009900c613a803122ee0a041b64031a3063c4c13a8e8905023c441b688e32b523c3c6a7873b0216008c01f8f04805b0a0413a918306da3c4c8bb82b31d1100863a58dc2802b02bc0108011025202843c0801500a601f40114021802200840168033024a0194372913508761b1c0184033819a008401694750d1200e48c4803304be00d2019ce9f0932126c75187f71a8500b60bd805b04da097c78894751d410086010817b04da097c78882811d410086010802d02520284019803f00461e0400a4033806609b401ac08b0fee0002019cb491e121fdc24d8d52805b00840168689004600d43a68745053e097c753402d804213f4016808b04be00cc1408e9e806712641408ea2805b1fdc3b48d5709363c32010c12500ca1b9427e8021005900c6343802d80be022c24c8060802301e4008401b8c3a05dc3214015802a283c75e874b1e4100260f38009038e006a010c06712d9006e0f38011812200c4032400983ce00cc004801b03fe0104419803d005a0084031802f009e06bc14480a1004a15ec008949700e500f6140801b03fe00240208833006600b400d8009008220cc031803c808307d40f48e728037020403d80410066006c13d802d0079006e02080090036079c01c955701aa083404f8f1c8103079c27d407b80660024020808911ee01ec040808d013f0c4c766408d83ea0c4c7404041801200cc0f386e9011223dc020807b9d2207d478e404183ce00cc42e80090072465c327807b00820226044820d1a810106329864f0081022674581f31aa101ee3c880090066079c03d825b06860cac040c15b03ea04ba03dc0ff29de1ab2004ceb9001239fc0f78e6503ce01e6a6880a9012100266458c8d0066079c0318009069a00f4a6881ff009e525c140807385de014a038c0c1004500260318ead0462079ca5481dd03fe0024aab807880c700cc0f38347011252a40ff403380e2018c75c8eaf041e00cc6a24063848e079c466806280e301c42a18edd03ea3a0a038ceb905b23aba019c033048d018e0f38071041607d440380631d0501c676e820903e235447458063809e078435180b300a71d043bf8022807b08dc0fe800a80433bec73682011d6500460a8827119220e4c005c09101d2024400581e7016a02a48e2803d00c9002e5af800f00e601ec038800b0c4200ac04b86ca80172d7c039807100f6014c1c287a9001e02340058139012205c4008802b0236008405b80b304460204045402b82d6061a008cb5f0056300c005808d0b9a184431d88cb112a188431180c5013e04e40318a0700225c7a04fcb5f0056300c005808d0b9a184431d88c324ba230435a86210c4603147ea809e818b2d7c0158c03011a002c0788b69021d027e00c8b27277a2c92046c06d00e703a4048405397a201cc046932f00a50236065808d00a601ca046c18900460ccc005861d2e26031405f808d25d2031c06d809f02324134078408d82ee0232005c00b15b9004600c8011058a192c58640118022008a015c0192e264cbc05f8023005603643998eff17fe1c443898b9c8023004401540bf8c3a176405f8642803f007c01140efa65e008a074c1710001002e0078091012e02940b8800100de198c0b5800a80a7014c0b8809080a703a4077813f15ba300c02980111806299460440ef81d2003c04e8c0301de300ca058adc81df056455a805314ca203459540ed8022008a074c36b1802300c4d4922481cf0e142f0808526d9036e1b9802301960fa406d861d01ce041c0c3809102be0b2c94040e78c3a03948c0925d111e52ec04840e58b821734046c08d0c85036e60180538206032c03480528197006459440238032008c082400d81f6003200bc0170019007e00f800c80db01b40064087810e0032063c55b001903062a8800c817f153c00640b7816e003205ec0f7001902e6074800c816b03cc00640b381ea003203dc07b001901c6038800c815b)) (q (ReplayFast.packedGroup 5 0xf448b807e8003002401580010166000a000c0090056000c000800b01bd000605e8009008e18d4025862f0c2a3f1446288e71182229c01580350002024401f8041003e00ec27280cf09922002000c091001218547e288c1114e00fc0008041001a00ec134952f019e359c31085d30ea5003600486151f8a2304453952f1b35002e00c800b0146042404180d680171fb4006800b0042005c008400d817e002401787ed004200b4001400b806e006a004c02900320074004800b00c603ac013400b823e4ec401a800b0c3a02440c380e500720122005c0630013002400e811f0b960de4007804500490026004800b004e0054095838701ce48cc048896506b1002e005801d0b0200260188009004d002e0058635003a003401081990a520042005c013001600c488f88cb112a008c007400b80160274013402380465a62016c091017a00b2012c3ed29a9004e1f483e70025001601280048097001405b8060800f001c002404580b60012021c0b7009a0012020c4e3000900fe00280b7009500f605b80aa80770afc002403985960012019c6f3000900c605b8c46805f14e4002402b8a760012013c0b715d9008e1628004804300c4002401f8eaa001200ec0b71669005605b8bde802702dc588400f816e2eea006c0b7189d002605b800f040d00160098091000a00340044013801202440598050801b0f4400a400981220014004800d0026007a006c0ef00420064006800502fa010403b400981de02cc002800900da02dc058801d01f9008605b800500ca02740488097014a009c017805d010e01bc05980ad0046198c0158015007a17dc291802101ba034407e402f800a019404e8485278a05f402f803f0085008e002817d0166008a013c01f012100260048026805b05f405b81591d82097c1368eab28ea3c92006c0d7016e03f4076800c803f0014066400d816e00e40488097000a007c0068033007600b40278045027600ba022c053070a02449e28044809f0014094404580760014022846504820a244b38685036602b402b40338122001427d817d014a02440228067009e250436e80330129019e04880050151019605b80a7012100e6006801f0c5e00140488097030221dc0ba400d803e03bc00c80050072044408a8143080a003400ec537000500360a1801d026254b445f800929be038c06995ed00da030c0064039803e03bc058852d0005007e07780b1003e01c400c819d117e22ac0848f8d26ba03240b24029816e03f2009c0b728ea004c23c803f007200a2031c0b71895009631686310061008e012802280c31ce4a5140078e72001a02fc0670045016e39c806880ab) (q (ReplayFast.packedGroup 1 0x2ea000c0010122010c01f805502890006000800b01625c4c06f40018002010c04840018012000431a802b0006005c048802d017a04a402c8005000e) (ReplayFast.packedGroup 0 0x2002404880430066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30038 : (runProg 6 (evenMask 217) (s30038,get4 s30038 0) p30038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3255,Z7572,(R u1 Z3 1)⟩,⟨Z1002,Z4636,Z1002,Z1002⟩,⟨Z1590,(R (R Z5741 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R (R Z7177 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,Z3579,Z7683,Z182⟩,⟨(R u70 Z1131 70),(R Z4859 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1780,(R Z6232 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7819,(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z5198,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1990,Z6494,Z1990,Z1990⟩,⟨Z2776,(R (R Z7375 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4362 u62 62) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u124 Z1446 124),(R (R Z5471 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2176,Z6806,Z2176,Z2176⟩,⟨Z2890,Z7450,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7597,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4703 u62 62) u126 126),Z1023,Z1023⟩,⟨(R Z1622 u87 87),(R (R Z5777 u62 62) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7198,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3641,Z7703,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1154,(R Z4884 u8 8),Z1154,Z1154⟩,⟨Z1858,(R (R Z6272 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1321 26),Z5258,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,Z6622,Z2044,Z2044⟩,⟨Z2815,(R (R Z7392 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z776,(R (R (R Z4413 u62 62) u87 87) u126 126),Z776,Z776⟩,⟨Z1490,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2225 43),Z6839,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7475,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R Z7629 u64 64),(R u65 Z71 65)⟩,⟨Z1041,(R Z4747 u8 8),Z1041,Z1041⟩,⟨Z1655,Z5818,Z1655,Z1655⟩,⟨Z2482,Z7244,Z2482,Z2482⟩⟩,⟨⟨(R u70 Z296 70),Z3759,(R Z7740 u64 64),(R u70 Z296 70)⟩,⟨Z1206,Z4940,Z1206,Z1206⟩,⟨Z1886,Z6312,Z1886,Z1886⟩,⟨(R u124 Z2663 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4116 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1383,Z5309,Z1383,Z1383⟩,⟨Z2076,(R (R Z6765 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2846,Z7411,Z2846,Z2846⟩⟩,⟨⟨(R Z930 u90 90),Z4514,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1515,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1515,Z1515⟩,⟨Z2242,(R (R Z7053 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u124 Z3090 124),Z7502,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z156,Z3510,Z7654,Z156⟩,⟨Z1099,(R Z4798 u8 8),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5862 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3825,(R Z7781 u64 64),(R Z350 u87 87)⟩,⟨Z1246,Z5016,Z1246,Z1246⟩,⟨(R Z1965 u6 6),Z6416,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2712 113),(R (R Z7359 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4250,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1409,Z5372,Z1409,Z1409⟩,⟨Z2093,Z6784,Z2093,Z2093⟩,⟨Z2873,Z7430,Z2873,Z2873⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4582 u62 62) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1574,(R (R Z5691 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7104,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3143 109),(R Z7530 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3262,(R Z7577 u64 64),(R u65 Z19 65)⟩,⟨Z1006,Z4648,Z1006,Z1006⟩,⟨Z1601,(R (R Z5752 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R (R Z7181 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z186,Z3613,Z7688,Z186⟩,⟨(R u70 Z1135 70),(R Z4864 u8 8),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u107 Z1815 107),(R (R Z6244 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z3967 u62 62) u126 126),Z7833,(R u26 Z462 26)⟩,⟨(R u26 Z1309 26),(R (R Z5220 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2015,Z6526,Z2015,Z2015⟩,⟨(R Z2784 u126 126),(R (R Z7379 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z724,(R Z4376 u87 87),Z724,Z724⟩,⟨(R u124 Z1457 124),(R (R Z5497 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2201,Z6812,Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z7455,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z7601,(R u1 Z38 1)⟩,⟨Z1028,(R (R Z4714 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1626,Z5789,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7217,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,(R Z7711 u64 64),(R u65 Z237 65)⟩,⟨Z1160,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1160,Z1160⟩,⟨Z1866,(R (R Z6286 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2628,(R (R Z7330 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z547 107),Z4060,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1325 26),(R (R Z5266 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,Z6664,Z2049,Z2049⟩,⟨Z2821,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4420 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1496,(R Z5547 u87 87),Z1496,Z1496⟩,⟨(R u107 Z2229 107),Z6850,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7481,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7635,(R u1 Z100 1)⟩,⟨Z1064,(R Z4773 u8 8),Z1064,Z1064⟩,⟨Z1662,Z5828,Z1662,Z1662⟩,⟨(R Z2486 u80 80),Z7251,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z320,Z3763,Z7754,Z320⟩,⟨Z1214,(R Z4970 u87 87),Z1214,Z1214⟩,⟨Z1890,Z6332,Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R (R Z7346 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z593,(R Z4200 u87 87),Z593,Z593⟩,⟨Z1389,(R Z5329 u87 87),Z1389,Z1389⟩,⟨Z2081,(R (R Z6769 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2853,Z7415,Z2853,Z2853⟩⟩,⟨⟨(R Z934 u90 90),Z4536,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1519,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1519,Z1519⟩,⟨(R u43 Z2247 43),(R (R Z7057 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3095 124),Z7508,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z165,Z3524,(R Z7659 u64 64),Z165⟩,⟨Z1106,(R (R Z4816 u8 8) u87 87),Z1106,Z1106⟩,⟨Z1742,Z5972,Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3830,(R Z7786 u64 64),(R u70 Z382 70)⟩,⟨(R Z1250 u87 87),Z5024,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1970,Z6454,Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4266,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,Z5382,Z1413,Z1413⟩,⟨Z2097,Z6790,Z2097,Z2097⟩,⟨Z2877,Z7435,Z2877,Z2877⟩⟩,⟨⟨Z990,Z4588,Z990,Z990⟩,⟨Z1578,(R (R Z5703 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u45 Z2307 45),Z7120,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3151 109),Z7536,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3297 124),Z7584,(R u65 Z23 65)⟩,⟨Z1011,Z4676,Z1011,Z1011⟩,⟨Z1608,Z5761,Z1608,Z1608⟩,⟨Z2329,(R (R Z7186 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z190,Z3617,Z7694,Z190⟩,⟨(R u70 Z1140 70),(R Z4871 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1828 107),(R (R Z6252 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R (R Z7318 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z486 78),(R Z3988 u8 8),Z7843,(R u78 Z486 78)⟩,⟨(R u26 Z1313 26),(R Z5227 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2021,Z6540,Z2021,Z2021⟩,⟨Z2795,(R (R Z7384 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z750,(R Z4384 u87 87),Z750,Z750⟩,⟨Z1466,(R Z5521 u87 87),Z1466,Z1466⟩,⟨Z2206,Z6820,Z2206,Z2206⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7609,(R u65 Z63 65)⟩,⟨Z1032,Z4720,Z1032,Z1032⟩,⟨(R Z1646 u16 16),Z5797,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7227,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3688,Z7728,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1166,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1166,Z1166⟩,⟨Z1876,Z6296,Z1876,Z1876⟩,⟨Z2651,(R (R Z7334 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z556 107),Z4082,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1330 26),Z5276,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2054,(R Z6698 u64 64),Z2054,Z2054⟩,⟨(R Z2836 u87 87),Z7401,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1501,(R Z5552 u87 87),Z1501,Z1501⟩,⟨(R u107 Z2234 107),(R Z6855 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R Z7485 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R Z7642 u64 64),(R u65 Z118 65)⟩,⟨(R Z1089 u87 87),(R (R Z4785 u8 8) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1672 u80 80),(R (R Z5841 u62 62) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2507 113),Z7257,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,Z3773,(R Z7768 u64 64),Z331⟩,⟨Z1238,Z4994,Z1238,Z1238⟩,⟨(R u109 Z1925 109),Z6344,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R (R Z7351 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z607,Z4214,Z607,Z607⟩,⟨Z1393,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1393,Z1393⟩,⟨Z2085,(R (R Z6774 u16 16) u80 80),Z2085,Z2085⟩,⟨(R Z2864 u64 64),Z7421,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z958,Z4550,Z958,Z958⟩,⟨(R u26 Z1530 26),(R (R Z5661 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2270 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3099 124),Z7514,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z173,Z3540,Z7668,Z173⟩,⟨(R Z1121 u6 6),(R (R Z4822 u8 8) u87 87),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z389,Z3866,Z7791,Z389⟩,⟨Z1254,(R (R Z5040 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u70 Z1979 70),Z6462,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,(R (R Z7367 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z659 109),Z4274,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,(R (R Z5406 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2101,Z6795,Z2101,Z2101⟩,⟨Z2881,Z7441,Z2881,Z2881⟩⟩,⟨⟨Z994,Z4604,Z994,Z994⟩,⟨Z1582,Z5711,Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z7134,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),Z7546,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3308 124),Z7591,(R u65 Z27 65)⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨Z1617,Z5769,Z1617,Z1617⟩,⟨(R u109 Z2356 109),Z7191,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3632,Z7699,Z194⟩,⟨Z1150,(R Z4876 u8 8),Z1150,Z1150⟩,⟨Z1849,(R (R Z6260 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4012 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1317 26),Z5247,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2035,Z6588,Z2035,Z2035⟩,⟨Z2802,(R (R Z7388 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z772 u80 80),(R Z4394 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1477,Z1477⟩,⟨(R u43 Z2221 43),Z6824,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7467 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,Z7619,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,(R Z4740 u8 8),Z1037,Z1037⟩,⟨(R (R Z1650 u16 16) u64 64),Z5807,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R Z7237 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 Z289 70),Z3712,Z7736,(R u70 Z289 70)⟩,⟨Z1201,Z4929,Z1201,Z1201⟩,⟨Z1881,Z6304,Z1881,Z1881⟩,⟨(R u124 Z2659 124),(R (R Z7338 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1365,(R (R Z5301 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2061,Z6739,Z2061,Z2061⟩,⟨Z2840,Z7407,Z2840,Z2840⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4506 u62 62) u126 126),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1509,(R Z5561 u87 87),Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z6874,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3083 124),Z7490,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7648,(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),(R Z4791 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1676 u80 80),(R (R Z5848 u62 62) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2511 113),Z7281,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z344,Z3799,(R Z7775 u64 64),Z344⟩,⟨Z1242,Z5004,Z1242,Z1242⟩,⟨Z1943,Z6364,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7355 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z615,Z4236,Z615,Z615⟩,⟨Z1403,(R (R Z5361 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2089,Z6779,Z2089,Z2089⟩,⟨Z2868,Z7425,Z2868,Z2868⟩⟩,⟨⟨Z971,Z4568,Z971,Z971⟩,⟨(R u78 Z1559 78),Z5671,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7087,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3103 124),Z7522,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨Z178,Z3569,Z7676,Z178⟩,⟨Z1126,(R Z4848 u8 8),Z1126,Z1126⟩,⟨Z1774,Z6176,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z398,Z3881,Z7797,Z398⟩,⟨Z1292,(R (R Z5056 u62 62) u126 126),Z1292,Z1292⟩,⟨Z1986,Z6478,Z1986,Z1986⟩,⟨Z2763,(R (R Z7371 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4306 u62 62) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u26 Z1425 26),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2886,Z7445,Z2886,Z2886⟩⟩,⟨⟨Z998,Z4618,Z998,Z998⟩,⟨Z1586,(R (R Z5730 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2316 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3239,Z7567,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3258,Z7573,(R u1 Z4 1)⟩,⟨Z1003,(R (R Z4642 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1591,(R (R Z5745 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R (R Z7178 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z183,Z3589,(R Z7684 u64 64),Z183⟩,⟨Z1132,(R Z4860 u8 8),Z1132,Z1132⟩,⟨Z1781,(R (R Z6234 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R Z7822 u64 64),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),Z5199,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1996,Z6500,Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4363 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1447,(R (R Z5479 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2177,Z6809,Z2177,Z2177⟩,⟨Z2891,Z7451,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7598,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4704 u62 62) u126 126),Z1025,Z1025⟩,⟨(R Z1623 u87 87),(R (R Z5781 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7200,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3653,(R Z7704 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1155,(R Z4885 u8 8),Z1155,Z1155⟩,⟨Z1859,(R (R Z6278 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4044 u8 8) u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),Z5259,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R Z6628 u64 64),Z2046,Z2046⟩,⟨Z2816,(R (R Z7393 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z830,(R (R (R Z4414 u62 62) u87 87) u126 126),Z830,Z830⟩,⟨Z1493,(R Z5541 u87 87),Z1493,Z1493⟩,⟨(R u107 Z2226 107),Z6843,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7477,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3434,(R Z7632 u64 64),Z88⟩,⟨Z1042,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1656,Z5819,Z1656,Z1656⟩,⟨(R Z2483 u80 80),Z7246,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z300,Z3760,Z7742,Z300⟩,⟨Z1208,Z4942,Z1208,Z1208⟩,⟨Z1887,Z6314,Z1887,Z1887⟩,⟨(R u124 Z2665 124),(R (R Z7343 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z589,Z4118,Z589,Z589⟩,⟨Z1385,(R (R Z5312 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2077,(R (R Z6766 u16 16) u80 80),Z2077,Z2077⟩,⟨Z2847,Z7412,Z2847,Z2847⟩⟩,⟨⟨(R Z931 u90 90),Z4516,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1516,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1516,Z1516⟩,⟨(R u43 Z2243 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3091 124),Z7504,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7655,Z161⟩,⟨Z1100,(R Z4805 u8 8),Z1100,Z1100⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5864 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3826,Z7782,(R Z351 u87 87)⟩,⟨Z1247,(R (R Z5019 u62 62) u126 126),Z1247,Z1247⟩,⟨(R Z1966 u6 6),Z6428,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2713 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4252,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1410,Z5375,Z1410,Z1410⟩,⟨Z2094,Z6786,Z2094,Z2094⟩,⟨Z2874,Z7432,Z2874,Z2874⟩⟩,⟨⟨Z986,(R (R Z4583 u62 62) u126 126),Z986,Z986⟩,⟨Z1575,Z5693,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z7110,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),Z7532,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,Z7578,(R u65 Z20 65)⟩,⟨Z1007,Z4656,Z1007,Z1007⟩,⟨Z1602,Z5754,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R (R Z7182 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3614,Z7689,Z187⟩,⟨Z1136,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1136,Z1136⟩,⟨(R u107 Z1818 107),(R (R Z6246 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z463,(R Z3976 u8 8),Z7834,Z463⟩,⟨(R u26 Z1310 26),(R Z5223 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2017,Z6528,Z2017,Z2017⟩,⟨(R Z2785 u126 126),(R (R Z7381 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4378 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1458 124),(R (R Z5501 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z7456,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7602,(R u1 Z39 1)⟩,⟨Z1029,(R (R Z4715 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1627,Z5791,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7223,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7719,(R u65 Z239 65)⟩,⟨Z1161,(R Z4894 u8 8),Z1161,Z1161⟩,⟨Z1867,(R (R Z6288 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2647,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u107 Z548 107),Z4064,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1326 26),Z5267,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,Z6674,Z2050,Z2050⟩,⟨Z2830,Z7398,Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4470,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1497,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z6851,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7482 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z7637,(R u65 Z115 65)⟩,⟨Z1065,(R Z4779 u8 8),Z1065,Z1065⟩,⟨Z1664,(R (R Z5830 u62 62) u126 126),Z1664,Z1664⟩,⟨(R u49 Z2490 49),Z7253,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3764,Z7759,(R Z323 u8 8)⟩,⟨Z1216,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1216,Z1216⟩,⟨(R u45 Z1892 45),Z6334,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2669 124),(R (R Z7347 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z594,Z4206,Z594,Z594⟩,⟨Z1390,(R Z5330 u87 87),Z1390,Z1390⟩,⟨Z2082,(R (R Z6770 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2856,Z7417,Z2856,Z2856⟩⟩,⟨⟨Z936,Z4540,Z936,Z936⟩,⟨(R u26 Z1520 26),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2249 43),(R (R Z7059 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3096 124),Z7509,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3525,Z7663,(R Z166 u8 8)⟩,⟨Z1108,(R (R Z4817 u8 8) u87 87),Z1108,Z1108⟩,⟨Z1743,Z5976,Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3831,Z7787,(R u70 Z383 70)⟩,⟨(R Z1251 u87 87),(R (R Z5027 u62 62) u126 126),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u70 Z1973 70),Z6456,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4268,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1414 26),(R (R Z5388 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2098,(R Z6792 u64 64),Z2098,Z2098⟩,⟨Z2878,Z7438,Z2878,Z2878⟩⟩,⟨⟨Z991,Z4592,Z991,Z991⟩,⟨Z1579,(R (R Z5707 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z7125,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3153 u126 126),(R Z7538 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,Z7585,(R u65 Z24 65)⟩,⟨Z1016,Z4680,Z1016,Z1016⟩,⟨Z1610,Z5763,Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3618,Z7695,Z191⟩,⟨(R u70 Z1141 70),(R Z4872 u8 8),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u107 Z1830 107),(R (R Z6254 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3996 u8 8) u87 87),(R Z7851 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1314 26),(R Z5229 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2022,Z6562,Z2022,Z2022⟩,⟨Z2796,(R (R Z7385 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z761,(R Z4386 u87 87),Z761,Z761⟩,⟨Z1467,(R Z5522 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2212 43),Z6821,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2956 26),(R Z7460 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7612,(R u65 Z64 65)⟩,⟨Z1033,(R (R Z4730 u62 62) u126 126),Z1033,Z1033⟩,⟨(R Z1647 u64 64),Z5798,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7228,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3691,(R Z7731 u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1167,(R (R (R Z4903 u8 8) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1877,Z6298,Z1877,Z1877⟩,⟨(R Z2652 u60 60),(R (R Z7335 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4084,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R (R Z5283 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2055,(R Z6700 u64 64),Z2055,Z2055⟩,⟨(R Z2837 u87 87),Z7402,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4484,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1503,(R Z5554 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z6863,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7486,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z7643,(R u65 Z125 65)⟩,⟨(R Z1090 u87 87),(R Z4787 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1673,Z5843,Z1673,Z1673⟩,⟨(R u113 Z2508 113),Z7263,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z333,Z3774,Z7772,Z333⟩,⟨Z1239,Z4997,Z1239,Z1239⟩,⟨(R u109 Z1930 109),(R Z6346 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2674 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4216,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R Z5339 u87 87),Z1394,Z1394⟩,⟨Z2086,(R (R Z6775 u16 16) u80 80),Z2086,Z2086⟩,⟨(R Z2865 u64 64),(R Z7422 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z959,Z4552,Z959,Z959⟩,⟨Z1547,Z5662,Z1547,Z1547⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3100 124),Z7517,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z174,Z3546,Z7673,Z174⟩,⟨Z1122,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z1122,Z1122⟩,⟨Z1768,Z6148,Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3868,Z7792,(R u70 Z391 70)⟩,⟨(R u26 Z1255 26),(R (R Z5045 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u70 Z1982 70),Z6464,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2750,(R (R Z7368 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u109 Z660 109),Z4280,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,(R (R Z5410 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6796,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7442,Z2882,Z2882⟩⟩,⟨⟨Z995,Z4608,Z995,Z995⟩,⟨Z1583,(R (R Z5715 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2313 109),Z7138,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),Z7552,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3309 124),Z7593,(R u65 Z28 65)⟩,⟨Z1020,Z4696,Z1020,Z1020⟩,⟨(R Z1619 u87 87),Z5770,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2357 109),Z7192,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,Z7700,(R u1 Z206 1)⟩,⟨Z1151,(R Z4878 u8 8),Z1151,Z1151⟩,⟨Z1850,(R (R Z6262 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4016 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1318 26),Z5248,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2038,Z6596,Z2038,Z2038⟩,⟨Z2804,(R (R Z7389 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R Z773 u80 80),(R Z4396 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1487,(R Z5532 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2222 43),Z6825,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7468,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R Z7622 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1038,(R Z4741 u8 8),Z1038,Z1038⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5809 u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7238,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3716,Z7737,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1202,Z4931,Z1202,Z1202⟩,⟨Z1882,Z6306,Z1882,Z1882⟩,⟨Z2660,(R (R Z7339 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨Z1371,(R (R Z5305 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2063,(R (R Z6748 u16 16) u80 80),Z2063,Z2063⟩,⟨Z2841,Z7408,Z2841,Z2841⟩⟩,⟨⟨Z906,(R (R Z4508 u62 62) u126 126),Z906,Z906⟩,⟨Z1510,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z6875,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3085 124),Z7492,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7649,(R u65 Z130 65)⟩,⟨Z1095,(R Z4794 u8 8),Z1095,Z1095⟩,⟨(R Z1677 u80 80),(R (R Z5852 u62 62) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2512 113),Z7288,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3800,Z7776,(R Z347 u87 87)⟩,⟨Z1243,Z5006,Z1243,Z1243⟩,⟨Z1955,Z6384,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R (R Z7356 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z616 u80 80),Z4240,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1404,Z5362,Z1404,Z1404⟩,⟨Z2090,Z6780,Z2090,Z2090⟩,⟨Z2869,Z7426,Z2869,Z2869⟩⟩,⟨⟨Z982,Z4572,Z982,Z982⟩,⟨(R (R Z1567 u90 90) u126 126),Z5672,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2275 107),Z7092,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3104 124),Z7526,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨Z179,Z3572,Z7678,Z179⟩,⟨(R u70 Z1127 70),(R Z4850 u8 8),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1775,Z6196,Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3882,Z7812,(R Z404 u80 80)⟩,⟨Z1293,(R Z5194 u87 87),Z1293,Z1293⟩,⟨(R u70 Z1987 70),Z6480,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2764,(R (R Z7372 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4308 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1427 26),Z5448,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,Z7447,Z2887,Z2887⟩⟩,⟨⟨Z999,Z4620,Z999,Z999⟩,⟨Z1587,Z5734,Z1587,Z1587⟩,⟨(R u109 Z2317 109),(R (R Z7174 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3241,Z7568,Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3260,Z7574,(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4644 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1592,(R (R Z5748 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2323 109),(R (R Z7179 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z184,Z3591,(R Z7686 u64 64),Z184⟩,⟨(R u70 Z1133 70),(R Z4861 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1782,(R (R Z6236 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3910,Z7823,Z455⟩,⟨Z1306,(R (R Z5206 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2006,Z6502,Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R (R Z7377 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4364 u62 62) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u124 Z1448 124),(R (R Z5486 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2178,Z6810,Z2178,Z2178⟩,⟨Z2892,(R Z7452 u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,Z7599,(R u65 Z34 65)⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨(R Z1624 u87 87),(R (R Z5784 u62 62) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7201 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,Z7708,(R u65 Z232 65)⟩,⟨Z1158,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1158,Z1158⟩,⟨Z1862,(R (R Z6280 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4048 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),Z5260,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨Z2818,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4415 u62 62) u87 87) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1494,(R Z5544 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2227 107),Z6844,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7479,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z7633,(R u1 Z89 1)⟩,⟨Z1044,(R (R Z4770 u8 8) u87 87),Z1044,Z1044⟩,⟨Z1658,(R (R Z5821 u62 62) u126 126),Z1658,Z1658⟩,⟨(R Z2484 u80 80),(R Z7247 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z315,Z3761,Z7743,Z315⟩,⟨Z1210,(R (R Z4950 u62 62) u126 126),Z1210,Z1210⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,⟨Z2666,(R (R Z7344 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1387,(R (R Z5325 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2078,(R (R Z6767 u16 16) u80 80),Z2078,Z2078⟩,⟨Z2850,Z7413,Z2850,Z2850⟩⟩,⟨⟨Z932,Z4520,Z932,Z932⟩,⟨Z1517,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1517,Z1517⟩,⟨(R u43 Z2244 43),(R (R Z7055 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3093 124),Z7506,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,Z7656,(R Z162 u8 8)⟩,⟨Z1102,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5868 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3827,Z7783,(R Z352 u87 87)⟩,⟨(R Z1248 u87 87),Z5021,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z1967 u6 6),Z6434,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2714 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4258 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1411,(R (R Z5380 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2095,Z6788,Z2095,Z2095⟩,⟨Z2875,(R Z7433 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4584 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1576,(R (R Z5696 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z7115,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),Z7533,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3295 124),Z7579,(R u65 Z21 65)⟩,⟨Z1008,(R (R Z4666 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1604,Z5756,Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R (R Z7183 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z188,Z3615,Z7691,Z188⟩,⟨(R u70 Z1137 70),(R Z4867 u8 8),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1819 107),(R (R Z6248 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u26 Z473 26),(R Z3984 u8 8),Z7837,(R u26 Z473 26)⟩,⟨(R u26 Z1311 26),(R Z5224 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2018,(R Z6530 u64 64),Z2018,Z2018⟩,⟨(R Z2786 u126 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4380 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 Z1459 124),(R (R Z5504 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2203,Z6814,Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z7457,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7604 u64 64),(R u1 Z44 1)⟩,⟨Z1030,(R (R Z4716 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1630,Z5792,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7225,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3684,Z7721,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1162,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1162,Z1162⟩,⟨Z1870,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1870,Z1870⟩,⟨(R Z2649 u60 60),(R (R Z7332 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4068 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),Z5270,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,Z6678,Z2051,Z2051⟩,⟨Z2834,Z7399,Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1498,(R Z5550 u87 87),Z1498,Z1498⟩,⟨(R u107 Z2232 107),Z6852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7483,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7639,(R u65 Z116 65)⟩,⟨Z1068,(R (R (R Z4782 u8 8) u62 62) u126 126),Z1068,Z1068⟩,⟨Z1666,(R (R Z5833 u62 62) u126 126),Z1666,Z1666⟩,⟨(R u49 Z2505 49),Z7255,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z3765,Z7764,Z328⟩,⟨Z1219,Z4992,Z1219,Z1219⟩,⟨(R u109 Z1918 109),Z6336,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2671 124),(R (R Z7348 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z599,Z4208,Z599,Z599⟩,⟨Z1391,(R Z5331 u87 87),Z1391,Z1391⟩,⟨Z2083,(R (R Z6771 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2859,Z7418,Z2859,Z2859⟩⟩,⟨⟨Z941,(R (R Z4546 u62 62) u126 126),Z941,Z941⟩,⟨Z1521,Z5653,Z1521,Z1521⟩,⟨(R u43 Z2251 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3097 124),(R Z7511 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3528,Z7664,(R Z167 u8 8)⟩,⟨Z1110,(R (R Z4819 u8 8) u87 87),Z1110,Z1110⟩,⟨Z1754,Z5982,Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z3854,Z7788,Z385⟩,⟨(R Z1252 u87 87),(R (R Z5034 u62 62) u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z1975,Z6458,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4270,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1415 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2099,Z6793,Z2099,Z2099⟩,⟨Z2879,Z7439,Z2879,Z2879⟩⟩,⟨⟨Z992,Z4596,Z992,Z992⟩,⟨Z1580,Z5709,Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z7129,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z7588,(R u65 Z25 65)⟩,⟨Z1017,(R (R Z4686 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1611,Z5764,Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z7189,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z192,Z3619,(R Z7696 u64 64),Z192⟩,⟨Z1143,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1143,Z1143⟩,⟨Z1833,(R (R Z6256 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4004 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1315 26),(R Z5230 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2029,Z6564,Z2029,Z2029⟩,⟨Z2797,(R (R Z7386 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z764,(R Z4388 u87 87),Z764,Z764⟩,⟨Z1468,(R Z5523 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z6822,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),Z7464,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7613,(R u65 Z65 65)⟩,⟨Z1035,(R (R Z4732 u62 62) u126 126),Z1035,Z1035⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5800 u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2435,Z7234,Z2435,Z2435⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3707,(R Z7732 u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1170,Z4926,Z1170,Z1170⟩,⟨Z1878,Z6300,Z1878,Z1878⟩,⟨(R Z2653 u60 60),(R (R Z7336 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4088,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1361,(R (R Z5290 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2057,(R Z6710 u64 64),Z2057,Z2057⟩,⟨(R Z2838 u87 87),Z7405,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z883,Z4490,Z883,Z883⟩,⟨Z1506,(R Z5555 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3079 124),(R Z7487 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7646,(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R Z4788 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1674 u80 80),(R (R Z5845 u62 62) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),(R Z7264 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z335,Z3793,Z7773,Z335⟩,⟨Z1240,(R (R Z5000 u62 62) u126 126),Z1240,Z1240⟩,⟨(R u109 Z1931 109),(R Z6348 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R (R Z7353 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z613 u80 80),Z4220,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,Z5352,Z1395,Z1395⟩,⟨Z2087,(R (R Z6777 u16 16) u80 80),Z2087,Z2087⟩,⟨(R Z2866 u64 64),Z7423,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z960,Z4556,Z960,Z960⟩,⟨(R u78 Z1548 78),Z5666,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2272 107),Z7077,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3101 124),Z7519,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨Z175,Z3559,Z7674,Z175⟩,⟨(R u70 Z1124 70),(R (R Z4825 u8 8) u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1771,(R (R Z6170 u16 16) u80 80),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3875,(R Z7793 u64 64),(R u70 Z392 70)⟩,⟨(R u26 Z1258 26),(R (R Z5049 u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u70 Z1984 70),Z6474,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2756 u62 62),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u109 Z663 109),Z4284,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1421,(R (R Z5413 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2884,(R Z7443 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z996,(R (R Z4614 u62 62) u126 126),Z996,Z996⟩,⟨Z1584,Z5716,Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z7144 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3236 u64 64),Z7558,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3310,Z7595,(R u65 Z29 65)⟩,⟨Z1021,(R (R Z4701 u62 62) u126 126),Z1021,Z1021⟩,⟨(R Z1620 u87 87),(R (R Z5772 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7193,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3635,Z7701,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1152,(R Z4879 u8 8),Z1152,Z1152⟩,⟨Z1853,(R (R Z6264 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,(R Z4032 u8 8),Z512,Z512⟩,⟨(R u26 Z1319 26),(R (R Z5256 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2041,(R Z6598 u64 64),Z2041,Z2041⟩,⟨Z2807,(R (R Z7390 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R Z774 u80 80),(R Z4404 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1488,(R Z5535 u87 87),Z1488,Z1488⟩,⟨(R u43 Z2223 43),(R Z6828 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),Z7469,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,Z7627,(R u65 Z69 65)⟩,⟨Z1039,(R Z4743 u8 8),Z1039,Z1039⟩,⟨Z1652,(R (R Z5812 u62 62) u126 126),Z1652,Z1652⟩,⟨(R (R Z2459 u16 16) u64 64),Z7239,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3756,Z7738,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1203,Z4932,Z1203,Z1203⟩,⟨Z1884,Z6308,Z1884,Z1884⟩,⟨Z2661,(R (R Z7340 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R Z586 u16 16),Z4108,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1381,Z5306,Z1381,Z1381⟩,⟨Z2066,Z6760,Z2066,Z2066⟩,⟨Z2843,Z7409,Z2843,Z2843⟩⟩,⟨⟨Z921,Z4510,Z921,Z921⟩,⟨Z1513,(R Z5567 u87 87),Z1513,Z1513⟩,⟨(R u107 Z2240 107),Z6879,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3087 124),(R Z7500 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z7651 u64 64),Z141⟩,⟨Z1096,(R Z4795 u8 8),Z1096,Z1096⟩,⟨Z1678,(R (R Z5855 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R Z7289 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z348,Z3810,Z7777,Z348⟩,⟨Z1244,(R (R Z5010 u62 62) u126 126),Z1244,Z1244⟩,⟨Z1960,Z6404,Z1960,Z1960⟩,⟨(R u49 Z2694 49),(R (R Z7357 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4246 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1407,Z5363,Z1407,Z1407⟩,⟨Z2091,Z6781,Z2091,Z2091⟩,⟨Z2870,Z7428,Z2870,Z2870⟩⟩,⟨⟨(R Z983 u87 87),Z4576,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1572,(R (R Z5678 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7098,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3105,Z7527,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z180,Z3575,Z7679,Z180⟩,⟨Z1128,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1128,Z1128⟩,⟨Z1778,Z6202,Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7816 u64 64),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),Z5196,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u70 Z1988 70),Z6482,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2772,(R (R Z7373 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4312,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1430,(R (R Z5452 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2155,Z6803,Z2155,Z2155⟩,⟨Z2888,Z7448,Z2888,Z2888⟩⟩,⟨⟨Z1000,Z4624,Z1000,Z1000⟩,⟨Z1588,(R (R Z5736 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2319 109),(R (R Z7175 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,Z7569,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3261,Z7576,(R u1 Z18 1)⟩,⟨Z1005,Z4646,Z1005,Z1005⟩,⟨Z1599,Z5749,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z7180 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3595,(R Z7687 u64 64),Z185⟩,⟨Z1134,(R Z4863 u8 8),Z1134,Z1134⟩,⟨(R u43 Z1789 43),(R (R Z6242 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,(R Z3918 u87 87),Z7828,Z459⟩,⟨(R u26 Z1308 26),Z5207,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2012,Z6504,Z2012,Z2012⟩,⟨Z2783,(R (R Z7378 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4374 u87 87),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5492 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2197,Z6811,Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z7453,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,Z7600,(R u1 Z37 1)⟩,⟨Z1027,(R (R Z4713 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1625,(R (R Z5788 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7215,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,Z7709,(R u65 Z233 65)⟩,⟨Z1159,(R Z4888 u8 8),Z1159,Z1159⟩,⟨Z1864,(R (R Z6282 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2626,(R (R Z7329 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z545 107),Z4056,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1324 26),Z5262,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,Z6660,Z2048,Z2048⟩,⟨Z2819,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1495,(R Z5545 u87 87),Z1495,Z1495⟩,⟨(R u107 Z2228 107),Z6849,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7480,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7634,(R u1 Z91 1)⟩,⟨Z1063,(R Z4772 u8 8),Z1063,Z1063⟩,⟨Z1660,(R (R Z5826 u62 62) u126 126),Z1660,Z1660⟩,⟨(R Z2485 u80 80),Z7248,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z318,Z3762,Z7745,Z318⟩,⟨Z1212,(R (R Z4964 u62 62) u126 126),Z1212,Z1212⟩,⟨Z1889,Z6318,Z1889,Z1889⟩,⟨Z2667,(R (R Z7345 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z591 u16 16),Z4196,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1388,(R Z5328 u87 87),Z1388,Z1388⟩,⟨Z2080,(R (R Z6768 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2852,Z7414,Z2852,Z2852⟩⟩,⟨⟨(R Z933 u90 90),Z4524,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1518,(R Z5580 u87 87),Z1518,Z1518⟩,⟨(R u43 Z2246 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3094 124),Z7507,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3521,Z7658,(R Z164 u8 8)⟩,⟨Z1104,(R (R Z4814 u8 8) u87 87),Z1104,Z1104⟩,⟨Z1731,(R (R Z5871 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3829,Z7784,(R u70 Z380 70)⟩,⟨(R Z1249 u87 87),Z5023,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z1969 u6 6),Z6450,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2718 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4260 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨Z2096,Z6789,Z2096,Z2096⟩,⟨Z2876,Z7434,Z2876,Z2876⟩⟩,⟨⟨Z989,Z4586,Z989,Z989⟩,⟨Z1577,(R (R Z5700 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2301 45),(R Z7117 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),Z7534,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3296 124),Z7580,(R u65 Z22 65)⟩,⟨Z1009,(R (R Z4668 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1605,(R (R Z5759 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R (R Z7184 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z189,Z3616,Z7693,Z189⟩,⟨(R u70 Z1138 70),(R Z4868 u8 8),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u107 Z1827 107),(R (R Z6250 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z3986 u8 8),(R Z7839 u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1312 26),(R Z5225 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2020,(R Z6532 u64 64),Z2020,Z2020⟩,⟨Z2787,(R (R Z7383 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z749 u16 16),(R Z4382 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1460 u90 90),(R (R Z5508 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2204,Z6819,Z2204,Z2204⟩,⟨Z2942,Z7458,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,Z7608,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1031,Z4718,Z1031,Z1031⟩,⟨Z1636,(R (R Z5794 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7226 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3686,(R Z7722 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1164,(R Z4897 u8 8),Z1164,Z1164⟩,⟨Z1873,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1873,Z1873⟩,⟨(R Z2650 u60 60),(R (R Z7333 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1329 26),(R (R Z5275 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2052,Z6690,Z2052,Z2052⟩,⟨(R Z2835 u87 87),Z7400,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1499,(R Z5551 u87 87),Z1499,Z1499⟩,⟨(R u107 Z2233 107),Z6853,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7484,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z7640,(R u65 Z117 65)⟩,⟨Z1076,(R Z4783 u8 8),Z1076,Z1076⟩,⟨Z1669,(R (R Z5837 u62 62) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2506 113),(R Z7256 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z330,Z3767,(R Z7765 u64 64),Z330⟩,⟨(R Z1224 u8 8),Z4993,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z1924 109),Z6342,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2672 124),(R (R Z7349 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z605,Z4212,Z605,Z605⟩,⟨Z1392,(R Z5336 u87 87),Z1392,Z1392⟩,⟨Z2084,(R (R Z6773 u16 16) u80 80),Z2084,Z2084⟩,⟨(R Z2862 u64 64),Z7419,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z957,(R (R Z4548 u62 62) u126 126),Z957,Z957⟩,⟨(R u26 Z1524 26),Z5654,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2269 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3098 124),Z7513,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z172,Z3536,Z7667,Z172⟩,⟨Z1113,(R (R Z4821 u8 8) u87 87),Z1113,Z1113⟩,⟨Z1755,Z5984,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z386,Z3861,(R Z7790 u64 64),Z386⟩,⟨Z1253,Z5036,Z1253,Z1253⟩,⟨(R u70 Z1976 70),Z6460,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4272,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1416 26),(R (R Z5401 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2100,Z6794,Z2100,Z2100⟩,⟨Z2880,Z7440,Z2880,Z2880⟩⟩,⟨⟨Z993,Z4600,Z993,Z993⟩,⟨Z1581,Z5710,Z1581,Z1581⟩,⟨(R u45 Z2310 45),Z7133,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),(R Z7545 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3307 124),Z7589,(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4688 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1614,(R (R Z5766 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z7190,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z193,Z3620,Z7697,Z193⟩,⟨Z1149,(R Z4875 u8 8),Z1149,Z1149⟩,⟨Z1837,(R (R Z6258 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4006 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1316 26),(R Z5234 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2032,Z6586,Z2032,Z2032⟩,⟨Z2801,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z767,(R Z4392 u87 87),Z767,Z767⟩,⟨Z1471,(R Z5527 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2214 43),Z6823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2986 124),Z7465,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3359,Z7618,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1036,(R (R Z4737 u8 8) u87 87),Z1036,Z1036⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5805 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z7236,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3708,Z7733,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1173,Z4928,Z1173,Z1173⟩,⟨Z1879,Z6302,Z1879,Z1879⟩,⟨(R Z2654 u60 60),(R (R Z7337 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z559,Z4092,Z559,Z559⟩,⟨Z1362,(R (R Z5296 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2060,(R Z6712 u64 64),Z2060,Z2060⟩,⟨(R Z2839 u87 87),Z7406,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u26 Z894 26),Z4496,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1507,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z6870,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3082 124),(R Z7488 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7647,(R u65 Z127 65)⟩,⟨Z1093,(R Z4790 u8 8),Z1093,Z1093⟩,⟨(R Z1675 u80 80),Z5846,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2510 113),(R Z7271 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z341,Z3794,Z7774,Z341⟩,⟨Z1241,Z5003,Z1241,Z1241⟩,⟨Z1939,Z6356,Z1939,Z1939⟩,⟨Z2681,(R (R Z7354 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z614 u80 80),Z4224,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1397,Z5353,Z1397,Z1397⟩,⟨Z2088,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2088,Z2088⟩,⟨Z2867,Z7424,Z2867,Z2867⟩⟩,⟨⟨Z970,Z4560,Z970,Z970⟩,⟨(R u78 Z1553 78),(R (R Z5670 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2273 107),Z7079,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3102 124),(R Z7521 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z176,Z3564,Z7675,Z176⟩,⟨Z1125,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1772,(R (R Z6172 u16 16) u80 80),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z395 70),Z3880,(R Z7795 u64 64),(R u70 Z395 70)⟩,⟨Z1280,(R (R Z5052 u62 62) u126 126),Z1280,Z1280⟩,⟨(R u70 Z1985 70),Z6476,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2757,(R (R Z7370 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z664 109),Z4296,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1424 26),(R (R Z5417 u62 62) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,Z7444,Z2885,Z2885⟩⟩,⟨⟨Z997,(R (R Z4616 u62 62) u126 126),Z997,Z997⟩,⟨Z1585,(R (R Z5723 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2315 109),Z7149,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7565 u64 64),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3314 u126 126),(R Z7596 u64 64),(R u65 Z30 65)⟩,⟨Z1022,(R (R Z4702 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1621,Z5773,Z1621,Z1621⟩,⟨(R u109 Z2360 109),Z7196,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3639,Z7702,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1153,(R (R (R Z4881 u8 8) u62 62) u126 126),Z1153,Z1153⟩,⟨Z1856,(R (R Z6270 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4036 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1320 26),Z5257,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R Z6600 u64 64),Z2043,Z2043⟩,⟨Z2810,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z775 u80 80),(R Z4408 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1489,(R Z5538 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z6834,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),Z7474,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z7628,(R u65 Z70 65)⟩,⟨Z1040,(R Z4746 u8 8),Z1040,Z1040⟩,⟨Z1653,(R (R Z5816 u62 62) u126 126),Z1653,Z1653⟩,⟨(R (R Z2460 u16 16) u64 64),Z7242,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3758,Z7739,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1205,(R (R Z4935 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1885,Z6310,Z1885,Z1885⟩,⟨(R u124 Z2662 124),(R (R Z7341 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4114 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1382,(R (R Z5308 u62 62) u126 126),Z1382,Z1382⟩,⟨(R Z2072 u8 8),(R (R Z6764 u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2844,(R Z7410 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z922,Z4512,Z922,Z922⟩,⟨Z1514,(R Z5568 u87 87),Z1514,Z1514⟩,⟨(R u107 Z2241 107),(R (R Z7037 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3089 124),Z7501,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z149,Z3506,Z7652,Z149⟩,⟨Z1097,(R (R (R Z4797 u8 8) u62 62) u126 126),Z1097,Z1097⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5858 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3817,Z7779,(R Z349 u87 87)⟩,⟨Z1245,Z5014,Z1245,Z1245⟩,⟨Z1964,Z6412,Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z618,(R (R Z4248 u62 62) u126 126),Z618,Z618⟩,⟨Z1408,(R (R Z5371 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2092,Z6782,Z2092,Z2092⟩,⟨Z2872,Z7429,Z2872,Z2872⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4581 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1573,(R (R Z5685 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u107 Z2277 107),Z7099,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7528,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z181,Z3578,Z7682,Z181⟩,⟨(R u70 Z1129 70),(R Z4858 u8 8),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1779,Z6228,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R Z7817 u64 64),(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),Z5197,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u70 Z1989 70),Z6486,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2773,(R (R Z7374 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4361 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1445,(R (R Z5462 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2175,(R Z6805 u64 64),Z2175,Z2175⟩,⟨Z2889,Z7449,Z2889,Z2889⟩⟩,⟨⟨Z1001,Z4632,Z1001,Z1001⟩,⟨Z1589,Z5737,Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R (R Z7176 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7570,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30038 ok30038)
