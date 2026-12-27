import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39848 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3326217) (lf 104463134605326) (lf 155659)) (node (lf 99517413499013) (lf 900827140340645946) (lf 99517413499013) (lf 99517413499013)) (node (lf 96114251527134608856891438) (lf 1144026463994478620) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241820749) (lf 9150512912042392404040) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 3359035) (lf 16375873652) (lf 92919001325701)) (node (lf 33538124898341) (lf 95660598853648) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 7379481348182792060968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 950367283447365652) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3162467) (lf 7674692302657953431590) (lf 44531361898509)) (node (lf 63225610018867) (lf 1144026463994478608) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 927837185984954414) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 720660063086346376) (lf 89620801110044) (lf 8707800054874742849596) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 109961363914776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 112162400469046) (lf 1777863) (lf 1777863)) (node (lf 7986896951) (lf 7674584201973245181964) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 846764700808478740) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 548928) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019320927797406) (lf 783713200876404766) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738600517712) (lf 136353133035596) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3178821) (lf 6936723459416915230756) (lf 11476770955)) (node (lf 130303739125901) (lf 92363272028176) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 918826688061112360) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 14161362986) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220629) (lf 3244399) (lf 134151828045866) (lf 1220629)) (node (lf 8929043885775664726162) (lf 10200776728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 9371900848231422787630) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718383) (lf 107761266884616) (lf 17114718383) (lf 17114718383))) (node (node (lf 837756402512576650) (lf 1335324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610995) (lf 954849988058529820) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 1116994970222854202) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 8781415867995595816972) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 129752305074196) (lf 13221601413)) (node (lf 1333122667058085896) (lf 1008922877850550356) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 97926681115941660810297348) (lf 100066161770526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 139652204838996) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 107763145932836) (lf 81000833945388945089052676)) (node (lf 61027123585067) (lf 1008905279020367888) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947140) (lf 123156577386536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 1098994320172548156) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 136352529055779) (lf 134152364916786) (lf 810731505810817156)) (node (lf 103915996995749) (lf 6641611576436974796824) (lf 103915996995749) (lf 103915996995749)) (node (lf 942163) (lf 954862082686713908) (lf 942163) (lf 942163)) (node (lf 130857723298000) (lf 7674728314962298044424) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 88521357582479) (lf 10940039198) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 1008901980485435420) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711884953) (lf 136351925076026) (lf 16711884953) (lf 16711884953)) (node (lf 1144052310303654074) (lf 9002857861673805905932) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 1062939682751217700) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 16643981379) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4899528711) (lf 109961766567966) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 14161117196) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863553039) (lf 3359063) (lf 8707908128071660404772) (lf 43433863553039)) (node (lf 12819226767) (lf 1144016568389681168) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 139649520484396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 134153572876356) (lf 12282159251)) (node (lf 1499191) (lf 7379535382582227583000) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 7600896327959819272246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 7010429357724455305228) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 352291) (lf 1116999922052169780) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 1144016568389681180) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 1008919572671742016) (lf 2056413) (lf 2056413)) (node (lf 8523620417) (lf 846764700405825550) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 130851414065166) (lf 1204357)) (node (lf 8412526040113757855906) (lf 12483584058) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200551866551) (lf 14227767324) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 9371900862525073948744) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803497552822404) (lf 3211583) (lf 1044938478381236284) (lf 900803497552822404)) (node (lf 59927477723179) (lf 112155286536208) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 810740296198815784) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1826976) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 8560145025396877279270) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 14227767312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 11677466670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182190) (lf 6936723444023752441864) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972865490711134344) (lf 107214597963804) (lf 8781695117560772362300) (lf 972865490711134344)) (node (lf 34638576115755) (lf 9371864807339775852568) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 9371873831031705026614) (lf 2023635) (lf 2023635)) (node (lf 17114800375) (lf 9002749775282748817420) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 90169885884436) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 13423370312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 95668115193886) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 9371900865823608832078) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3342661) (lf 93469494558756) (lf 13624270987)) (node (lf 12684992653) (lf 954855485616750608) (lf 12684992653) (lf 12684992653)) (node (lf 15772262603) (lf 11274813480) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757367775272) (lf 14161510460) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 29139004497941) (lf 3482023) (lf 8560136020396645777450) (lf 29139004497941)) (node (lf 33538661834789) (lf 6715326495137909162008) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858317001) (lf 9372062977818008420398) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 130851011411976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10478164998020038606868) (lf 819744752982736926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001260109995) (lf 900812289282998300) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 9150485882748046737466) (lf 8120901705) (lf 8120901705)) (node (lf 136905708437720) (lf 107761535320076) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9002857866071852417044) (lf 1105927)) (node (lf 15637749927) (lf 14228676692) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 9150422816960100646942) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 139654620758136) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3408207) (lf 130852890460196) (lf 112711552835717)) (node (lf 61026049777679) (lf 100059853537296) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 95669054717996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 1062965524495695952) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 107212987154448) (lf 104466221613116) (lf 954862087250813060)) (node (lf 134702322573477) (lf 95667712540696) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 9371846808334429126708) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 8707908112678497615880) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140627843104918) (lf 878304193193394216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 98960341893148) (lf 35738221912093) (lf 35738221912093)) (node (lf 761883) (lf 927851479636181056) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 8707718963693170966540) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13745036271623) (lf 3522863) (lf 1062940782262845478) (lf 13745036271623)) (node (lf 102816082665643) (lf 17046986878) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512007) (lf 9371864810638310735902) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 950367282910494732) (lf 15906709733) (lf 15906709733))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 6936741474914936373286) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 123151745286160) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523139599) (lf 6863008546213539004462) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 747685508200841224) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 107212584779800) (lf 130857722298476) (lf 6715326495144419672198)) (node (lf 11437512784544503578646) (lf 900803493190172696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 102266795671606) (lf 729159) (lf 729159)) (node (lf 136905641205941) (lf 765699906978791436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 69823350956079) (lf 116553870213148) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 1008922871206674496) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 6936714440123032567822) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 7674692289463813898254) (lf 1204359)) (node (lf 30239724216359) (lf 109964249595968) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015642808479) (lf 17046683676) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 9372062992111659581512) (lf 778319) (lf 778319))) (node (node (lf 900812294652502148) (lf 3350935) (lf 1062953976402378814) (lf 900812294652502148)) (node (lf 59926403915789) (lf 139646432673808) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 100066832859176) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 950352990869733412) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3309929) (lf 8781695105466144456742) (lf 3422724115)) (node (lf 100617462112403) (lf 16643981328) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 112161863598126) (lf 1712209) (lf 1712209)) (node (lf 110621361574202983892762670) (lf 93467615510536) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946378251) (lf 13086752796) (lf 8560226103384309628990) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 116558433779736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 9371900852629469298742) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 7010510422517748121612) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 93468420816916) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1008918479804039244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 98966650126366) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 136353267253326) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3408201) (lf 8560054952304818077732) (lf 1155085)) (node (lf 130304812884133) (lf 1144006672784883728) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 9150485872852442087464) (lf 15772246155) (lf 15772246155)) (node (lf 15638257833) (lf 15839420524) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801187861) (lf 3449251) (lf 8560145027595900534826) (lf 46732801187861)) (node (lf 64324987412517) (lf 6420223625954293252120) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 837768491032854580) (lf 14027448521) (lf 14027448521)) (node (lf 16040960233) (lf 8560136001704948105224) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 1144006672784883740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 112162668904506) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 130851279847436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 747687708834709540) (lf 4765048839)) (node (lf 128104447385737) (lf 15033172003) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840311429) (lf 918821190502973470) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 950362884595482632) (lf 1990851) (lf 1990851))) (node (node (lf 112161729912970) (lf 3539279) (lf 7674692301558441803812) (lf 112161729912970)) (node (lf 11142328850567594819598) (lf 1116992771199516688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510062301325) (lf 11543248940) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 6936606350433440595976) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 112163272884240) (lf 129754989428796) (lf 3691192343)) (node (lf 134702859460757) (lf 7379508360984463310872) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 9150512901047276126260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6051171644292049518604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123705863954585) (lf 11544059948) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685099188) (lf 837769590141796380) (lf 12685099188) (lf 12685099188)) (node (lf 679963) (lf 13422362688) (lf 679963) (lf 679963)) (node (lf 140204310388927) (lf 8781587004781436207116) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 11946688562) (lf 40134926016521)) (node (lf 129205167055019) (lf 837753097467133968) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 9150539910550412492830) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1062965519932293132) (lf 16443613413) (lf 16443613413))) (node (node (lf 113810124955783) (lf 3318163) (lf 103365233573926) (lf 113810124955783)) (node (lf 8781505959233624260750) (lf 918844280247222288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 100067235512366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429720636300764741676) (lf 846764700003172360) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261056275853262868) (lf 918841536568459288) (lf 8560145037491505184828) (lf 1261056275853262868)) (node (lf 105015642841239) (lf 1008889885857677336) (lf 105015642841239) (lf 105015642841239)) (node (lf 679959) (lf 927841584031465526) (lf 679959) (lf 679959)) (node (lf 1117027414004498612) (lf 882793497290637324) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 24741763391493) (lf 954870335600754742) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823216705591) (lf 139646432968732) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1117015860944044096) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 7674593210272011567118) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 7674701296663068655630) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123158389325888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860289795624386718) (lf 9371702681051725103134) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1827023) (lf 9371873843126332932172) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3473729) (lf 1098992669026058320) (lf 2885804043)) (node (lf 11611234445) (lf 1144001175226662928) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 8264979106917989695528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1062965521542905892) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3309933) (lf 114360618450986) (lf 10403094675)) (node (lf 102816619585683) (lf 83567178907672) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 113261375242286) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 8560054936911655288840) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579275) (lf 113260637044764) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648939) (lf 9372062965723380514840) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 139650191573046) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 7010528436916257636364) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 103364025614356) (lf 11074084997)) (node (lf 57727112241161) (lf 1144026463994478659) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336097181701) (lf 7379517371482252951582) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 123159530176596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3342667) (lf 6936777502612443775012) (lf 24740957921293)) (node (lf 1433647) (lf 1116988373152940048) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 8265069178910537269288) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 1044951124644003900) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190661) (lf 3359103) (lf 103366038880306) (lf 99516071190661)) (node (lf 64325524299797) (lf 9150341748868272947224) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101206733) (lf 9371783757939645825076) (lf 15101206733) (lf 15101206733)) (node (lf 1958097) (lf 7231979435594699227144) (lf 1958097) (lf 1958097))) (node (node (lf 10551960982613777367054) (lf 1008913529518686238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026805) (lf 819750793317302300) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950553) (lf 113262180548666) (lf 16711950553) (lf 16711950553)) (node (lf 17114816747) (lf 7674692288364302270476) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 855774099891798052) (lf 13355786375)) (node (lf 32438747504683) (lf 1144037461594194016) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 1116979577060065310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 87970326142988) (lf 7315726437) (lf 7315726437))) (node (node (lf 43431850270731) (lf 3424597) (lf 9002857874867945439268) (lf 43431850270731)) (node (lf 16040452267) (lf 900822184887795728) (lf 16040452267) (lf 16040452267)) (node (lf 130305886822541) (lf 116559775957036) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 8559919828922833928200) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 1597456) (lf 114361960628286) (lf 10671562903)) (node (lf 1098981675319574676) (lf 9371756720948718764056) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206549) (lf 136351522422836) (lf 134705007206549) (lf 134705007206549)) (node (lf 64329148440629) (lf 7674485122781442850828) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 123156108132504) (lf 878304193596047406) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738356244535) (lf 102258876825628) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 1117004865827602496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148553160883421374) (lf 720657313769357326) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 13154648132) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 10200743952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9372062969021915398174) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1004406080526581774) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837190347636870) (lf 3473761) (lf 129753513033766) (lf 927837190347636870)) (node (lf 11678351528) (lf 1144024264971190288) (lf 11678351528) (lf 11678351528)) (node (lf 100949364644899552838074382) (lf 9150422825756193669166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 6272631650169745866760) (lf 15906676941) (lf 15906676941))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 8560172059089269456956) (lf 84122774184073)) (node (lf 855784546461073558) (lf 7527172385566955733016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 1144014369366474806) (lf 974871) (lf 974871)) (node (lf 1117027413064843444) (lf 6272631652368769122316) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638307647519) (lf 1144024264971190300) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 17046683712) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8707628892800135020558) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 918841538850160698) (lf 125906229502117) (lf 125906229502117)) (node (lf 96114251522628260181950494) (lf 13825064988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820701) (lf 113263120072776) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3391803) (lf 855787294031331388) (lf 110511187370117)) (node (lf 24741897609229) (lf 102258473926672) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 8264925063722461151272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1062965520469164052) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3228003) (lf 8560136018197622521894) (lf 44531361898505)) (node (lf 32439284424723) (lf 1117005965339246608) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 954858784151830574) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 8781388844198808289288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969714099905612644488) (lf 107212987154460) (lf 8781587031169715273788) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 9371846792941266337816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 9371864823832450269238) (lf 2023641) (lf 2023641)) (node (lf 8523800679) (lf 8560027917512914272268) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3424537) (lf 855771900063236116) (lf 1089541)) (node (lf 100617059360903) (lf 1597504) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592317) (lf 7822203200455068467230) (lf 4362592317) (lf 4362592317)) (node (lf 123709890896033) (lf 9372062994310682837068) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624254603) (lf 3195205) (lf 7010510435711887654948) (lf 13624254603)) (node (lf 12684992677) (lf 900812289282998288) (lf 12684992677) (lf 12684992677)) (node (lf 5302231115) (lf 927833887450071080) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004648) (lf 1062965521945559082) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 46730922074131) (lf 3285391) (lf 7010609518202224869418) (lf 46730922074131)) (node (lf 8929061900174174208146) (lf 1143997876691763224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395921) (lf 9150593962542034059310) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 114358336749576) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537050976269) (lf 548892) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911211163) (lf 10603446300) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 12482773050) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238745) (lf 97865930522636) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 134150351650836) (lf 11074183301)) (node (lf 11342766245) (lf 14227767331) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943859833552900) (lf 9371765731446508404766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 136354475212896) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 114360215797796) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 1116991671687872528) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 9371954888128416448552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016041) (lf 950373883738456132) (lf 16712016041) (lf 16712016041))) (node (node (lf 954846693886673028) (lf 107212584452112) (lf 7010609522600271380530) (lf 954846693886673028)) (node (lf 103915996995733) (lf 783709902341521432) (lf 103915996995733) (lf 103915996995733)) (node (lf 679955) (lf 12080119860) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771))) (node (node (lf 105014166282391) (lf 13087522846) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064438813) (lf 11677319196) (lf 33539064438813) (lf 33539064438813)) (node (lf 761939) (lf 9372062984415078187066) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 7231979437793722482700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 1071946882005975076) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 16644595832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 9371846796239801221150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 950362884863918092) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863667727) (lf 3424599) (lf 8781695104366632828964) (lf 43433863667727)) (node (lf 16040583343) (lf 109955995140112) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 810743594733699118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 819744752580083736) (lf 127557308317776) (lf 10671546503)) (node (lf 34638307680295) (lf 8264979098121896673304) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 7822257256844736544822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 7231790286609372577804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 109955995140124) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1117005965339246656) (lf 1810587) (lf 1810587)) (node (lf 8120967233) (lf 1062937482520002574) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 134149948997646) (lf 1335429)) (node (lf 8412490009117514285188) (lf 12482797626) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911243935) (lf 1144030862041055260) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832804045) (lf 123158724870216) (lf 14832804045) (lf 14832804045))) (node (node (lf 900812293645844612) (lf 3244351) (lf 1062952876890751036) (lf 900812293645844612)) (node (lf 59926403964941) (lf 113254932381712) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 98967321215016) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 116011094507580) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851340) (lf 3178857) (lf 8707718977986822127654) (lf 1225023080250851340)) (node (lf 92487031319405306755432466) (lf 1117015860944044048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 1144009971319963694) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503516619794991923246) (lf 7010510420318724866056) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972865490711117960) (lf 102265520603164) (lf 8781713131959281877052) (lf 972865490711117960)) (node (lf 94902964506261946789871642) (lf 113259898847256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 8265096208204882935862) (lf 1728663) (lf 1728663)) (node (lf 16712130791) (lf 6272640659568023879692) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 6936714443421567451156) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 1144024269602144328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 9371729702649489375262) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 9150593980134220103758) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476885643) (lf 3293511) (lf 6936741473815424745508) (lf 11476885643)) (node (lf 15906349229) (lf 1008898681950502928) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 1144006672785080360) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757233557544) (lf 14161576004) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 46731190542357) (lf 3178869) (lf 8707709972986590625834) (lf 46731190542357)) (node (lf 33538661834773) (lf 711652308303462424) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 139649654702126) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452463) (lf 7010609499510527197192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606860) (lf 878301993499017246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7010609527555859234970) (lf 918826688060915740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 109963645616186) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521933528) (lf 114358605185036) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 7674701299961603538964) (lf 1006706695)) (node (lf 128104447402121) (lf 1144030866671910996) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377215173) (lf 102265185058846) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 630578720192692232) (lf 1990891) (lf 1990891))) (node (node (lf 94567463469188) (lf 3440975) (lf 134151425392676) (lf 94567463469188)) (node (lf 61027123585039) (lf 900819985864507408) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871693) (lf 98967589650476) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1099008065611399276) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 107214597963792) (lf 107764756545596) (lf 1237015)) (node (lf 134702322573461) (lf 9371729699350954491928) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 9150503893848021368884) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 8781695088973470040072) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104910) (lf 11275624488) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 1116991671687872540) (lf 33538661785629) (lf 33538661785629)) (node (lf 778267) (lf 954873077803057216) (lf 778267) (lf 778267)) (node (lf 140204578889967) (lf 7674728317161321299980) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 11409817642) (lf 13745036271621)) (node (lf 102815948431499) (lf 17046683715) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 9150512888952648220702) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 936825693877698572) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3391835) (lf 7010528451209908797478) (lf 96217938911371)) (node (lf 105015105904783) (lf 136347495432208) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 819750793988456494) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639370194860933164) (lf 765699906710355976) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1253401) (lf 900809545872900120) (lf 134156257230956) (lf 1253401)) (node (lf 11437512780695877238806) (lf 918817891968090136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974937) (lf 9371783759039157452854) (lf 974937) (lf 974937)) (node (lf 136905641074869) (lf 10738565132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 123151745286172) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1117009263874179136) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 8707601871202370748430) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 8560136005003482988558) (lf 1335431)) (node (lf 30239724199943) (lf 112163272884288) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200551833775) (lf 6715371534432717832222) (lf 140200551833775) (lf 140200551833775)) (node (lf 1040479) (lf 139651399532616) (lf 1040479) (lf 1040479))) (node (node (lf 1138699) (lf 3375425) (lf 1098982773421408318) (lf 1138699)) (node (lf 59927477723149) (lf 86865713807376) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 9371765736944066543656) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 14161313828) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422773267) (lf 3342697) (lf 97867943788586) (lf 3422773267)) (node (lf 133602945179827) (lf 1144050653250650128) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 9371864819434403758126) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 6936741458422261956616) (lf 17114718443) (lf 17114718443))) (node (node (lf 3959660571) (lf 109962102112284) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559987) (lf 9371900836136794882072) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 123157516910646) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 7674593209172499939340) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 97866467393556) (lf 4630814725)) (node (lf 1384489) (lf 1117004870861127756) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9371756724247253647390) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 9372062995410194464846) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3424585) (lf 8707628904894762926116) (lf 15944059559947)) (node (lf 130303739076749) (lf 11543085072) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 109962437656616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 15972810835) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190675) (lf 3187075) (lf 8707718980185845383210) (lf 99516071190675)) (node (lf 64324987412501) (lf 6862945483724127797272) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206735) (lf 8264979113515059462196) (lf 15101206735) (lf 15101206735)) (node (lf 1958125) (lf 8707709954294892953608) (lf 1958125) (lf 1958125))) (node (node (lf 10551960965571011592206) (lf 918823944785068062) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 819749693805658140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885013) (lf 9371864826031473524794) (lf 16711885013) (lf 16711885013)) (node (lf 8523833451) (lf 134149814779916) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 765702107344224292) (lf 9597689991)) (node (lf 15637749897) (lf 15033720928) (lf 15637749897) (lf 15637749897)) (node (lf 8412670172896167502018) (lf 927828389891932190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1004406080123928584) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3244369) (lf 8560136017098110894116) (lf 918828891447050372)) (node (lf 11745452199) (lf 12214255632) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 109962706092076) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 7010393326728413020168) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691241495) (lf 123158389325840) (lf 130854501072956) (lf 3691241495)) (node (lf 134702322458773) (lf 7600869289869380583448) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 113261777895476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 6272532573176966791180) (lf 2007157) (lf 2007157))) (node (node (lf 10805821592) (lf 13087637548) (lf 10805821592) (lf 10805821592)) (node (lf 12685099180) (lf 100059853537308) (lf 12685099180) (lf 12685099180)) (node (lf 1007691) (lf 1144024264971190336) (lf 1007691) (lf 1007691)) (node (lf 1148555360443678942) (lf 8707908114877520871436) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 846774597218435122) (lf 40134926082057)) (node (lf 129205167022219) (lf 83567178874896) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535120453641) (lf 116558836432926) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1098994316951322636) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198828687) (lf 3375457) (lf 104464745218086) (lf 113811198828687)) (node (lf 1433773) (lf 954873077803057168) (lf 1433773) (lf 1433773)) (node (lf 100948774286038799349235726) (lf 9371765740242601426990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194458083372) (lf 1062937482117349384) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1261056275853262856) (lf 927831143637172248) (lf 8707718990081450033212) (lf 1261056275853262856)) (node (lf 135802505322675) (lf 1116976278525181976) (lf 135802505322675) (lf 135802505322675)) (node (lf 778311) (lf 954863182198341686) (lf 778311) (lf 778311)) (node (lf 1117027414004367540) (lf 936836692819181580) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 55528894341157) (lf 1008906383028650038) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576082975) (lf 918844280247222300) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 15033172032) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 93468018163726) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 8707800029585975410702) (lf 1597579)) (node (lf 100617059377319) (lf 136352529055808) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 94568603549726) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 2089183) (lf 116561923440716) (lf 2089183) (lf 2089183))) (node (node (lf 5033287691) (lf 3506497) (lf 1062977066146562152) (lf 5033287691)) (node (lf 15906218155) (lf 783718697226534928) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 102265856147496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 11140751398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3342701) (lf 127554758180906) (lf 12013707411)) (node (lf 133603213631667) (lf 900803493189877784) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 9371873826633658515502) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 8707628889501600137224) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550660251) (lf 116559171977244) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 139648178307096) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288981) (lf 900822184887844922) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 7674611223571009454092) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 104463537258516) (lf 13221568645)) (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 7527091324072197799966) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 9371954912317672259668) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3375437) (lf 9002812838871671652388) (lf 42333143965709)) (node (lf 34637770743847) (lf 11677319184) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 9150512894450206359592) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1062965523153518652) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235077) (lf 3383707) (lf 114361155321906) (lf 117108257235077)) (node (lf 64324987297813) (lf 92369177608216) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 900818886352961588) (lf 15101206729) (lf 15101206729)) (node (lf 1941737) (lf 7674701293364533772296) (lf 1941737) (lf 1941737))) (node (node (lf 86441664369572064459407374) (lf 1116979577059827742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 837765192095219740) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 9150539925943575281722) (lf 15101272217) (lf 15101272217)) (node (lf 17114816699) (lf 8560136003903971360780) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134610055) (lf 3260715) (lf 882795697656070180) (lf 10134610055)) (node (lf 25841543503883) (lf 1144037463741677664) (lf 25841543503883) (lf 25841543503883)) (node (lf 8412670172895966150788) (lf 10603724830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 116009215295500) (lf 7852597349) (lf 7852597349))) (node (node (lf 43431850270727) (lf 3473749) (lf 8707718976887310499876) (lf 43431850270727)) (node (lf 12819226791) (lf 1008908577555300368) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 123156845821996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 720654014831771656) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 139651063988240) (lf 129755123646526) (lf 10268893319)) (node (lf 1098977826827436180) (lf 819738699360550936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 139650057355316) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 8707502790911056789516) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15033704600) (lf 95668450885678) (lf 15033704600) (lf 15033704600)) (node (lf 35738356244527) (lf 918836583665713180) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 13690830912) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 81373390077966) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 13959954512) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 1143997876691730448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 139648580960286) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 116009215361044) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310794) (lf 3490145) (lf 134151559610406) (lf 927837191354310794)) (node (lf 1466419) (lf 1008918473160097808) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 102266258800686) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 90169080578056) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929289) (lf 10939990040) (lf 8707746011679214305340) (lf 88520954929289)) (node (lf 1107989974220161190) (lf 7822320290746845429784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 109963377180726) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 99517413531813) (lf 1144021519950659638) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 1008918473160097820) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 9150503904843137646664) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 97866064740366) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3293453) (lf 127552879132686) (lf 1106053)) (node (lf 125906229436549) (lf 954870335869190202) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015911309487) (lf 1144027563506122780) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241755165) (lf 9150539933640156676168) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3440955) (lf 882808891795603516) (lf 110512261243017)) (node (lf 59926403964965) (lf 4295196688) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 95668786282536) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1098994317488193556) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 3260771) (lf 8707709970787567370278) (lf 44531361882121)) (node (lf 63225610002451) (lf 13825064976) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405532684431) (lf 1008901980485582894) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438291535) (lf 6272640657369000624136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 972865490711134356) (lf 94568939094044) (lf 9002947960054632546364) (lf 972865490711134356)) (node (lf 1531963) (lf 9150503878454858579992) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 9150512902146787754038) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 8707601870102859120652) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 872488965) (lf 3473689) (lf 936836693356052500) (lf 872488965)) (node (lf 127005875364007) (lf 139648916504640) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028284) (lf 8264925058224903012382) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709622460577) (lf 139651667968076) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3227973) (lf 7674593222366639472676) (lf 10403045515)) (node (lf 11611185293) (lf 918826688060915728) (lf 11611185293) (lf 11611185293)) (node (lf 99740291179273090748661770) (lf 954855485616947240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282128667113555558440) (lf 14161428530) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 3309935) (lf 7231970447087142141994) (lf 46731190509587)) (node (lf 8929061901273685835922) (lf 6420178589958019465240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 123156980039726) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 127552476479496) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10478020865789331144716) (lf 1597468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138001528610987) (lf 837761893560287260) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 1144016568389730362) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 103363488743436) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 7010609506107596963860) (lf 13221666949)) (node (lf 92919941079177) (lf 14228414548) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 837756396404949022) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 9372063005305799114848) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 3539277) (lf 127554355527716) (lf 81000834017453136196747268)) (node (lf 34637770711055) (lf 12080021520) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 136350717116456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638012073) (lf 1062965523690389572) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087250813074) (lf 10938974224) (lf 8781496953679609561138) (lf 954862087250813074)) (node (lf 134702859460787) (lf 7379481339386699038744) (lf 134702859460787) (lf 134702859460787)) (node (lf 1745107) (lf 1144013269854847028) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 8707745983091911983112) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014166282383) (lf 1144003926154002462) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 1144009971319816220) (lf 35738221977645) (lf 35738221977645)) (node (lf 761931) (lf 139650460008506) (lf 761931) (lf 761931)) (node (lf 8523833455) (lf 7674701295563557027852) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 11141382182) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 1144050657881211000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 9150503881753393463326) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 855760900584882188) (lf 7852564549) (lf 7852564549))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 8781713118765142343716) (lf 81604190059559036492267526)) (node (lf 16040452239) (lf 112155286831120) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898083468) (lf 8264952088618760306734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 7010429355525432049672) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 878304192119652376) (lf 129756331606096) (lf 12282224791)) (node (lf 11437260579116744491030) (lf 102264782405656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 8264979114614571089974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 738678309214519308) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 112155286831132) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 13825065024) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 6272631653468280750094) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 7010609502809062080526) (lf 1597573)) (node (lf 8412526037914533249156) (lf 13087752250) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 15033171996) (lf 140200551866543) (lf 140200551866543)) (node (lf 123160135106764) (lf 9371954905720602493000) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7379454317793297612932) (lf 3277119) (lf 1071960076145508412) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 136347495137296) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 9371756729744811786280) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 116011631378500) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 3211625) (lf 8560226090190170095654) (lf 1225023080250851336)) (node (lf 92487031319406406267060242) (lf 15033171984) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125265038) (lf 109962840309806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538449985582) (lf 8707610875103090622472) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080612379) (lf 107214866432028) (lf 7674728344649111994430) (lf 2080612379)) (node (lf 94905178124558541550665770) (lf 9371873814539030609944) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827015) (lf 9150539923744552026166) (lf 1827015) (lf 1827015)) (node (lf 16712130743) (lf 91268860657676) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 954875282128011340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 810734798640676894) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 123159127523406) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624500363) (lf 3342663) (lf 7010528450110397169700) (lf 13624500363)) (node (lf 15906218125) (lf 1116985074618007568) (lf 15906218125) (lf 15906218125)) (node (lf 15772278987) (lf 7822320299542938452008) (lf 15772278987) (lf 15772278987)) (node (lf 16712016103) (lf 15570985064) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 3252619) (lf 8781496949281563050026) (lf 46732801155093)) (node (lf 64325524299827) (lf 7600770210677578252312) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 819754092523339828) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 7231970428395444469768) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85837127663780156267462668) (lf 89620801388574) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 1008898681950502940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 9371846811632964010042) (lf 8120901657) (lf 8120901657)) (node (lf 136905708339416) (lf 127552744914956) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 7674728321559367811092) (lf 2617319431)) (node (lf 11342749833) (lf 1117015863829921888) (lf 11342749833) (lf 11342749833)) (node (lf 125908377247941) (lf 9371783745845017919518) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 950340894362599432) (lf 1925315) (lf 1925315))) (node (node (lf 112159649513604) (lf 3457359) (lf 7010609514903689986084) (lf 112159649513604)) (node (lf 11142328842320922066958) (lf 918834384642424848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323589) (lf 100067101294636) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 720652915320127496) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910035) (lf 13086752784) (lf 114361826410556) (lf 1677910035)) (node (lf 103915996881045) (lf 6715425574329711493144) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 112162266251316) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 5460875833932270125068) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843072142) (lf 13087604776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 12080021532) (lf 103916399665325) (lf 103916399665325)) (node (lf 680011) (lf 1008916274136809536) (lf 680011) (lf 680011)) (node (lf 140204578889919) (lf 8560226075896518934540) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541666230281) (lf 3227955) (lf 846770199171924010) (lf 22541666230281)) (node (lf 129205167038635) (lf 17047249022) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 113260301500446) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 950373879980359692) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955787) (lf 3440987) (lf 8560054953404329705510) (lf 113810124955787)) (node (lf 131403384971407) (lf 524304) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 8264961095818015064110) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429720636300764741676) (lf 801728703729385480) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261021641035644936) (lf 900827138058944536) (lf 7231979464182001549372) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 927825091357048856) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729111) (lf 900819985864589366) (lf 729111) (lf 729111)) (node (lf 134705544077493) (lf 846764700271607820) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 136347495432220) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 14227767360) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 91268994875406) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 8707709957593427836942) (lf 1597575)) (node (lf 56628540203047) (lf 116559171977280) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551833759) (lf 756691603112132638) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 9150512914241415659596) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3408193) (lf 1062957274937262148) (lf 1006739467)) (node (lf 11611234469) (lf 1116979577059786768) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 837761893963087912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 14966620196) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 103365502009386) (lf 82814444134824463330082835)) (node (lf 102816485367955) (lf 17046683664) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 7822347324439237607470) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 7010528434717234380808) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959676955) (lf 109964249595932) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 123155503644696) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 9371954895824997842998) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 93467883945996) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 6936777493816350752788) (lf 9463472261)) (node (lf 22542605918217) (lf 13691805772) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 6863008537417445982238) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 139651802185806) (lf 876647) (lf 876647))) (node (node (lf 42332338626571) (lf 3457353) (lf 8781415881189735350308) (lf 42332338626571)) (node (lf 130304812884109) (lf 95661806960656) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 8265060171711282511912) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 16376291444) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 3219847) (lf 8707800044979138199594) (lf 117108257235091)) (node (lf 33538661720085) (lf 756688304577249304) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 9150422829054728552500) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 8781496930589865377800) (lf 16040927441) (lf 16040927441))) (node (node (lf 10551960982613777399830) (lf 918841536971112478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 11543085084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 7822347331036307374138) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 7010609501709550452748) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 11007164452) (lf 10134560903)) (node (lf 1044928033423917192) (lf 15033172035) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7822338331541218279556) (lf 954849988058808350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 855758701561626632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112161729912964) (lf 3375445) (lf 8707709969688055742500) (lf 112161729912964)) (node (lf 12819226795) (lf 1144014369366392848) (lf 12819226795) (lf 12819226795)) (node (lf 130306960629957) (lf 112161729380396) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691175943) (lf 136352529055760) (lf 134153036005436) (lf 3691175943)) (node (lf 846776247694688404) (lf 8264952076524132401176) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400632852) (lf 116560312827956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 78074720927756) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123156108132504) (lf 878301994572759086) (lf 123156108132504) (lf 123156108132504)) (node (lf 12685050028) (lf 12214255644) (lf 12685050028) (lf 12685050028)) (node (lf 614427) (lf 927853678659469376) (lf 614427) (lf 614427)) (node (lf 1148555360443547838) (lf 8781713105571002810380) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 12617777212) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 954846689523597328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 9530138638) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3408225) (lf 114360350015526) (lf 783713206178758790)) (node (lf 1433769) (lf 1117002666804314128) (lf 1433769) (lf 1433769)) (node (lf 100949364644900102929465358) (lf 837765192497971246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726093) (lf 1071944681372106760) (lf 15906726093) (lf 15906726093))) (node (node (lf 1261056275853246472) (lf 954870333587488792) (lf 8781505966376422457404) (lf 1261056275853246472)) (node (lf 135801968418983) (lf 10201071640) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 1008906378532094006) (lf 974919) (lf 974919)) (node (lf 9150688575524852891828) (lf 1062937482385784844) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274414894044227608610) (lf 1008913531129298998) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216705583) (lf 927851479636181020) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 1144037459110920256) (lf 2056347) (lf 2056347)) (node (lf 3326211) (lf 6936741461720796839950) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335443) (lf 3358995) (lf 9002947934765865107470) (lf 1335443)) (node (lf 127005338443943) (lf 524323) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196298398) (lf 6715398556030482104350) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826975) (lf 9150593979034708475980) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3522881) (lf 1071986464424575084) (lf 9597722763)) (node (lf 95119232770189) (lf 819747494782369808) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 9371783751342576058408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 14966636582) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3162479) (lf 129753781469226) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 918817891967795224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 9150539919346505515054) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 103363220307976) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 116561319460892) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 756691601501437980) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 918836583665762362) (lf 5973385289) (lf 5973385289)) (node (lf 8121131113) (lf 8560054939110678544396) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 107762072190996) (lf 10000375941)) (node (lf 1333088032240467976) (lf 13825761358) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 97926681115943860034904130) (lf 7822239229252087496734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 136353669906516) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3391821) (lf 103365099356196) (lf 42334217707533)) (node (lf 25841409253391) (lf 1144009971319816208) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 113260972589096) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 1062972120223285308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136316053) (lf 3473791) (lf 127555295051826) (lf 117110136316053)) (node (lf 11363716799950764785684) (lf 9371702677753190219800) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1008921229322191048) (lf 918833285130879028) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941713) (lf 8560145008904202862600) (lf 1941713) (lf 1941713))) (node (node (lf 88521357615247) (lf 1116979577060089886) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 95661806960668) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711885001) (lf 116560715481146) (lf 16711885001) (lf 16711885001)) (node (lf 16846315707) (lf 8707709956493916209164) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 936838893184614436) (lf 11208351879)) (node (lf 58827026571307) (lf 16643981347) (lf 58827026571307) (lf 58827026571307)) (node (lf 1630279) (lf 1144001175226941470) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 950357387305697292) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3490133) (lf 8560226089090658467876) (lf 25840603766799)) (node (lf 11745419407) (lf 1116994970222805008) (lf 11745419407) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 9371954890327439704108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 78074452492296) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 89620398440472) (lf 114362363281476) (lf 12282175639)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 837769590544482358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 81373255860236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 1116994970222805020) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1144026463994478656) (lf 1810643) (lf 1810643)) (node (lf 8523817057) (lf 738678309348737038) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 15570567272) (lf 110511187370119)) (node (lf 8633913991695749628042) (lf 86863432089616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877828) (lf 94569274638376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 14161182740) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927837191354310790) (lf 3514795) (lf 7010609516003201613862) (lf 927837191354310790)) (node (lf 32439284441139) (lf 1117004865827602448) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967751) (lf 9371783754641110941742) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 6936714436824497684488) (lf 15906480301) (lf 15906480301))) (node (node (lf 88520954912905) (lf 13087473688) (lf 8781532987974186729532) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 8265042148516679974936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 9371846809433940754486) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 6936714439023520940044) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517145063557) (lf 102265520652346) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672799) (lf 1117004865827602460) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 112163608428616) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 6936777490517815869454) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1138821) (lf 3326221) (lf 129751902421006) (lf 1138821)) (node (lf 6641602578041397330052) (lf 12482723875) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309471) (lf 1117009263874179100) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 116561655005256) (lf 15101305045) (lf 15101305045))) (node (node (lf 756688309476966532) (lf 3506491) (lf 936852087324147772) (lf 756688309476966532)) (node (lf 33538124898317) (lf 109955994845200) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 9371729708147047514152) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1728672) (lf 7449927719) (lf 7449927719))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 8781496947082539794470) (lf 1224988445433233416)) (node (lf 92484965266054652776169490) (lf 1144027563506122768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 1116988373153087534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438094895) (lf 91268592222216) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 100066497314844) (lf 8707908141265799938108) (lf 972861642219094152)) (node (lf 33539064487979) (lf 112160387203096) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 113261912113206) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 8781388846397831544844) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 6567779561946705330196) (lf 2483101701)) (node (lf 127005875298439) (lf 954873085252239432) (lf 127005875298439) (lf 127005875298439)) (node (lf 1597507) (lf 9150368773764572102686) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 116562057658446) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3293509) (lf 8781397866791225835556) (lf 11476787339)) (node (lf 15906218149) (lf 927833887449874448) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 1008898681950699560) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 950367285460631602) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801122323) (lf 3342703) (lf 7674692304856976687146) (lf 46732801122323)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 136351119769646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485231) (lf 129751499767816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164980977407000588) (lf 756694358199435294) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102816351084699) (lf 92363272028188) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 7822320309438543102010) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437736) (lf 104463000387596) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 7674692292762348781588) (lf 13221798021)) (node (lf 11342766217) (lf 14227767363) (lf 11342766217) (lf 11342766217)) (node (lf 125907840344261) (lf 7822257243650597011486) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 139653010145376) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3359055) (lf 129753378816036) (lf 112711552835723)) (node (lf 61027123585063) (lf 1144013269854748688) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 139649252048936) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 1098994320709419076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087049461892) (lf 13086457872) (lf 9002857882564526833714) (lf 954862087049461892)) (node (lf 99517816152213) (lf 7600842268271616311320) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 109963242962996) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 8560226073697495678984) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191075032088930599054) (lf 1144021518340046878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 837768490630152220) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007709) (lf 918844280247222336) (lf 1007709) (lf 1007709)) (node (lf 8523735103) (lf 8560145011103226118156) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1122313) (lf 3506479) (lf 846768000148668454) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 17046683683) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503794375) (lf 112160789856286) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 882782498349154316) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370651179753903570950) (lf 3539287) (lf 93469628776486) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 113254932676624) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 98967723868206) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 738678308946083848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 89620398735384) (lf 129757942218856) (lf 12282159239)) (node (lf 11437512784544503578662) (lf 9371783742546483036184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729171) (lf 9150422830154240180278) (lf 729171) (lf 729171)) (node (lf 136905641205973) (lf 747685508469276684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 113254932676636) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 1144027563506122816) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 7231970431693979353102) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866527) (lf 16643981340) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 136352864600136) (lf 794719) (lf 794719))) (node (node (lf 900812294652502150) (lf 3326271) (lf 1098981673909780540) (lf 900812294652502150)) (node (lf 59927477723173) (lf 229392) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 7379517376979811090472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 129756533358700) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 3228009) (lf 8707908129171172032550) (lf 1225023080250834952)) (node (lf 102816619602099) (lf 1144037459110920208) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 9371846805035894243374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538181550126) (lf 8781397851398063046664) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1946378259) (lf 10939269148) (lf 8560172060188781084734) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 9150539907251877609496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023647) (lf 116560447045686) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 6936723446222775697420) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 91269397528596) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 954875284275494988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 9150395795362336374814) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 9371954909019137376334) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 7674611236765148987428) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 11274616848) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 8265042157312772997160) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 15571083368) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509573) (lf 3424633) (lf 9002857878166480322602) (lf 46731190509573)) (node (lf 29140480991253) (lf 86871619387416) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 100067638165556) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372022478413690945710) (lf 7674692286165279014920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10478164998020038557708) (lf 900809546275553310) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9224227824150620029082) (lf 11274616860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 9150503897146556252218) (lf 15101272277) (lf 15101272277)) (node (lf 136905574121688) (lf 129751768203276) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 9002947938064399990804) (lf 2617368583)) (node (lf 15637749925) (lf 1117015865977405536) (lf 15637749925) (lf 15637749925)) (node (lf 117111747289221) (lf 900806791725056030) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 14161084424) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3490127) (lf 7231970443788607258660) (lf 918828891447050372)) (node (lf 11142328850567594852366) (lf 1008906378532012048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 102266124582956) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 76974940848136) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080579607) (lf 109964249595920) (lf 127555966140476) (lf 2080579607)) (node (lf 134702859460773) (lf 810731500105793560) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 9371864822732938641460) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 720654015100207116) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916332548268) (lf 1144013269854748700) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007699) (lf 1117002666804314176) (lf 1007699) (lf 1007699)) (node (lf 140204578824383) (lf 8707800028486463782924) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 1062942981286101034) (lf 40133852274697)) (node (lf 102816082649227) (lf 783709901133381648) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486430125394151096454) (lf 9371873817837565493278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1062926485121818636) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3539291) (lf 97867675353126) (lf 96217938911367)) (node (lf 131403384938639) (lf 139646432968720) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 9150404811357684154414) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639370194860736556) (lf 10738532360) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 10330573011789929414664) (lf 918823944382414872) (lf 7674701321951836094524) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 954846689523925016) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 918834384642506806) (lf 680007) (lf 680007)) (node (lf 1117027414004498644) (lf 855771899526365196) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 29140078370853) (lf 918841538581725238) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 524316) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1144030862041055296) (lf 1728667) (lf 1728667)) (node (lf 3285391) (lf 6936723447322287325198) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 8781496933888400261134) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 123156241842240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 92369580261406) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843423) (lf 113263388508236) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3440961) (lf 1062963872007028816) (lf 2885787659)) (node (lf 12684992683) (lf 10603446288) (lf 12684992683) (lf 12684992683)) (node (lf 7969930299079227113608) (lf 7379535391378320605224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 950362886474530852) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3244397) (lf 107763548586026) (lf 10134659219)) (node (lf 133603213615283) (lf 756688302966538264) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 9150512897748741242926) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671579283) (lf 112163272884252) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 136349643374616) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 136351656640566) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 6936741460621285212172) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 57727112241189) (lf 1144026463994478627) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505183301) (lf 819741997895434270) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3539273) (lf 97867541135396) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 900815587817930768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 112161460944936) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016101) (lf 950367286131720252) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136283283) (lf 3416479) (lf 8707908131370195288106) (lf 117110136283283)) (node (lf 64325524299813) (lf 7822176175558769311768) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 102266661453876) (lf 14027432137) (lf 14027432137)) (node (lf 1958121) (lf 9002857859474782650376) (lf 1958121) (lf 1958121))) (node (node (lf 10551960982613777399822) (lf 954870333990141982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 810743593928343580) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 9150512904345811009594) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 7231970430594467725324) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 846766900637040676) (lf 11208302727)) (node (lf 1400875) (lf 15033983072) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 1008893184392560670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 950340894631034892) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3391829) (lf 8781496945983028166692) (lf 1171471)) (node (lf 11745452175) (lf 102258876825616) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 113261241024556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 7674476113383164837896) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 1335312) (lf 107764890763326) (lf 10268893331)) (node (lf 1098981675319574692) (lf 98966247473176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771141) (lf 123157382692916) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306159669) (lf 6936615359831718608908) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15033704606) (lf 837765199141748782) (lf 15033704606) (lf 15033704606)) (node (lf 1564735) (lf 1144014369366392860) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 1008918473160097856) (lf 1007643) (lf 1007643)) (node (lf 1148555359906676926) (lf 9003074034455920082956) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 12751994942) (lf 79791760533807327459983364)) (node (lf 8633913991695816810658) (lf 1116976278524854288) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 44535120437257) (lf 136350046027806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 14161133582) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3440993) (lf 127554489745446) (lf 927828394254614662)) (node (lf 1417385) (lf 13422362640) (lf 1417385) (lf 1417385)) (node (lf 100949364644900102929432590) (lf 8264979110216524578862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 1098966279136378888) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954929301) (lf 1008913529116033048) (lf 7674728343549600366652) (lf 88520954929301)) (node (lf 135802505322663) (lf 1143997876692058136) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 12214337590) (lf 581655) (lf 581655)) (node (lf 1103514964915290292) (lf 1098966279404814348) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274378863047984037892) (lf 12215148598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 13422362652) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 16643981376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 7674611224670521081870) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 10738630676) (lf 1597587)) (node (lf 100616656707719) (lf 1335360) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019321196232862) (lf 6862972508620426952734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 123158993305676) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3547567) (lf 91270471270436) (lf 10403029131)) (node (lf 130303739125925) (lf 837761893560287248) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 900812289283194920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 950362886608748582) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 130853293113386) (lf 7748434236364146507923)) (node (lf 8929061901273753084066) (lf 954846689523630104) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 116559910174766) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 104462731952136) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 286748) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 900806791724777500) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 954865381221597242) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 8707628891700623392780) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 114359142055956) (lf 11074117765)) (node (lf 1333122667058085924) (lf 13826023502) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 97926681079912863791333380) (lf 9150404802561591132190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 9372062998708729348180) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3440973) (lf 104464611000356) (lf 42334217805837)) (node (lf 61026049810471) (lf 98960341893136) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 116559507521576) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 1071979319478042684) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283269) (lf 3506559) (lf 129754318340146) (lf 117110136283269)) (node (lf 11363716799950764670996) (lf 94568200896536) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 696403) (lf 927840484519837748) (lf 696403) (lf 696403)) (node (lf 1908945) (lf 8707718961494147710984) (lf 1908945) (lf 1908945))) (node (node (lf 105014166282395) (lf 1116999920575774750) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 927837185984806940) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 123157785346106) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 8781496932788888633356) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 1044925284241702948) (lf 13355835527)) (node (lf 58827831894059) (lf 16644333688) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302198343) (lf 9150485867354883948574) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 9395920908) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 3539285) (lf 8707800041680603316260) (lf 43432789811215)) (node (lf 16040452263) (lf 12482723856) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 136350985551916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 6936615357632695353352) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 107212584484888) (lf 129755526299716) (lf 10671546515)) (node (lf 1098981675319459988) (lf 837753097870065688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8117540287063797563540) (lf 7379535399074901999670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724918087124272316468) (lf 6936642381429482881036) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 12482723868) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 954876376337989696) (lf 1810635) (lf 1810635)) (node (lf 8523817025) (lf 10738581518) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 110512261111943) (lf 3506487) (lf 15839002732) (lf 110512261111943)) (node (lf 1417261) (lf 92361661317136) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 783718698434543656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 950362885400789012) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3539297) (lf 7231970444888118886438) (lf 9346855575561)) (node (lf 30240126951443) (lf 13690830864) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405666967695) (lf 900815587818078254) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 7231862342004387381256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119307817394313) (lf 1144021517937393688) (lf 8560226102284798001212) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 9150485864056349065240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 9150503894947532996662) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229469349) (lf 107214866481210) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216607263) (lf 13690830876) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321693) (lf 7822347338732888768584) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 103363622961166) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227297dc93d119b24a446652f980de05ca97bc0bb00de3b3a97ac12b02e14bce3bf919ea5e30bf41d652ef8c3a103c8d04561827a1582976c5490bed4bae3c687a8a5d3182429c8626a5cf15dc0b752e580de05ba971c66f04114b862d185250c4148f62a2923c9083227c42052df90760da443ec93110f94b7647b92db9262208a96cc78b0f0e195296bc0bb0b5601bc22f8e4b02e64b562bd881f12762382969c71f0a0d4a969528836a5a31ee43db8654a59f15243db8750a59b186c3dd840f0fb54b2e2a2860b0ac14b262a285608abb11142ae52c7913649cc0db52c58a8a157247dc8fd11f54b0e0c983bd03514b060d492bf905a208295ec18d029e49a40da52bba35e05c295cc14f251511a630d84170e421f62048c16308d2165a047c08f000a024293bc6b724ed1cae393872b0ca94ade20a837ca56b1d8c3b48654a56704ac93dc53f24f520fe17e883f075a23f444352b18c3616e431787890c56178439c87d2a55f0c3c1d552ad85fa450a955c71325531c6432a52a78b820612952c93b11e54a8e0b281c8a543170493a52818b4214fc940529f91f623f444d529d8f1a4a6e2de86c10f594a6636d8278927324ec49c529781fe069a94ac78d02ca4a4e187837ca523101c0b291a0a51f08941c152578812495a946c46509394a2e30a83dd032a06d2944c0bb00de3b32943c53b0c5d4a1624188d791ae22c649b88b0a5070bf41c748d992622362940c55502e249fe46b8937104149f646b8937107149ee2aa88d9126220bc0d452798d161f4a93bc7890c361ab432a87b90e261f4a93ac15d030949ce47e883e905b24dc4165271906e24ec449526f82ba49b63ca837ca4d706348d192698352499e41b893b105549960ac91a0a3e7185c8f952638f1249863b5925f8b661ea292ec5a70c4106660cc81c883ef00cc0fb525b8c1611142af52598d321a5c2cb52578f7649563ca87d4964b079c34c8b24a4a7193c32280570459209e47e8826a4a3164c24b524f8cee156c3bc524d807a032a426c84d0f8e24b44908708a49709fc1e949238b7a1ea2446c0ab0bed035616a86db04ed0346068800701a9216e446892310b549262e08186900b1a543708805046121be36d886ea48f16540c3524183d64902922c6770ee1098e36882c30132098a921c2dd0d220924908405b81ea016c2cb51e78b02160c8f3524182360d2c900523f83b61824066523d8c0e158291dc5bd0d8e1eaa91bc0a7246d48e600280f4914f23c4453523785ae09e291ac467093948ce3e38df8a4631f1c38446f18d9a1bc2917c68d0ca948b614c827aa45711a401052298852153c22052278d961baa912c5b10b2d488e37b8654964b018c11747af808a2c923d3c7a70b061eba487c92d121d48860cf819d00411f963f28002a43f06741d747e98fd2000a90ec92d122d116e21684d908b5486e0f28043069a083a90cc4d5098e17da435c93310d520a60b987fb8ff620a290bc6cb0d021bac31c89151266240290ac42d08b5484e0318596855f079401f82af040d47de36681e1012e12fc8fb521180ba08b28fcc2290456003c322827ca3ef47dc131491b83ca47e23fbc7f712352126499884884cb025c25f8264a41f0794023867b04191fb63f6884c921318e43fb8908a41b10bc02f85050d2611ba36cc6d70db217da905c167070148260f286790e96083c004832090b324d442c4919848607941699209041618ec31e8918a4130014003822d0c8a09e2437c2d304ed1fbe3f7886ea3eb07941a091f4a40f10b4023867b08ad481621680470cf6116242bc93310ad1f9e42487e712161a8a48cc22d100b003c13c44e58b0a0e0226fc4e50bbe137a3f9c8050fe624643784265a3ee0992401c803240724b445252018e960c8a8ffc1e5008e19ec10551fd922e210e4968842805f198c01781f8a3f71b94056827aa3f319e43a583230012083a481c7ed120618e28fbc6ed10ae24cc48a51f587260c7418f80090c7e083a8f9c6070b5e18a28f8c1e1009e0af410b51ef902247b649d883681fb15ec41d893111c503ee07d800f01f947ae8c8842322fd47a60268683042d479e30b86250fa617c428348b5925222d28f2c6170a8a16bc2cb51e38c2e16e431551e18c2e14ac2538508a37f18648df51df81420a6406551dd8dc609e28edc3b323b31efc3de8654893f46940e781990041126624f858109312c96216855b0cee116a36fc2b901ba2c9236ec6df0dba17da596c5bf030d2c9659280e116591aae47a86a9926e235a318c6ab0c621aa28ebc6030aa647560d391d391b24746498882ea39f17fc0d38621239b20b449b88f4a3970f1c21251c98946130a8e3c4af0a1d47160f281e704a9233e30d85970f9a17da3fcc7f9119d470e2db86170a5e46f42ef8626a383186423284a70a5214228dfc4650a1946f623286170a5e14228ddc7bb0fad46e630b85350c12189a8dbc4a709b546d63dd874f064546ce370827ca36305cc8d7c8371276207a8d6c795083d46ae2e08188a35320fc47e893e875b064c1e0838e83171b942fb4181831616140c043ab875a17d41d551a78d021b4438551a582be065c0e751a38c2a06348cc51a1833607228cfc2fd06d146762c88583010a126a8cdc2fd07720cf28ccc3e3232f054c0da40a3813e028c2fb519582360c828c9c1dd03ed) (ReplayFast.packedGroup 6 0x155629f85548aa314fc2a841bb8c2a06ea0d9c615036506e630a81b88f93184c3e444f98c2213e227bc61109ed13c630884f089eb184427a4877913e21da40cc8fd103120ce47e88328fd724b43f547e9926a1fa2451c9351145230649488c0902f24a440b48559252215240ec9311039214e4988852917b24c44974873926221ca456c937115922e649b88bc912324ec45c411592760452440c93b1101218649d8860894b224425247f591221fd2476c891124d23ae448891291532244454446391e2118a406c8f110191ffe47887fe91cf24cc47347e592661f92474c9331239202649988088c73241431c48e7920218e2472c9070c71176647785d891c723b42ec48b991d21762456c8eb0bb115ee472857a9157239c2bd481d91c615ea252c8b90949118e45584628feb22b42314115903a0452001c7f500051fae3f580028433077c10c53db82a606d630a81b4a7b3169c310c60f0c4115762d8860b0ab94f5e0ac81c8a33318548cc52798c3649e29bdc5c126f5066630e819884c70784131523783d248da908c1e7242148060f5920092370d2448d5209869248228eec1e923b946ee30d91baa38f18648e351b583d646d28d9c1e92365083e0f2820e841b07941064453885a114a22cc42d08b11d462a48750823f152c08f420983ca0822105c1e50415081e0f28206845f079c117423183ce08c213ac1e904e918b630b862c8c57185c31546298c2e18a2313c6170c4d08b60f3822c8457079c115422983ce08a22b2c5450ac9157e2a2855e8ac715142b144b3886212ca22ac42d08a9115e21684568a131864284462f8c2e18ba237c42f08dd09f60f4827c84ef07a413b427b83d209ea13cc1e904f1142e30c850a8a0f1864283450d8c321432287c6190a1d1f6e30d87da8fa7186c3e947d78c361f5a191c1eb06450c960f58324864307ac190431d83d60c7218fc1eb063d46560f59194a7ab05748d541cd8c3a07320e3c61d038d468630e91a0839318740e441cb8c3a072a3eac61b0fa91f6630d87d8a63f101c98f52cf8f1e4b3a921c1e7248547ee0f491fa92330a5448c51b98b6e46e28d2c61d23494dde2909376a7a71ee43db871924ee4f4695a87a6a79f059420881cf8c3a073a9e6c4670b2d4f2e0d985d509e54f260a8925d8b4e183c0b992dd24b94f1e25384e0a78b1b043d253c3806a021a9e0c4150bb54efe0a8836ca4f31e4c93c53bd8c0e4bfa9ddc61908ca165a9dcc69d09054ede19d90bca76b1ea43d6876124ed4ece11c90a0a763220c41c53af8f1211a2244c4890b2d4eb6203816506f94eae0a89280a50f185c2de9286a43b1e243d648a58dda487445248c391fa230a9d4c7530f4d4ba630b92e89163117c8e4847f116222f29d3c15d030d4e963c487a90f5a1d8c93b53a38ea61ea29d0c15925dd4e7e960816ca73b07440c2539b83a24a42932c61703a24992989c13d26254e6630a814f03694e5e301812b25854e5628c9364a5c7079497153938b5601cc8d85391a5b605ca459c9311165154e29f812b2586474c2a9538f80e64e129c6c425268205ca9c5c0731e554e2694f8424a70f4da421252c78c224b1a41ac89f10694e16301812b02da4afc9614837906e24ec9c1c89308494b1e07192c6a667105c999538186a20612436c92d10d94dfe417937da5b605b29bdc78d0f594de63da83f125e14d9e0389366a6ef1a7c03884350905495630e841524a94dd646388aea6e714fc2a95371817606aa9b7c61703a618aa9b6c12b25014dae038810ea6d320b444a5367a66e0434459893110294b1e9638424a6cb117c2405363918e204298cc605263149ee301927aa6c317043d4535f83ca0d5a9aec7ad0d1e165a9adc13124f54d663c487a8a6af04c40d4534f86ae4d3c1ac5355907621f41b6487190e21fc600188f10fe14cae204932aa6a7053c0b851978c2a0ff48cb52578c36495a9a8c53f024215529a7c04304154d3630a83f9232d4b4e23292d2a69720b440948dd91fa237240dc89f10354d260b68f0fa5b62052781cf4b1e0608dc78748c79276231a94cc035019505d60f4929882db05d42b6816ca68f0fec99253058c2e074498253458f4a4b3c93b53338c364cca9a1c5d70b8e06a29a0d2db112d4cfe28e85ff0c1e128c99c8811102e24ec49488c711f213cc2b48620a67b15b42b5836ca67714fc2cf81310eba180c2aa455d8a8a157299cc0bb0a2e042a92dc54524b54cde34f85a900e2117c28d8480a66b0f8421253338e421f5a998c5850b2a1ea2997c78b0d5a1e92996c5970f4a1b04237532b861e49ba994c78d07014bd62d092f4a64f441425e8f8e90d3227c434532584220db28dfc531237d24f649e886592522192991c12b035115862a28560a3a34afc0b848238c0a02ec41191d1034d4c8609f813700414c7e30e81650336073a98ec193078204a40d4531b8b2616441be53198176069a98bc4a70bed0dee09886030eba49ea1bcc3790b2a0dea98ac6030256053c940531382ba16d40c253118bc2178c1d752918c3a4a42951c6172609176e2f185db25454c3e2df8184a61b0da4985c38f10f721ec441c93711054c2629f84350aa14c1e01a80ce90f324ec43c53058b7618aa393c72726014c0e22f88e1927623842bd53018f1e1e4c32a52ff8c2e14ec2db8626a5fb0ca482a489d913e)) (q (ReplayFast.packedGroup 6 0x4c2caab556191661e7423e553f8c1254faaafc8b50af54db6301815126d955760c69398aab716b40379418aaaf054caab5559a4e621faa8bc0e32a2e06eaaabc3ef25e54aee0a992bb27b521d62aa833d90ea0cf2aaac77f0efa3662aa9c0432aa319e4107554f829e4aec9cc468f808a4852247c06f24b9121624784850b2d1a36347868d0b2d55362fd855496fb166c2d0859d16f9552e0a88170aa9310d49b955478eba2b12aa2c7230a0d550e58a87dd16195506299862c85430a840ba48dd84da195243ac8dd10e954fe29c862c90f7054417e83f10f0a4de443d8368aa7b1194298849caa77540c24a55398e421f62a9bc12902e154d641681aaaa6720cc4435531a54a53c20a4c06d02d905160a48009028954be0398193273d24b629180bb125954b62de86c109294f4e3c487d527a61f62a95c4470df2136aa94d2770f4d549e18d830f0eed54963a995238b724baa94bc14f031a1684095860325ce155446a88df23da20d494b81b2aa432244415551f817602cc21f88a90005547601f80caaa37029c010490981e6143a034c90900d2000aa8cc73d0c4d545ea1c84f6aa2b177c3135513825a05c2a88c0a104f1543e43c881eaa1b1c8ca85c52d0a15542602b93c2aa0f1cec3d35505a5561f4aa81c03b242954060338498a9ff19e43b754fd81c606caa7dc721237553e6038810ca9ef10cc26e54f588be038427b54f38f124a6aa78c5fb0c4153be38f8506a9db47b44798900a9d71afc3d3468b8d164b42a74c595039d539e3ea87d926b21eb43dc87b70d1619ac32a54e587f203740dc54e3a5a21f4aa70c3f3036d537e3dd83aea8d3037ca3484f4a9bb1b1c3d654db84e20ec2a6cc0df0211535e06f81b2a79301b49e447299152211a392c7290e4a1952a6ac67308ad534e21a8131125d53462dd92e8a98b1f4c3ea870107ae531427b54cf831a465aa66c18d0369532e2378596a993037ca0b54c78c024724a048550a98b234442081b6a98720ac8f688c728df51bc0d954c1915e11f2a5fc6470ee152f633b8452a9771b14a5cc53b093952de3a48770a96b056c04554b3813a032aa58c7bb0fb552be2c8849ca95b05740c454ab88ca141aa54c18d0351529e2518890a94b160c2ca8182a947010422a54a18b82524ca4fc595030952762f984e0a9370104a4cc67708b1525e06f81b6a92b117c9f154938b82524636187aca91f116433984e0a91b073ca45c0eb01de00828dbc52d236d52269528620a90f1e243e9548586361d42a41c5810b26061a252c4a50005520635f8654a8ff19ec90a547d810a2cb2a3dc5230c4151e62ca818891f3233447c547782b20622a39d4730aa951d69b994738d5251c647a8620a8df15dc279546d8866126aa35c3ef032a4f6aa34c5d50365519e2199372a46316bc91854658b6e14ec3175463905a069aa30d2dd27c1517e0a892f4a8bb10540e4545b8866130a942c4350c024a149b95459a5b6473aa2bc09d019d506e2ca81c8a7d714c4a0d53918d861e9a973d3eb0aa9120e24184810a9e4b9a96ad391239d4ade0b28795256d397e0a8877f2832397c96a54558866514e090855ea8a315dc0b9544f8be2138aa26c53b03b5512e2d8876708964b12a24c795082a1f6aa23c4c5288b2304418544380a60222a20c40f287950fe0448011028150f63dd87d4a8771f543e983d70e0206e427a9439919a20f29a8c75326a150de01d803509bd50d626d804108b150ce2ea84c2a86349fc0b6542f88224fa2a16c79106261d42a15c655285312b438a8506a84f066c0e75425806e0222a11c0170281508624188d791ae15428e7c83b1196473aa0fc57708fd507621984de8a071b7428184b2a8371194284541982a205caa0bc45f09e5505601d8454a82719c43d551d7895217da0b3c16723ad50462dc8626a81f1604313540d829e06340d9540b91e647b40d953b78b7a1b1c9db54099182236aa03c15f0041501684284792111500e2f9850ea803071c0cd841a83eb07d49ffc84711d61a8a9fec67708ad1de625385068ee71de431f8772a7f716e431753f9894613ca9fbc5d509e54fd646b847ea7e7238446a53f181ae13ca9adc60502564bd421a935a91cb1fc447253ef8cda115a9f6c6c509314fae93f816ea7d3086c1c0520b843e482a9f3c6070b5e189a9f2c0470cf6083a9f1c4a309e14f862ff93d8a7bf0c3c1bc53dda58a4b2409f8456a7974d9c96253b7893a4dde2c887aca6cf011422b535ba4fe4dca9a3c49b0b221eaa970c6090c4d4b4e3368452a57b1e343d552b388ca1252918c6070c5548b62ef8508a44f00dc01d855ea3f3059c8fbc0590b2d47a622692c4a3af058401051cf8c224f2a132c66104c924ee2e093a4926f146c9b349358c064d6a499c615257924c630192b2893f187424f492f8a7e475a496c60f239d24a62ce9376924f1e149a3491d8d0248c2489c28b23ed241e19c93b6920b14c496949018c1e4b820fbc66703ed024630e809090df079c43748fd83d247e2478c659244d03560f480d491df07a4916480583d2201244fc23923d100be0ee802e836f18540db430d83c60c32184c1e306110c2e0f1830a860f078c183421783be085a130c1e104c1099e0f08266887f10a421f44418852110221ec4290879110e214844283eb07740fa41f983ba07e2279c61109e5) (q (ReplayFast.packedGroup 6 0x181c9624f039e963c0c11c823b214d5b06304862aad7f1e241b356bd885a194432085b50abe4b1409e8770abc71f042fb5111801a1904871c24d04153d2e7a59111046a438aae1d5e32b855aee036925cad7307b47cf828f1f090e8e1d185f69ec702ec7b156b78c36151c21796a98f2a5aa2a4bc3f7292d5ad6218842f29dd54b6216842f2a5956ee2fd95bb29e15ace127934ead63093cb3c56af832624c2b56c5b30abd5aae2e08547085e1e34b54c15d0b2d5a9e0ac92a6ad4b0f040c981a8ad474f848e6931caa6354c40da569f878e5a7ab50c16507015a7e098860324d55a769c39396ad3728ec5158435149523be05088eead330f340fd8356ad2f14c495956958c0e157a2adc55b08b10e36206943c87170e342eb838aa9031ad4a4049318b4224c2a73c5b90f12539ab49c005001e033a22dc0410ce6116a38ec5211b991c5e38e87170ca95a466f78de90fba37aab47c067021d5a364ee89df0ca95a2e34882430cde082c002822cad131b8491b568792321a6ab42c6190c3a5a0e06e968181c231b2b26d64d198d0a8605082a0acff07ac0f483b2913f077c44f4eaf861e108274ec057010d3a5674e8eaf046e3a52ae9c03f2ba559f60508274acf74ad43d556798cde59de01f820aaceb0b8407d56738d2208aab38c745061559be66d87e119c159b60ca9398acd719bc12896698072082ab33c8e91215599603c87ff1089586e2f385e52c3558feb1f8c5cacc70fdc6ae49138cc2244aaa1d5431621598634a822aacbf0174114565d87fe3692b2dcd0101be2ad2b2cc6cb0dd9469e27591a6acaf00dc045565580ae08b2b29c0570451594602b964f8d2208b2b26ccc50fba330203ac0ff009601d2b25d1a90f91592617b8ca8ac8f168c6e5564587d60f941ef8c34ac87108413483b2ac3f587c74456418fc23302655c3f719552ac61fe83f118892aae5508aab0fc22ac2b1fc3ef1b4958f634a822cac770b6c1bf5639809a0862b1bc7e31c8d58d623d86a4ac67013c1649626ac63186430e80faac5f30741f58ceaac5b0fa46224d0b87e6342ab15c3eb193958a62118ca8ac4f1a1c10b5625813a03dab11c0a7236558860c685ff034d587e30b861d03ad58763d687a90d5a4ad2af7c76b2bdd53c62cd94f0ac371c5c3735619842e585e352961591d62142b09c69524210d9e2e087ac86cb0d9c2bc8364811b16f42e0808c818300b421f8803018158460139192ac1f018c02e8508ac1b1b6c14d9236ac17198c0159609a3fa1bb2015c02b232540ceb049033066a42dab04c32b065240a2b03c45f0a3213ca516ca2f145a0082b02c0f3263d580e3a58320ac0340fc861832f2275567601a959cabff1c6c2358506abfb182c253852d0df2113426d55fb891a19b401d8458abdf170409e92cb2bde158a9a3c5bd268d536628b94d8abf315548e99318a82719a4a0955f78232029401052178cb2485aafac05d06d557ce3bf869f0f3d57c635f87aaabdf1e340ae95ed8f56061c22bc03b0cda123422b40d3853a00fc06955eb84220fec87955e985b209e2af3d0c51e4a08d487b55e5801600640655239814248e406655e3abc643441418fb8abc70a1c1408f80ab87449c7cd828d215d42ce1af811b06493e7e7cf90b31f2e0a147be50b38516570a7cfcfbd21aa0a0c8954f859f0a0a1c14690b29f0b3e7c1408f84abc30a2c8c055df800e005c0a155dd800a00440a155db837a029407a55d9abb2576c89982871f91576e14482931f3157668b9912305163ed2aebc17d010d575600980152601574e33a820aa8e7166ca3955d1903623faae7c2e9045554c62cd9530ab9b0f0449a55cb8176043aae4c52b0c4d571e33c820890ef1d7443b55c59ed20a047b24acd817e02e456655c3852242aaae0c03f040d54d6a9a8838ab7f0ba4adb55bd904220b40d255bba39a06aaa38c82d28e121de99d813111be21dc19f55b985b256de3708276ab6b0934103556982a2169cab455b3802e051aad8c0a32af2032aad7d14120660cec85b55ada27a1e748a055ab8b3e0dea0d7c675041106b630280bf035906960d285c9035d56a627a85c50c41569e7e0879d1f7556963eb87d90f264b42ad1c6c52a79568607880ed0041567e020959d813a0332acdc9110d49566602180470abd565e321800b0ca605043b892c886d708c43c986950fb5078e0ef81e306d5565641e88cd1076185406f845f103a17362e684f2a8c7518c41c5593907202ec302946282e316b40b8558d8b5e181cac6874b232a563aac8c5af0c0e562e962958b2591563e3b886770abd563696492c50236562e0228140ab1317842f183b0ab0f1b1424e55858e421f643eb85830f2617842af92c90cee4b42ac1c005019956062c981630a1255fe2578020aafb143428585930be6073a92dc5b124b555ee2d8849caaf300f4020855eaaef4c043ec5575813a03e2a30d46125e91c9e3ea87270fad123e292848eaae717c426d55718cee19520e5c19b039555be2c285930935065e0cb815f039155b6394843ea50304a4940551f816e547a19ed33b02620f0417e833caad71a9403c87ff122155a609485ff23a3474498e5567806a0332ab2c4a309e9556605d84351ec5555eaab955928d5558e13483aaa97716dca5d52818c064a02a03c163280d4aee09585a1031a4aea985c2fd07de) (ReplayFast.packedGroup 6 0x6eabfcd2cf255551e62c19478afef0f0c66857f582424dca947c405251d5fce0958554afe3002c00e81408acb4b242b285b1240d5b2eb6587d490d321a447f57ef8ce64852bf6c28520d95fae02181468ab701142ad4ce987c633a2bf4c5810a115f9e4768850ac570f74b1557e582424b0ab21c5e32c864c42b73c55f27fa4b22099c1332dcd5f8e17d92deafc3054c1f181b8afbf07ac0f383829ad70fac6b557a9861e5ea2beec18d0252553abedd1ed25155f660f581e907555f5e1e497b4afab117c289847eafa710348dd57d18fa65b3c95557cf84de0bc2992c15307f24c92be6c6730ce24b129aac15307f24d341089354af97234442081b2af9310e447257c78faa1f4c3908418a8b7128ca2d57c58a3e372abe1c76528594ec69d88390a6d34da40d557c1829e054c5ae57bf817610d449757bd8586099abddcc0917ee10d45ff575d9b565d746d857b996122bdc21a8afeadcf0674b73548fa91e1372bdbc8e712555ed630280bf03555ece93787b105f60e3abd8cd1901be2aeaaa0d541036d030e3f980c2af270f34bc94ce987ce33a2bd7c76d089a1592a4bc195292d5eb605c81aaaf531014bd44bb987ce0f8c5dc57ab80ba03d2bd4c3cd2ac55d3e21a974f29295e9eabc80ccaf4b479c38f85330bbe178428385910fa552562899494a88b128ca2284c2af47161c2fb57a1888a1262314c5bb0c515e7e2268f4aaf3b0f9c1f18cf0aeb71c84bad579b878e2f7a259c5f70dba12ca922c55f248a4b22bccc4332ec9530e06f84a3298606aaa36c45d28d95e5e41a88d0af2b1fe444d578d8b3e1d74bc654478176511c9b8579384d25622bc6c18d02620f1c93d566387fa598aba7d74f2f195e4621a978caf1f206c46f577189465dc2bc6c59f0c021542bc5c0852b455e06bc08d56af131e5c9e6543981be128ca1c44098f2a1024a5857878ce6114abc2c2111a495e0e0ae947caf031d7471c4b4781be2d1abbfc53327cd5d562db9754aefb1c8c2855439837250e4bb8577b8dca12cabbcc51723915dde8ec85f6aeeb45dc25f8fb8aee710cc033976aaee3145c27954c98a42128ca64576f8b121f4abb6c299222953ee20694faa47b16bc91e576b8b6e11942978496a45710bc91557698a42043abb3c21b2de15d960909694aec716bcabc972aaa7714bc23285b72a765bdabb0c6730cd21252bafc0672ded5d7621a8dbcaeb71e5420987daaeb31e542099538aa8347bc08551e78e3e14ccaa091e70c4d5d5e3ca87d2aeab14bc3135753894626726cac3eb07c63652ba8c35f0ce25b22757c3b31d5e0ec2ba7c8cd11b55d3625188c7112215bc9f1574b8c86194c3b854bf8c7652faba4d155066a432a819d033217a44e41979038ae8f19043288770ae8b496411757438c9219443cc96eaabc7194432684312bc55d0604e8b36ae7f0934b8b4b3780a603d253acb3700e229d2a3fc04728fd5cf60378c96ae77207447157399e1e0432b9bc04304195c660219718ae6b07ec1af50b3a1660d5ab99c09d01e91f0631e863f0f815cc608d8322ae5f495c6df572d845208ac0309258ae5716bc91e93fd2d294fbe056827c8917122c9f757298b0616141be57278c7a192c3b8572581be13cab91c053010d5c865c9843517055c7e31e864b0edd5c5e33c82a52ced05861bc838102c20c8a1b9c2992e2d0dc61b983710b2d5c763ca87d88aff15fc2fb571b8e0e0384ab257198cea083ab8bc0a1019d5c5633c820cae2747b4a5457118ce21dbab87c3690ea60bec1ac4c9980da3262912c61908ca4892acdc45f2de9118e231959aae1b0fccb36570b9af601bc56957098ee6410a233c4670d3513962c184e4ae0f037408556db8a625b6ab82c0df29895c0e02b808aae0307941aa56ff81ba06dab7ec2590721591691381829ad70f8c1ee8d6aac175914b058c4cadf75b84b7cc005000e03d2b7bc5b70a5e4a32b7ac4a301be06ccb79d43909e55bc620293deaddf1ac435d92d0addb350c3ae8dec9ff340547f582811ff15bae21785470b2d5ba616a82d307015b9e18a811f82ae047ab72c57d0b160612a4fc583293d5b8e0f581e706fd582e1ee960aadc3127424b866d24295b7e02980350115267629f86011159266e4cd899d00415b764c489870041235e46b847cadb71c8ca5553e988261e540ae93e893570d7c1aa874b064926a64d489ab00415b664e089c300415b5e20581caa343102c8d056d58f2a1e3c19056d387be0f645eb56d182ca10440e655498c025522b05c3d907be310aaebc2912c154c2e0ca930aa6e318149b8553782a254da942c59d25092ac61f28ab0a9cb00dcaeb54738bf651caa54c15329c950662d694188feb17fca5441158a860452215c42b0fe9118e2158462ad87186cb61455b8cee156aa84c2472a11573e34a95ceab931824ae455e98dc257a2069c0a101a556d601c95b4a8bb16e49ac490582ca51720fbc61b120907760ee81f690df0a6c43740d585360352402c2e9100951d62cd85fb28e95a562d79694aaa70d4caa956cf862e4b3ab66d1e527ce14ec906557f8a1a142c236957ead971e4c3c792d125561f5a912c545244913c628c845f09e1140e2fb80a90a055b261af83550e961dbab63c19b038d5b1651187e314c55b0e2a3842f0b821e242cb50a7a2a23e9425f914aa03b037c80e4f4b8b5e)))) (q (q (ReplayFast.packedGroup 6 0xe64191402b8cc60a4401558eb82b20744b6358e988be16b445587fb25f1639e3c6837cb1cb4a849ea8037028d638e31d86910eee1eaac70c21121f9637e3bf9354aa2f117ca8b58dd828e061ac6dc19307865bf297dc6151196234440e884125f54bce979950f2a6d63668eb8654abef07442dd95f730cd4a4e3c69292b1af018c11641b987c2109493881b8b1ab16e490e58d3a4ee1edca4355f7abee0722c68c87906c9633ea7487daa3a304a48e853db906e4f6ac66c58b0afa061ac65c6f90ca9632691396e6b18f181c913972aafef19a43d3540182ca451e0ed81c896f70ef4bfb4af38f121f62554d075203e0ce48404a7594ea2aa4039806d15e529d653a8b7aa1b319b422c50bb897211dc21f50b98b7618ba293c4eb0a4d40de8fe81f8a06b5b1452b502d9a4e34943f18d08a0575004210502785923f8a38ec71d15d13e7e007800701150ca68138f9f206a0cdc1949036a04f409c81590d9066642e2815c32b067242ea813d02720560cb481650359f3e40d419890489f3f0cec19a832f228d3e160078007010d3de67cf8f8505260a247bc58c58e8a0c2242ec09904c603a4406885cb187567cace8496b1830594c3598bf8bea073ac5ec3eb126506e60718153037162ee38f930129c54be62d592f8b17316fc915802100fa125ac5bc5fd0a464f62c5ac12103391dee3bd881cb167014caba5431a8625522c58c8c723da0634a3754458c0a48f47a58121086651140d254b5830a52d40c058af86964652c56c66b0f421dc2c55c4ad0a1d62a6008801701f1046608c81a0b14f181470f58a5814e09f2a38c5a50bfe51c43fa58a3aba2042ac50c40f033650f48dd85952d12073ac4fd07720d60e2483849e1ad862782afbc189030a014c01b95f6b13b00e4c4dc66f041962660538274b12f152c2a28146b12b0b7490856458b6a04ecb2258938e960c7ab9bc3532e6d58d632c86832c69624632e889f311f10fc451884ab11b4c8491e588ba67604c446f9889906a0692c43c0530112621600380f8abeb140ca74436b80e21484791416386d657d40b181ce8ac316d42b046e38dc609ea8a0d14122aa0ca4865558f8b6a182cac792cab107084416858818a0e142c23680f4a05340a419990cab0ff4964a65587d8f0a0db2c3dc6e304ed4ace09489328a5314a495958798c2217f4a5358778946145c07084f530eb4d8c99c5721ae422e22c39c5450a921ddac38c1d102b25004c3358078a4a601ac37c523291252a2c36c77f264913b62b784ed115961ae3ca87dab0d3495c3ca827d0dc61f4a97dc5d1037515e60dc81b70aee15e42ea85d709f24bec3e4586782b207440e6484f8f761f4a05ac4291096213c45187e90ffe10fc05a8078b0cb11e421f573d80da5cf2c31d03920860cdc81455cd83265732c30c78929251b963728278b0bf04acaa754ffa9fe0d62c2ec7370fa5616e0958932ac1706541ee81b68d7b05743c696e28d671af435992d0abe737b43f08e40ab53231c8f694688ad320f4ad488cd0ad213da8f4c7670b6647a26b5cd6b2c1555362d495f2833b166caa6411f833a047ac0dc59b303552163c89484aa931674aa453ef8dca4fba996d32f2659120e2d584829cbf16b472f55f98c0657e2ad8c5452b61565e00e9596ab2b146caca558182be5602a10c59d28414d6e2d0935aa9a71674a6952e78b424b9a458c513116109960f08264b0b312a43735857869261563a58776992f01b464b53778b024dda68bc0df01ba345ac29c3e307ce33ba6c8c3e307d63642c28c3af07660bac21057cb81be5f2c27a584fa4ae35dac26c7bb290d5e8e38f97a2b0971adc3d55849abf600ec22c86770f55611e37e853709c161166e887e11c25610e6fb94b18fc23922206c40d296132b6390948695532aa40378cacb083010c107583f87260e02658c6710eed2ab6556806f196160f62a5854906415edebdb875eb063038cc18583b80da05cac1cc5b3259560de3608498b043166cc105835802a006c21780f50a1160ce35b87a6a7ef231c8f680df037206dc2bb93f6af471864253852d2f461de2357c6b90d5d55be2df956f030d60c61f381b8b05f16141c14d5d87e63572357c6af0ca960b61f38cfab05700840409482b0531bf427084df09524fbc15b82f7241d609e3ae8ce6b04b1c7ca8558238dfa1382a7fd4ff06a960863a9954c877f0efc6d1411f8632047a99bc69f00e24cdc2408de508ba53bac0fd1f901155c060f59700b03b129c285581b8bf61542c0cc51d1ae1605e253852d09c1605623f981380ce061ac08c6c50929542e253950aabfb151430c84a70a5a57fcafe53178c324c5a227c44f0abd603e06b977ca5db129cb6d51b78c32129c29695ff236e1be437a92ecaa1b129ca865801b0022b4ac06c0e31609132e26984cb0a0d602e451890ca8d3037ca34857709ed44360ca910cb013129c29494aab00f01bc086580580ce4e9ac01c6192bfe4bb2bbbc69f090117263e987d50e020f5cad481b70b92175431088f909e951ee2fe947aabfb57f4bbb52ed8caa4764976546f8946037ca3755a9907a47b446688f32b516006562955715bd53be253852d29dd5ffe29b849ca9c31ae424a510d81ba538286ed4f1120214746e88de503ef129c0fb4f479e8e437411a910caffb11ac2cb57fb87f206349ed51a9a352) (q (ReplayFast.packedGroup 6 0x58562fe8620aa2f0634a8b55518e0e61da8f8c5ab08be170a83dc12931e1242e32e8475087e602c35048e9b10203ea018c0313345118e16f963c806300c42319078901f090c17c4463b35a41ac13f828b08c641ec3f28f6a88c709fc8ff824f20fa09fc8ff867b21c6011c1078341064e554490d846304663bbcb1a890b109221ac44f825920e2407cb3890808fcb133c06840e98d0603a2088c6810d4a242c42482bf113d03a6352961523e101ee34384eb01d21c2c476880e8063668c018907d20d60a2c7b5827f2d6100c6cd1803108f211c4835828b04fe3bbc7b5824d0072669a018c07b335a41ac0f0827f334623a401f82af2e2e082c1a683410c76585c1828fdf013258e4832804f21021984214901f006248a445087e5022241c2b1cc0572a1208bc045930f82ba4c3ab0bceef00f615ec15c96170f024192b0bc07b334623a4b8b857b05b6420403d99a311d266b41578327069a0d0480f86612452627c83888a110d659c2474d06b05163daa3c0c239335d15ee13f82f8896f08e48324123914223a448e407b80f600a4cd1824d1ddd01ee03d8683096d01ee091807b096f118ccd141238466048c330906b0516666413f91f1096e2434451843f096a15ec12180d11ec915ee0688f66896f08cccd8446384864192091c6612c2d01ee119807b335e41ac145999904fe048c1268f651fba0c1601a94b280f708cc330906b05161b340f0999904fe096c15e82bf00f6048c352890d114610fc25a824d1eca3f7401a9456824709fc7738ecd1db6045601f94b280f71984214804d3362242c48689111092239c3f288a30ffe58e42a090bb30ca110403d807902a20c143c084b70b42048c0858811102e231c08a84f50b96118c2bd59b18cc21a92cd7c68308f21984b0b889eb35b41ac1449074a45300c49144219809a1a0c11c8218ac3308dc341804f2c3166ae00780cab35300d4cd3cf9f0195669613f83d4ace30444b3859a3a0aa6666142906aafdb22a4400807a9ed366647b68f6905123dd2829d05320c20a2482b506fa0de0a3cbf6506fa0de0a0484547e78d061f9a871c03921c5667e25d810515e1664ecc99053051a41b2cc9c2870506415a5fed993017202f45fe599bb336667c57f59a1a13611e484a599f817e2a3acced66d2439666e05c80bd17fd6666ccc906f050e422acccc293051641b2ccbc24f332b42043ce907cb3272bf405f8a8cb323602c318464b8c961bfacc7c27f01a155461a79550b31b522c24f598ba3fe158acc4c4652d2e4894a14844b25b1661e09e923cb30b4d0421256fd87765bf2cc1c2dd2f551ca62db852f2a2a52aa035c66708821ca40ee406980d601a2cc0d29b2cad659ecb39548b2ff24142fa9254b2fb076c0eb8159284d65ee1f192bab2f3180c09583dd077a24cacbbc06f0a360422cbad4070b2d65ce1ee883728d565c622f851b09ed65be2f69486b0431aa4c1053458f124d12cb6d5d129f165ae2059264b2d30f24212480b82564dca3f4c7e910160392cb3c8d5118e5252cb2c7892879658e30197f2b2a304fcca8596182524dfe9bf81a4b2bf02ec30385af26e220bc96d816f0242631cbb18ed0a9b302ecc58881129b1110e3f288a1088560e63b59838b2bb102ca13595b806a0224cacc00f0199655e301812b034d65563639930b2a7146ca0b595189161e9aca7c7070f91653630280bb2ef1652e3c49440b293038408655218c26180c29f8193272e1ed4a905321a6424b22ca3d1ed299951be28b946ea50b1e9c9b0869d250965160408186b2870374ca0c3ff036d64fe0909318b27b019c92451efadfe47bcb8354c3831a02ec28b94c2b27762c4415593984b241b2c9bd10d0a465222c9ac0b9021d5bfe1f396fea363053c8d848199032226ac99c66d0f49055e0ab92a6b26316f424e55f782b257dab9bc6792e6d64be0f581e706f1619632e9864b25b066c3dd840f076142968949103057a404a7a3d92d214a08e47a3592d83da08ec7a347e78fce085ac95c3eb029e50e2c3ac4a330ea13cac94c60b088a136ac93d8d30e81649620b80f30fb617c42fa850f0b26073ac91c51f29e164863c685c126f61ea43359854a50b527ca3c812100ce4a12c8fc12b00e650c2c8ed1fb0db6223413d591b8f1a497ac8cc0ff02dd645e1eb9539287a3072c8ac3e307ba359ac89c013003203e2c88c1eb03d20ed249bc9371935643e2a4832299d302a407c4c358c960c9260ecce9321e30d41ed8c1cb21f0f641f08c1e9007200c062590d88f20302b54c61b2d51056e0ad91f699d30f7467455479622551c58456edadda37dac13d8271a3d33ae67a8c2107de33aac02c1213009642e38f9486a52b101c94a59098f1a49822e1c1512a6e04a41e3881f1042238441685d10b8606a2c83c53f272e20d4455581fa7aa057495380370f1a16ec30b91e329264a1c2ee981eb20b495cc3d95b70fa5640e2d0818d0262553ac31d26726ad59b639b98d2a36301b42d091b12cd95d260048324920f618c4839748a16f0cdc85b5901865a4502c7fd0bd066244e2c7ec24f25c563ee2908435284163e638a94aaafb715b4bed882aa6af180c9ab58f78a0a03eac7ac5c10f12056430e81d1254617742f085e30b2e521c90681c6b1e7074485c54dd8b825372c78c3c70bfe49aab3ac1c52ce963be15195b4b1db) (ReplayFast.packedGroup 6 0xae4179873f0e7a27448029007123a0a14145828912423f9c7aa8fff10da5c5c157922920160c9cb388fda9dbb1a5c80496551db94026c2b92110e724022c2bc2df05ba402276ec79506ee1a5c9088edd20021f1c17c873f200a615c14b82a31fe63f9c160823b190d615e8008fff084637e203dc6cb00f548a6021834d040d196e32d84792451604e33c9856afc307141758b36af6f0a5487147118da21c42bc7c4a3112220ac9b85583813a560caba4eed9dd63bb41c38ef0aabf051c0029884a6eb014c7cf80f8a6bf16749a7c45f086a128cbea937509e5320646084c2968b117caaf97d4925f064c2d58435017604ac4974b31968a2cc40378c80968b01b40388b44a4574d7c9a74449893a1264224922aa9b347e49138086a97703cca86542f80de673a9fad96310161994bdb52858f1a33328d0c5f309b5467e219994c99bf019ca5d4cd982a2467a66ac13d0ac5334e09e9838999f604cae54ccd8b725242665c51729b12ed60ac91a093a327443cd8ccd3376334259fc6030b564fd44054ab3a82a3f2a4e8c9d119be332cbc78ccf27f6144491885b925d22ecc66a8bb519a62acc66c97e1167e4a1405d942eaf1f333c66581d1167d332e6658ccf0b724ba45d98cd5176a334c5598cd919af1484bc74ccb999e16e49748bb327ce14cc66880d119aa2ed46698ab319ae181405d85ab00de22c42198f4b0ed6332c1ea83c71f4950be3a984350b3a531a60dc1650f1a50ba4e8ccdf1836333c2dc89d125d23352c95d595103a1744a6b49d193a22acabe5c76b0917122c3d35503825a4d4a3e2c605031a184c25185172dea535cbe5856f10721f1445649d1896a333c5d989d099930634c9d9318976716e497f853b0d824a6c30387a70b22540a4e8ccd313a2333c2908bb3176a063405d8cd107d647bc6648cd70a6650442ef977d01ae5502bf0cccf336e4fea63ec53327f52ece29094c911a2210440d8cd101be274466785b907d65f84a7c81b718fa06345d995658f1a5242972c5ab25c953d622f992a999b3334559507987ce617a666cccf199a1c8466497a519ae038483c92ff19a6146ca7a88d110362ed499c810d19aa01bc97485bb167d41e66678ccd0e423324bd28cd701c21c043048cd50a2e5594468881b26722ed2666cccf34164bfc6698ccd0c4e16ec2c187d9341218b2666cccf34164bfcbd28cd70c22144429c8ab319aa41e4d038cd308be684459f806f28b2306c0688bb50176397c6669a13882a5c72d08cccf2f4a335c0e88bb51836037cc3a5a0f817606944189a0d902e572a83cc7c313a2333c29c9a0b25fe337c667923120f1682e6679a0b0a76188c66786090c0e1f0c4e88cdf20f3335483c8cd9086a334ad05cccf0c123354bd28cd701a22acc28b8ccf0c1233545da80bb1f55682666797a519ae074c5598417038a146c66480e120055e4647088d52f21516606f851b08be053ca2c92f8a0f341e4a5e84530cda6652d03c7c313a2337a87bd0f7200a0af488d4ce18efe3384bf05a0588465502ccec603264561fe30280bb031a54d48cc4ce182a656524e8c9d119c1540e24a99310cee540aa15c5910f0e50aa4e8cccf0b72274c4e8999ca427484cc3f48d78b3a10d4289845f11ad680e3a9936caf1f04ac03795492f1e572ad00c789290e1cd43d659ff831a24c2bf8c00b2fe25caa245d3e7247a3d2c0228539091567f616b9898b3f704c4a3959f9831a1fd493381b4b3ef01c434e98fa8b1f163c2c486dd0bee1d0425684a90f5e14f20c5c18b076959461259650a1df43ec84f833121dd666629684deb15f427c19790eeacdf1d2cc574ccf999e59bc66859498f161ab43d64b2d869e571a168c21107f61c1c07082d08f5f16548ce80850f5e2cb2b59d2bf02dd249e0a88926a87f5acc1ab53b59dde594c83252fda0e24bf483a4cdb806e50fa19ec75d0679333e66d93b50bf6274c4e88cd133321e2494d8cd333ee1d4c55989010a4a23cc47a88ff23da231c354881b303610d466a94f533ba213cc698b3f199e1eb403792b90b02306ca77846919ae652466454f58e021c7c3908cd729ea3322cfbc9d113a659b43d353b599a233644e889d333321e242d993b4b0df17f4c37534d8bfe0634a44934caac3558446559f582a267ce9cb99f1a57e4bd2cf7c78f063d61960149864b3db02ecaa059eb8e261b9acf4c76b0281679e00a801f02d25baacf2c5b30f594d8e037845f01c2146c086936309ed678ecc292f8b3c31e242de86b30f59677e0d988f30ada1882345c78915e61a2c3ea59dd8f12634c1b35271884a49c48d159db8b2e676690681ceb3af10d4458596f8c365984cb7972cb3ab011422a59d3ab96674640c8424b39f04b4a1859cd80da4dfac2fc18d0b42617ace5c6c12a7960ee0a8983aabfb182cafe59c990fe209c97a5273a4e651aace3c87d06c952ae29894aab38b01c4c7d59c38a464f22c7dc60131f56706036939eb37f20dc0db59bd8a724f9acddcce10fbe337ac2dc60330b5575e25e95d6b3731814a6152ad87b24ab2cdbc53319ad66d695f954ab3670634aa759b183a648c2cd7c61131d166b6037973925f1669e2d49594a53f109494f94f0b3474e1c9ab599999b61f8c66f530d8ad64c32c78c0e1313f117cc3a57958ec24aaab1cd795084958d68f3871f0bc2521ab0bc06f2861))) (q (ReplayFast.packedGroup 6 0x523c26d86fd0195414e20a925502ca62fa814c58529213f9e4be806f14513de638789f4949710b4090812b1fce292a687cd0f2b5e0cc48144f718a324d3272cc9d113c35ae47bc49b9a28242dcc7f42f1845e0bc24ced4892999266e006801f00360054b6c41a18342288a4b0c1d1137106864cd897d0342278430b96ab13f1068651f8961034227844ce906f146926761b08195070a46644ce87b113521e24be3499da2c6128c0ca8611107220f44ce8a29119a2694a6483bd0c0a2c242169695024249ac4a349e1a0a6295a4b0d053133628fc4b08a57134a28b40e889a912b2064c1de800d003626dc51a89b98c124a8a4dbc611096a128c3029371017603344158e59112126d605d8f7093531ed4536496192ee41bc8b1900912be250c4b8896d12ea0ef40c99371086a20c4460994c834328fc82989b91336258400f800d002a006c30b96ab13521e6c1c2842d0a8e41bc8b189b5136225240d089830c0a02ec1de8193035620bc41888731182653421a89b72d2a3d2c9188607024204f43a981772bc6466c4f05053a0a6270c829913b07ba06543f091d12a5a4e54536552daa62052cb618a6ca72b5b0c0a5842f0a8e1704b54878907ba0e1421697c714921784b5689a502420ef4cfc513b933625f2829c7e114da266c4be8a2d82b25b0a4cdca3f2276266c52b913b145a26940a587e120a64e5c41688f529e2474651f85190a2254b451450538c3a29b43c496eb0b662922516c9a520a628fc89d899b14ae169c3f085ff14da47445168a48a44720b4beb4a2d8f1249844f2499b82d640242dc870f20de458c4ca899b144e67d44f6499b945a05444cd4a2d93e2252c49789ee9337064c1de800d003e006c00a99f3161228b44cbd371257e4be24cac00d003e006c00a96dd1336251c4cb899502a2168497c806f086a20948fec8b52fa9458e29d952c92a341bc4a8513d8f124dbc2f0886d290d44ee0b589c3227640244d29979149144ee95c91ed11e60f740a78a3f14ae169c89d8a35134a0ef4cbc85ff33f2292495981213072279289dc5152c2941be2dc92e8a0a767cc4d2500b8ea65172804c42d001a007cb4a99e91e9540160c692c126a53fee3c68b4a9fcf16cc3b585629dbb1dac66a4d298c0e5af2689c0b91ed933562da8cd49a1f56bc821832f21952d2e30b85b92dd50946128989c911f41bc829470f8f1a1c3a436c7370f591c3e30e81652dd51c360c6959329990dd62f685e70b2d0c362d19394855f48441c042618d96198c37591fd2c2100063ca86970b060c34387886d00024ba429d853305ee0bcc1169655000a003c06682af0f8e0b2c55e8d1301762d2a000c9d1111e21b4387830d00021f1c1ba87950f1a0ddc34b85830e7e4ba429d853301a20c1c7aa87c713a20c1c068826100ae091c045965500720b4c445426185961f1c4e8830701a20d845a582d3043609842118fa51f5a222c2018d0f0e1a346e3ce8fb29a1f3e8c7ca838930ce4c7c5708fa31d9e3e541c4973d16cd2d2e55e8d0f1a36037c7678f6b185601bc0e88b4a923f037c68d426193a21f1c06883071f463e5416586d104c1223e34b98950b061e54000870f10da0b7402e830d04861f1c974853305ee034407c89d1014e0c1c445cf7b1f2a0a147d74889b1461882437c3c32f5921b63e387950f1a100242dd5d1300d1c3e3e3879518211c3642c8b128c6b1c3431a870e90b331e471199b91c651c46039939e8daf037c40893388c6f17fcb5144018c6e610c722430d80021c0418692430e81098604c838904c10c3638084010f8e0c3231bd6371bf10c3618687951bf117e6acc989a88070a8c596430d8f2a0ddc21187e30b22143472385950b064ba43138e250bc617e40e7830c880300043e3870106ea1e543c685910b061d04921850d1c66100458985170a3a388c9748e4488031f1c200911905a634a4165900288031f1c589913b2006037c1c48c79263e370a186cc111c6a31eca618b14860f02fc05c8b0084cf1bec91142618802216c133400180021e5491940018f8e1c043ca859100020c1c13086db061a0b747f998ab0db61cf488c84eb1c690c363ca83750002108c18382610db64454155906b0dae1c041bb8591061a0b2c7f98637037a0ed41e9430d8f8e34aa183c73b0f8e446cb0682d3061a4012130c6970f1a1e443ca80010f8e1c042c8858303ce0c1c3ce82610f8e4484b0682d320160c361658d2a860f299439e86550ce61be4bb08e231c22610c72293e70c4e38fc2ef84350a0e45742898e3284c319c4536865480031b44160886f08461f1c1ba879506c2164439d830d080606c4695871105ba2474490891f10da216413382610002026413f8fff1ff60c1c19383d48e231b443808637200a0264133885f11da1cf438684eb22c518de16e998301f602a439e8506861b1b4416087c711162224447886d10b223b4133891d0002026404b913d061a40147d6863705ba0174aba84e70e2121be3e383750f2a1e443c6837707b60f7443783891fcd21be1c2886f0e7a1cec88d90090fc61e7476e9120a01344643808d2918f20b74abe90091fe53f9e39d87010e7a44ec7f38d2918f20b74abe8ffb201313ac7194fe78fc656b476ec6710ede4f9c72342af86ea0ddc34b90091dba0b4c16e8ff320020abc7fd4fdb91da217a157c3890da2) (q (ReplayFast.packedGroup 6 0x1e5c9474a0f8c0e5d8a502c3eb2cc5280e933937094031e2c348836693f718ec323878b0d6a67943bb499d8bfe26724f8d96d120127be1e497ac93db2d640958bce93b31ef4a4248a58d9a22924eac6672ada0772231c05708c5274e020845b09b255eca6a49cf85de584a4e4d0c50f3a432a4dfc1ef1df643144dbc239213d113e305844e932b0824103863d000e09ea4c6c6632c2125fe197907085db0bb4b11472da5de1654966464d8e5a056420b80f3324a073c2c89402884f0f0417e83ef032a054c95999b30b8e4c32097c603016e04bc0d341a183421e6cb6284268c93038c1f381b6884f068421389a5031a28c432686510c9219044bf8a57144625f42d6814f131a27e44ca8a490c065e3409592f520f22794410968d105a5ea40d483c913a526564be85ad0f3610b432686510c9219042d796951e96259409083510696553c3ef83d707ce29b49ef83ab2d1a0ba4204498d831a10b41f1997b2a9e5d94524497f94ae28fc0d08427134a28c42dd818d0a8e10bc5118e6b12b253ecb5492e901be5e7451a89758a2e67b24aac59f0a7e184422f9790929b16ec0e94427946225342138a56929b06844e1897512aa16144bf898d2d8226fc00680150112006c0668969142626444a69289142126360d08e6b138625544c4c595288125fe2ca81c3144650f473549559386006c00a897f081e2554a13497f944639ac0d04975938618740d0879b02b228c44ba897f0b764e6cba1497f92ea109c0d089b7143125d64e18a31084e103c9328a5692e31dfc0a888e092db4b141a9855e92cb10b4006801f02825d1c2b1495fb2fa072a4a8c40f03360e344a5c595228d251e0338108884f06843cd96c48343109c4cd8a2314ca185c53181a1147e251c7fd96ab0296252c4a88965141e41bc8b19759250a280c50089d91392117c28985ab01c601cc96a495b8b42180c41c86a920165fca4a8c94b14c629944a38a3f0c2e5aac92b897f22c628aca2c895a9297298c5328947147e185cb55916320de25644be8a3529ea28a24a3ca6314ca109c0d08a3f128e27ac837916313de27b4289894b13f61e24c8b884f29f62d2c38089d50296545c4c4494ba0de27bc8b189ed12960fac06f94c911a221044c4894f831a06da4a3ca6514c628fc4d291a3107a23344ac916320de28d4a648a2892870ff43c2964b299d109e52d8a5714c6068451f800d003e16e43878a4b03a240240a18943084e251c2dc870f034228fc006801b002a41bc8b180cd132a253cca593af140a263407c89d9025603847a6494f885a28ecb4d89cf1ec5251e4bf994b12c9109e2dc870f03a2250c804842712be25d483791630c0625c44b680bb086a16747f388b0884f40242dc870f084e41bc69444278b721c3c4a1800d003e40240a1842d0036109c4f8906f22c604ac06689ef2ab227b2213c5b90e1e250c0a8878520121844006801b002a41bc8b180cd0112109c51792d7144d109e0a887850c2214fc2d092f5103e109c4704943a012252c5848943128e25440a8916326b6253a525ca4b14c526364c680bb1405292e0d08a0d0b721c3c51f8a4b13f225f4837916323c605449188a351452399c9ad8a489ccf1824303895f1a53458c4ca4a6594ae296e53181a112b229946948701147e296c4cd4d29941a61344f34bb591fe206c0844a6594c6279cca58a309497056400d8015149515a6071870707fe15a42bc4a5b92ee2692525cbb501f25b1a520c1db252128ce36193a89463068450649f58f120e32436c5c110d9279e51187e114d9273e0948a4b13cd26a60a7818d29f925de2ff818d0a3a037c2b495a933bd2556a7d80f892a717fc991442788be28a20d0c955084e288c0d08a3f0fc626944d4842d077a064c51989770c0629044fa83d912a6109444a882d26e206ac51880b1017214dc26f86fd139d29064d48a3312ee180c1de800d003e006c00a853b148242dcc798959146a530cb6c4a41946625f24bbc97714824ef44ba4a419a5229224bbc193077a27d44bb8a4107b2254c2128895105a4dc4a968a30946728cc52493bd14ad28cecf9815113f126a64d487e314ae26fe216800d085e00542db913b0a7652224dbc7df14b526a62a3842f0b7e5aa473549798b7e5aa24aac1a114c5109e51181a1147e524451489a514c6109c22f842d0b52255425185130c0a25e4b4a86070b5e34a4090936f258620ac41788c725b65254279870101ae466c4d489432a96252a4d4c60503260ef44a0897c92f3064c1de895926e220c44608a49086a65324aad0b71469109e85b89a9084e28d485b95930c0a064c1de842d26e220c446087df329a5a6cb4a8121128234a44bf494180de4e7a213c00d003603340c983bd08be18442168427002a2504519895514ca128c289860501764dc4a6187b5105626fc4db88c711225d340e884f30a82150c7378e670e0a1c0c044897901b219840348e4a935342dc0c983bd0dd226a42888e6b146625542518605288d39ae3ef8a6c9353003400d90b7019a064c1de89a912b239ac51a55938fbe256a735c6050946184428d9371017620ac7358890aa5b182cb5e5491834240d2a44c087092d4e5629b86fd32514746b4a95531e95466e20a98c0a333036406d84372f9144ee216842f0b6e14ecc0850b7885a0034218801b0c124ba48dc85390b5e) (ReplayFast.packedGroup 6 0x35a40c9812906c6364c5698425112a225c41692db26ae4dc40b68d8f1b025c2c29a93e686c71eec6b485ff270e4c720afc7bb0f6e0c7c1e8815f0f7656bc95685f5229244e41ed838919e24454a9c82d729d1057e3dd89052b5e0f446b4815f03a236fc3dd914907c233ec9d787e31b81057e3dd8d690f6e0c7cad783d10bea057c0e7914922720f841b18cfb05ba43c20afc1610f762d940948d691416281c3db831f120a06c4ad783d102be07048a48fff227240e41f082ff0282008c01e80371f4a3c7404a80ff00961fa2482c7bb2b5e0f4483a41618f7656bc1e887b717be058418f8bd507b20bf48a187cf228a24145d18417178641cc1c5c3d905fa450c0e28ffd058610941c5900d9102224a482c7bb17be0bf41ec95af0f6206541c7821ba4e6221a0b0c9a1134a1eec1e885e102c22f0c10d8c0f120a40348f196110f9e67740e9561193422694a73500d97461eecad78bdf07b626844d2900d0f9e677459088372e1940363dd8bdf07b6075c84149058f762f7c0b08bc32b5e0f6c20a83d10bea05940e789050436303c3ca89a1134a1edcb8e900d24ee4dec0ed500d83a25b345908145181204b4822421b8f762f7c0b08bc307b656bc1e885f50bc21f8c60692ff2f4a2fdc601821b01f6105448281d116422a3cc43806f1e55086e3dd8bdf07b617d410d84151746038c7ff421ba01a038c5d18165039d05863ca87bb0f6e104c10d8160abc708ec850421b88261eec5ef95af07a217d410d822522920f745d181652ba762540e755af87725e6aad6c54b321d564e20994e6a86b14ac2539435278d55ee2e092eaaadb0f541e99293880a4a4aa23c2fd22713b26205948c9d87511c7618ec8a06f198c81b86ec805f198cb04802e9d9707140eb4ec58b12162c1be4e839d063b2c2a78ec48a8f07a42a485470db619d432a54478976511aaacc24b2ca909161229654aa5b17b4bb7420384062742a8fd80b0d4954660fd89d0aa2f15142a5858b0afa6372a7ec65f046e1a0c35253a98e7e189a3e8d3a90fa13fee23c8ffaa9bf17742be9518a9931cfc3d654c385ee2742751c03d312d0d2e2a2854b006e0d2c0a34e998bd615142ee948f08a93a467518e9905123a42751c28f05023a8a2bfc57d0afd149e081852680f7040403d45278972149a385c6872c665f9c385549184fe554c1a889e0a913481cb9b92c49d8712fc76154858ce261caa23c4bd1d89509610182b68037005400d80f4a7531e6c200930d0fba37ca183d675060e071429981d6a613241c1c98d0ea54b16749844a13824255223e8d30d1bed0c1e0e281d3060e284c0e282e12cea0f5c06b87d103ae16ecae48c5b1bf22bb46848bef1bb6063405d99432a8220f429088171ba25d7c08351e9a54a44327b1d42f1b5d0c1e18387d1838a59d4bd281d6874b16443e8850686ef0e943d643718a4247ba1a6c5df0a0d0c1e0e281d3038a0b842108a132cea18649bd815d03ae4f9c2dd95c90c4e17742ef834d030e3d8c18384652a760dc424a86770cf60d6c687922e860f0b84ba080532df250540458247049a0bdc1708421083e47a44e8837706fe16442838733060e4cb670987df1c1d0c1e8f4932d18220c1c8d6532d8fbe4cb45fe8b110a423f2a1bbc30f07261dccae189071a8e1484562434d838a075c2dd86270bc617842ee96752b924f9c30f82e108420574509937b083e458cb7c814702fa0c3cb7b8455069a1644235805f06fe08b407a8243013a029c1d983cd06ed4a2623b999e86ef47a44e8837725124ea2a01c5212e0d4ea686082831f510dde88b928923d10d36170841f0842458cb7c8147061e18642cb8377069a0ecc1b993a8869b0d341e6825505f14ea6b7c8455076658348f49289235a457425e915ea5134a24996c7df1c1e10d471e45018c32161c28085f6a61b100496bc7e10fbe390a96ac5211e8148be6ac87df1ab5284eb3a82e1038a490c39d873f0e6e074c0eb97a527ce1ca42dd841f0842189c2ef8507310216440ae91632df20dfc1878a13028e48ba8d6cfab235a3eba947cdd1086a37b2944d289086a38e4bd28e40a513382cbd28e12a4cb6744086522f9f3e520a8a0c7df182126e64dc98ff228147a671087df1c49284e50986c30d621aec3b991e90832107cbab85f12dde0064c4051e9942648bc07a9881002612b48f4522f8032029c05491d90dce47a6c5d865513b210828d6c4b91f51458e008801701e926e6c8089b8a277355421a8d46979f1064bab841e91a746b420c43a58f1a1e2421043a3874a0e8a03dc04f00f5118e12384628a4f2f3c23b920311a6149a03dc2c9012a01ea865cfbf21ae0a448c547918f2248ba85dc19b29bd41e6bd880dd3019402e22994bd3265110623c844099d705f4cac942490bb0b0c42e4573983a33aa276c57309d93fee014989093ab00cc4ea4075804a01d27f3c5ad2a953d8e05397e091af180446b4f4d8f7267aa737c5fd338501ae019806a901716844054e678b5e631a694c79532092f3e33090ba84cb0a2c1324b598b42658a5a5c4ad31f11d1e3a398ac94cb17fcc534a138862284a52dc2a52d61292e15995d2815b02b4bbd46e5815a1b9251fc60b23d128eeb5a81a0946b06849964a318f765f42517c4292a3d28ae2d6954e94531844ba64a278a2e5bd2132c6cd04c9284ec1a81a09423))))) (q (q (q (ReplayFast.packedGroup 6 0x28f470b952b255545163dd86378c6e368a7fec15f1a85216e42d8a2a99b300240454a2b8bfe24020afc15f158a057c3dd8d37179a064c1de85f10bc228ac66c8413082e34bc61891a3107220ec8f6882d25b623cc9b88d4d228a355c8dc8ffd1a8e3564aad94d116ad45169b88d4d0bfe24044f781ab1a8e274405898469ffb057c5e687bb1a6e0ef40c98a2b19b2105c61884131a5e468c41c882d26e241bc6a64cd982be2f343dd8d37077a0f442f08cd918620f7484181d703a616ec31385392f4a3534cdc8d5299b328ac0af93af1ab233643f18d5699b3178497f815f0f760f445e68a2b275e17849828b571a6e0ef43db8d4700de4e146aa88cf19b63c72515c15f179a1eec69b83bd07a21ee42fa8ce707b633646ab8ffd2106076c0eb8159039e6294891825913a20bdc64587e31ab228ac2e0996f31c234ba7fec15f179a1eec69b83bd07a241d40af89e513c633646ab87e31ab21f3ccee81da99b3057c67387bb1a6e0f6c5e68193077a0f442f097a525fe354c6a380e10a36117cc3a8d4d25d254fc29c85bb22de074c20a81d11a5e2d5c0a88425112a225c41692db26e24be46a691b91a8d28ae2fa85ed0c36170435e96ab02ba20fcb548885039e2bcccf0920c941b196436586a32cce1c22503c7b724ed27e633c92d0939b4aa4abb49cb85b608b24e1d5e3220524161eb971c919f16bc92248858f2a0574bef861b2d56539c0eb488382ba5cc41be483f8f6e1eec9508777ae6249ba216c5b52489007e00f800d085a0504b5643ad82b207440e443638bc218aa0b0c3dd07c635a20afc7bb2b5e0f4483a815f06c605842f081d5071316e49b7416186c60e240af87bb0eee05841eb83ad07ba0f8c9378d688eef1edc3dd861b03d60c7cb9896ab2b2617e60eb92a082c31eecad783d120ea1eec0b0815f06c620fc2e08789071256bc1e887ad0b821e243db85e11106079433788850bf21ddc9b048858f6e1ee43dd93e929022834a2389f8910717040b587890f361edc3dc861b110a4fa4441818d206605dcb75948127b627da442c9b90cd61edc4e689cb0e56677241fc3630b82057c3c483890f7656bc1e887b70bea17c42f685e1046641d48a48413110a4d8433587770bf240cc85e817d02ee3c744678235164a43c21d6c15f0f76312cad783d10f6e0eb418f92ad18810eb6bac838886c7057c3dd8389075a0d8c62583d918821e541eb953886c70f5c3dd83dd07c60d8c6b443ad8712057c0b087bb2b5e0f443d889c3075a370448284131b2e20fc8d149058f760f44ad79148875b05843dd83d12b5e057c1c489c3031a17843f1978d075a281c4828b94940f5e343f187b70f761ec42f08a071b7e38e498585b5248a364cb988a0b882649ba503d78d0f761ec45038dbd26165d646c74a078b761edc3dd87b10bc24914090914908265e949748a0724d64c2c3028db0940f360456989ddb372361a4e1c7bb18961edc8a48413063e511c6204905972216bc9b743ad825228aa1c4c3ad02be05843dd95af07a20e246148cfb07ba27743e790831386241469349dd98521eec67d83dd229230a43dd8cfb07ba06344ef89dd0f6e1ee43e689c31a4e6774a408b490f5a04a42cc954e93875e343f18d1f1a4a4f9c29985391a323444cdc8aba920b1f2c36188858f5a0d9c2dc81d4910727044e18c77165e52041b3456b87ce0f6c62543898f760f44ad7816102be1eec2b5818d07ce66fc44283888ad71eec3d8856b18950eb60af81610f7656bc1e887b1075a312c614856b83260f6c8a487cf22a60f6c8a49075084a0c1c44988831ffd0eb63dd87b10bda186c0c6856b07ba24148a487cd08321094449889523da220441692b925160eb49ab8b4902960bec68f837f0b6a4964c6b96a8920b15ac442c3dd0f624524cdf84250f9e224c8a9888391020b0c1c8456b8f7633ec1f399bf0713037456f42ef857a0b0c883415f920a0bbc30f81db0f76057c20a85f502ca073c1c4879507a21edc2f0856b07020df48da973100125e0c44182472491220e44185b52b1e5b9a441c7730486241a2b5c7950f6e1eec2f6861b07020df402e822d236a5cc431d9259001208342e094bf120d0e2e2d18e0e85df17d43dd83d12b5e0584482815f071615ac20a8165039e1e5417783808fd30b5c4f0456b882a05943db87bb1a4a07445a481290ad649b21c5c38b02be10540b28795120a05843dd95af07a21edc1ed8dbf03a22d94094837d0ad75cc481c438b82be10542fa8165039e1e54bef890502c21eecad783d10f6e1ee42f08389071615ac8da9731003e41140948131172a2e442d791e50abe4b24c54846b2ae115ae95b815e871710540b2879503a20df43dd8dbf0f620bec1d68883112a472a1c4c15f082a0d8e3ca953885df0bbcb8e415f920a05843dd95af07a21edc3d8831f02be0f5c3e7841706c60e241c58cfb1a4a4bc40e8888516924b6c43e95370ad633621c5c38b1b7e07445b28adf02a204a42128895112e20b496d81a525f202ec6d591b91b610e260b0861f0f7656bc482815f07ae1f3c20b83630712076a1c5c2fd071645121c4c7e30f761ec4212889311024bc45068a0933ba37021b1c7bb0be21ec46b48cf106c62d740e88d9315a617fc0c984251126225444d8881105a23ecc6d935726e224044e88d8f1b024e546bd43638f76) (q (ReplayFast.packedGroup 6 0x140467456378016004c2e085bd0111588e50489a1077a287ab0ac4cf27cd584e2168d42a7674ecc77e442d979a0ef469b4177885a05dc58c56118f4e1f42afad115057a3ffaaf1c28b1e4d56ce6549641198d40bec57902ea48b1f846ad488ba48a44744458283218d56ae36087d0ab37178c1d9556b809a1a0cab555978b02160c34d5593885e10c428381a0a43f0c5490f558f814209eaac5c5072ae35a2439186e50a11557e30092a48e2f1c8c0d08716aa9f002c00e81432e0154ae0c6814f33e2655aa74cb5924fa5572a65c6112ea552060088005028d51c613a98990156071aa28c3f730b54bae2e0875325d5512e00b8009019550ce94d808ea847001cad9540b82ba639a9d8c195276251aa9dac039040d4bf621a851f28e94aee69382111b2d2aa6832907d046e415251ecb4919e230a468f92bb17850cde03693b4865b053c2d3899c86570cac196833724820cd2196ca3d065741d483892fd06560cb480f973721010cd683a9055066a407a19bd07521020cdc82a4a3da78a2aa4900800914794f1602197310c7e08329b5c5e326094da63c4801f0fa94d9e31d86452aed4c762f887cf0a1d1d4618b87509407280ca67530b82a6566a972c7bb2d9546a628385090e02035c8d487c88e9b0c7cc49874d26c14b16c54955e904704ac41192f4a55302e49b5526fa4de49225dacbb529e149ce0c3926f830205640eb526db16e053ca0552698b725722461c0bb1066230ca1993709a6b4da42124bdda70e27ba5e5cbcb078e0ee45ee4bcb97960ef469a4d5db22a30fc1ec8c48833f09e43728277033e17da60ec18d2b5515ce60e85731aba0fb41fc8c449abb357461b524fa49e49a4856828b1efd49a614882851f31493e7e490db050644ca922c88b05160a448545225a2421e7488d521b8b1257d28f4c5bd0f124f128e5c165082252328c9c5890dba4b628a2cf4b26ce48f28a1c1d12d4d42ee1e3813126ae41268e995489ffb16ac45992db28a211fa74cc40f217528f61a4971493e71984016843e939b029c07c49c380763a624b2c7370e721272482c65f0476464a467c5b308b122162d98596856319d4158921a91071db4964472b8f6e1ee43959576907f241cb9889b88f971edc3dc89cc8eef52cc00295748adb20ac2b699468ee304a4ce046b3a3d228aa31bc19324d24432297c6bd13e513f62e0994889ef270c78444e984420e02216c13102522dba213c00728450fbe92c8382843716cc10d401b885e068400d871f0a1d0e26519947284370dec3b387a482ef04b45f44171825a1d74821415f81c22f0a00fc01f02be2fba00fcffd02be1eec6d1801f02e2684c6bb82fd0f6e0c7c1e083d1227105c61c4801f1ffa057c3db87bb0bc2086c0b8973102ed086e5118a1f33b905de10d815f1ffa007c1c48c5b1be617849518aed0b761eec6d183c1031a1edc3d885ed0c3637dc0b8930b02ee35dc3ca971d06fe104c684910d107220b49b88ddb2372572490941719b460f040b8421b82be086c62d437b8cda19ac962421b831a17fc3078389003e3ff40af87b70f7617c43d885e11b46287c51183c104360f5ccee8df70b4a0dec6f6842d02421fd4a3899f9105614442b891ed1122253c27480d70a16379210dc15f0f623ff43dd8da3043635dc00f971c8713007c7fe815f0f760fbc27b83890bfe368c62d83c12ad24acc4828d76871313dc7fe83ef003e057c6f98c5b0bc2109c1c48df6884f1eec6d18129084e35dc2d68905336513de00f8ffd02be1eec1e88da30782684c3dd8da30f6e0c7ca238d76889b4dc470f43ef82be2dd210dc3ef04364bc20a0c7372d7d045e38f8e26803f113400f87cb0f9e1c047fe815f0f6e1eec2fa85ed0bc2186c6d18df316ea0f040c985ff0282316c0ac81cf01ae2bb427e8df70b4a0dec6f685b5085a045c2cb81211bca11740d4851d2f2e13da27eca23143e1f2c3db87b90bda178430d85c10b2e1a4c90685050caa1acca258de50f4a37b428e875333f505067fe815f0f76368c1e0801f16ea11346f983d10f9e1edc0d8814109fa221441f44fd8f761edc3e78da3078205040c985e11bee16941bd8ded0eee10b2226c01f0f961f3c7fe815f0f6e1eec2f083d11b462dd41e093052546316c0a08885110605c62168ded026228f20a0cda3063e35dc17e83ef2285007e0af87bb1b4618dc00f815f1be5045e2fa85ed244a676a00fc16b0f963ff40af87b70bc2186c8a285af27ce007c46787710c765f340a081712b92113408b417182521f2c4b28605263a20bc96d8de50a5e13f41ba814b02e22c449728e0e92cb5e9470b41418bc245142d7816b003e1edc46787712f9a18ec82487cb0e023ff40af87b10c36139c4b2924f236a376c08bc5af0be217b42f091b909c655e40a08011022e532a8dac1930c0a28a4415931c92cb18ec2f685e12b164b1400881170896532a3b8c5e12b2e25943e587b70ee24b44ac58693022e0dd200fd14502d61784a2e8767003e057c3db8a1f255545163dd8ffd0f9e05ac0a283c10252057c50f8a2329ce28f2824c5111ffa0f0431b812902d6057c3dd85e11be650449f38145147b1dcc1e896ed209118de0af8ffd0f761c7c31b81a1147a1edc2f885e10a22255c58292ab0a32145457b952b15fd28f638f87b70be217840d091450a22149428e85231c06) (ReplayFast.packedGroup 6 0x5d649d794fb1c0b3814597456d831a4d5c2b68934b15b2b14b4f8ad2b14f0aac4e844858b821e2430d815931ea63cc98285dd0b2e12149bb58a3a58a5902c4ed2d1290d626e1de8c4ab10b056430d9884ad1f04840d1968f24916216c428380b123007c92a4865859e219444c5885b10a51248cd85ed24b24842c42c41502b21a544e7822d039e018c2f796a8b0af0ef467d5835878e584ac13c5e3038d5f6e0c6860303525f6c93d5823877a36fac06c12b0b42601e0a8954b33e64b6c67d889726695fce2dc94e78f12059420a870f2fbe539abf0cadf33ea2b4abd8c3bd15bd5eb66dc8dab32ce36c211fcdbf33ea364a0fcc1f9047d5d0e3068502ad2311ecab555f1877a2d92a65c3c7186153161e38d56a8774ad44ec95f10ca94b1e25180e3298a15dca1d4e3f8c92532c41c4e05989667d46204d8d878e2d5a623c417187b4c142f183ac932f38f45c88e3f1bda36344cb97ad1a3e311c92b8c3d18e6363c0c694cd0efe4d548f68cbf112665a4a614c479a3e311cba997a52f2231cc9638e26987b0f841f38c3c988f0f6c1f38c469b1b38f46c68ded132e38fcbd687bb081e5e943ea91bb0b061c049748b091c36347cc3b8e269b7714e4c114d8d9b1a38f26dac0bb1a69369eb4d8e369b1b2e446f68d8d1c7e5eb4bc88b091b7a5e940c983db084a225444c882d102e4dc470d91b91c4e381c070806f0a3604326c6c9971a3d358e07085cc98e301bc28d97428b9b18442d6955b0a36117c40f88c70b9a25c25c7d31125fd265e71f8ded2f6253ecbac8d63171e36ec6c683bd07b2265c41b8c70932f5d646c6815129f636ec1de8193266611a42f0858325fe4ba47028b09132e386a6b1ce3f2f625d64a7d8ded1ac65e446398dbd32e6363a6b1d75929f65e9420b933308d217842fa85830b2a4bfc0e792e91612035c70d860501762e446b1976f105e4b6c6c7955b1c0d358e6da8d632d22369abd8d7b11c794d260949348a71b05441f2938cafa34d2c9b857cd87be0ef40a8938caf930ef4aad83d933095ec66f697ad8fbe3902b48d55b1e1e65da71fd69b1c7137beb488e3f0fbe37bc71d4e3f9c6e1f8471f579bad3637a2bcbc0e132e15e461de8dbcaef70564cae576f83260ef40d55765881e257abb1c3c913a122decbf841502ca1e5429a862524aa684c2fa99d906e920a641488b69a2b12b43734c23984666e468a4dff8a2e14846ff575f800a6562514c51714515d4e0c68193188d5d36bd299b91c4d5d2e2f885f3075d5d1ec1d950f124d5d0ecb888d110360432b80c1950f6a0fdc8d456cb81be117c28d94c48f971f2cb6556eb834a5af69a5810eaca361eca43500da01a5bf29d8c5c10f56061cb288380822f045c9d897432be52916b5e80110459045e08b93b12dd65c046c795f32d3629249d798611bda0f645228cbf1a3e24ec99a82111aaa224c17e98d0add74ec4b7581169a3b609c68e56ebabe65bacba1d69b0c361af4b55937b0e6e6772ba0c3d106555baeaf983852d361e24be3801f1492291449d52f191024bc2638cd8d28d631c2437c19310dd4ec6b7581171c36064c2ff83850c3e2e44af997590e42363cb4d970115e64ebca4383d703aa31cc2f087b10be251ac19693b11072144412b882d035602c427084dd0dfa0f4c4e8999305ea47fab7ac7b51c815baeb7596f5022d5cf620a87cb24a95bd6b4d8d1f0f1a57ccb7a929b1492381c58486b318e6059420a96e327a55cc66949938ae030ef46f656f597220e1430f8145003e355492a83c102520754810c3d120415bae08b8e1b1b1e57cc5c88d1f16120fb40a885a70bfe37b41de848f084a381c44d81f711f6389cb5fc51d0c41045e08b8c08a417007ca434117822e36f2040c4150f2a482c0ac81cf093e17bc040813929065aa2a76d4ed3285045e08b96beadbb1bd4c6542afa9264c7c20382aead7b1704ca494932d795afeb5f969aadb30f3417c56c18a6e0214caa56bfabe6652c6395675b2420df24bbc66f0cf21eaa08bc11712ee5a6c4fa95f292ef5a6c4bb95f30b82613438f87190e264d640d08a45256925deb3a8976ad7b08b4b2a800531b932961e38d548d271b84349872e92ef32941db818d2be66594c2683d70e021c7cb5f8ddf12ee2c22652c5c12be66184cb2996f1aaa0f5c0c696bd194a5afe9ed8d8e994b35cc6818ca5042243c2b5ec3c71bd95ad628781a0822f045c6de56a38dfa50da6f7cdef0fc25a8a6f7cdeb0fba37ba08bc1172ceb59d4b5a56b9825240eab5ad2571c8153360a783e729995ac663997fb1a3d045e30f811703aa57cc6de994b2d355ab6c50992cad4f4b6494d4117822e57cc4c48dbcad4737bc3f18e3ea0f702e40d24117a0f62e446de81172d3738f43f18dec822f2924af9984d32ca0f5c389871918e629146048117065a4ad428c91e91c0d0cde1088336a0f72e446f68c731b1e302483d8d54aceb1f0caf9567181720f2c0d552efa7a64da24c4c98925dd486e3dd819b0c3a103ca20921b2375598e0ae96e8a8db16e49d253c183a24f0498251c9aee251b48e4456592da1592accd5992cc6434c1498f82acc70a3c1488fbaab333f4c870828d230d25b6903896ca913001c213972a8acb5664a4497150ac9592e321974b228959062dd81d102b2060a9a4c06f2692043a674c609262d140602f85870bee))) (q (ReplayFast.packedGroup 6 0x117c3bd96ca999b00546cb8a0710c616ec00a8ccd162231dc974987f1c413336503801502b20744c7993050a22178c30481c701ae2c4471097a528ca38c4c4f8e0e98e31674bdf4c3b877a370261cc6112f1d2df60e893a095a3361456899b91afd218e5aa801510c6365c63b818d02a60f8ca988b511621298e29180bb2b75218e00a8b7d140e298c5aa8863136237041de8b11253e2d4628e85250a462d44718486382b2103ca13896f079a3a644b580d704ae0bec3808d971a4e304c17b82cf198a218c95d99c696ab00547214a6396fa281c00a854d13a2390c53189d1079200546e0819316222d5405c95bb0a4a148c5a8ce0f03ee3882531c1590c361eec207819b284e50f44b598a13222298c60985890f1e1e4c38f9743325a2d440174c139b2e0f846934b7d802a390c1798a070c9a00544e883c929f62d565888e311b8202e428e81932b7526c64d88d6707c233e25a9c06717692d463bb83412dba493a5a6c1393289281e00a8a07172d2d062d08d5918ee0f1c0c69503257e4d5a503cb41002a495c5a68b41140e495cbd28015082a059492a9a130bc217d438092ff039e035c5a893971056231c7188b1132e2383a5a8cadd1b5231c46db4b41802a2d045cb4b4788be146cc3a4b41802a2d0400a89eb002a281cbd294fb12d61c04a20858325d2349c5888e3130ee3882503c015172e281c00a8b4724ae2d3663b99791b812d1e00a8b4198ee65ec6cb4a07802a27a45cb89a7002a27ae6cb99f51b8127a60ed997e93af180c97a927f101526ce02989cc93630f6c1ec8cee935f1e5420a96a0934f076c4c4468b8d164b324b9d31d0fa525be1e6992c92d7103c8dd495b8fb21f5c2ca98be92935104345c40f0b2a509a017c40f03360ed200ac02f0d160052436c0351f3e0332345c78906ce1cdca4385e10b931cfca084015802a00ba0a0c0e13105005600a814089e321b4a434141803e0504a4340158f120d9c2e4868b1276588c27880150f121704c308367253606c4345893b13ee002c301926b02421b7e0eb94b48d171cfc51d45c98f1262ec1b344f18c361af4b55893a802b61843c4929b09e2305c00a89c11275005600a800d129226c40eb808b00e23bba278c5c132921e2494d836730c228b449d8013001613c4237871f290e1f6404585f128ee071439f850a89e305643c483670b820dd439b948685574e04745402f805e0aac00f94870b720d3e39b921c866f304c61c991f18750aae2dc8789055606c49b785e10faa0f5c19b895b2ab90aae1558337ac6a068483785b91766517490e93a50ea61a744b9896f11ae25aa155c3372fe60aaa19bc3372c6a06842dc945d274a0aac3a99623275e2d6449888df032622744eb933513d10cde3c49441055758d40d0906f0b721e245d98ccd274a26bc4d3991f136500be2a684f103b600bc0a2801f26d2521c1eb871f0e420aac0d8985f01f62d5c0988fd90dbe2d1a155c1db164e652c6af868a805f13c43c4854d055606c4017975924ae006c94d98f50ea64a5c5ca8b6516921acc5c0402f855606c43c4834f2f8e1edc27883370b9257c40ed802e8b9315344be9528869f553cb67433783621e242a6997932f64a5c3a996cf318e1e9cbe389eb140d0aae0ed98c10b920cdcaf884f103b6172419b98c112fa632c017c32720ea0f4c1a7835104fe415480f829705520aac8358f6b20fe1b3405d802e92171a04485495985ee0f4a0fac67f03e91726c6098af0a9a65fcc7c4337b18262bc27881db0b9225649c883bd30ae35a419b8c9a92b30ef43a9936d1ad117263c4929b0b426304c5798dd0ea64e44c0344f192b213c45a692570a9a05149b483d703620754c2f8d8d003e521c390871f0f124a6c5be85c9026240822e4cb5516822d4c5a880e30a3217225a6c54d028a4da41eb81b103aa617c00f94870e421c7c3c4929b16fa4f4c5aa8b41169a2d4c7b88b5089e325649b484f1082a2c9a6afc54d028a4c52278c959164e652cc1a84f10d1760d41e8854d028a40e40988b5689e304acca5878925362df400f94870e3e1c04301868b0ea6155493d88d511be17540c988c70ff6552c6b08d6509e2357a345d3913296007ca4387210d152c9e2a6814503aa4c5459393d38262407a98ac12b203d25662a693d303622564bac9257003663d43a998d1262a57c2c68c54d12b206c4bac801b31ea1d4ccff8a7892b32564aa798d0b1b70bcc1e9554f8ea606c42a6984d13ea1c4c38c801b256a553c1db99ff12f525660d887890a9a5b3cbe389590f6e54a2b67c1b10a9a27d4b67801b2a53631ca9453d38a9a62bcc6098db27a663e600d98f50ea6639ec4d98e6b1eb631ca16401b8862006aa16c7a70d5a1adc93b92d12859639e59789310326312a9e9d8c1315e10644e0895927a5636ec6d98e18f12059420a97df34264bbc38f81a0b1bb4db449881931ad11a2e4ac878923d22df411f980716ca25ec5a48b810d160f6c3d2929f0b02146428f8b8b29de2e1ac6dd8c131a35f8453c51c58026002c04491c4b1971e2494d98c1315e15343d39391318e1a2e35b8b7d31a61a2c38f83d7047e601c5c58b810a324a7ac03d807192235a49c78d7ab00f04acc03423f847e2e52c63c1eb001600740f2814306b56306c26871f03421e24a2087190e2662ec3d389c1256962ee39b984cb15f) (q (ReplayFast.packedGroup 6 0x180c53c8b5d16ca02ec1f28acb832634d254ecb8d1b5d2906af88a4116cd29ee29080712b95290653d906f1aca20bc46c8bb320de2e243018b83167a28cc95249b1a0de16e44d8928517661e349d18b5911be20d49cb8db11b56647c64d49b1915600544ba8acb0ea641bc4d89835153926c65209391077a26c2565d36d16b2237c41a93971ad125d683788ab12e91fee089906f0b72187400a854d0ff62b2c3c68165252a101c98f9285191e14ec97f86c10bba1e94bc493bb312a0e0ca93863d0ce21d04172872e991f36348108b8695971fec089906f191e2b2c6c68b871b5e2ecc810ca7917022cec5ab80bb0a4201c409896ea9b5f29e45ae8b5702620bdc6d74d85a0920692565d06f176641bc5c68b87011e180c53c8b81167602ec2ce84350a4201c44588acb17152e3683785b90d864e443a987690f5a65248e28b8714f225f45c080bb0b3a10d429094c7171a2e2a647c7fb002a2e6a645d17f21a208dc8804b8d8a6650aa59ecb3d171229ec05d86030a9a2e0cb90808f0b3a148403888b1171a2b2e2998f228ff7044c8378acb17664a54942812b20de548c3a98b5911be1fec41a8cf719160f1c64781a501762bda645cc8b323e351a67bccb702922bfa647d91f285e2aba565c12b022641bc3018acb0ea64db45ac88db116a36045d98ad30b425c2c6bd92e7086a1484a0f4acb870a044c8378015115625d45208acb078e078c6974acba0de22ac54ed39113612906193939103c636046bd991f1921078e30985a10a7e4db40a8945f0f0a0f944eb881f10424b6c47084290cca21e449c86a930fa078c6c28368936304ac4d88d81148202ec0d2882f25b62364aa48149191d2906565991f153926c6a2f83e5330925d64d88d98915741bc5d94855877a4e1cb52468980ce54f2215c8df01626222120c6c10b7a5a5a001c5a10256184c301853f26da0544a2f878507ca25d44eb881f10421fec45584290cca10ec43c8939105a0da4c3e81e303524d0c3a280510d1206440c787c900062394381842a8227005408982410fc200540898241304608fc5ca8dbf0f1a04ac2d0819324f61d4c4918e0b271e4e44660452987d20f7c67b4241848237145cd8e471b32064c1de878d12624a6c3a9984527224e3c663424186c2090411fc7e1047d09066e299f51735044e00a8113048214a4835854d028a066c095913b0fc220342038d2507d240ea294ca411b310906089801504820f943f094c5172a6614a2f42418a9a05143018b9b13da16840a8945f13ae208496d8433105a23dc7238d5b0c420f1c28881a5016212ec71284df0dfa0f5481c4113a52a005489d801520420c9c0898603162a2e6c9b6815128be275c3a9882525b610cc9c8885511ee331c6958e4704225aec0368e6f120214741208e25308a38d434e85bd0a51044e3f08d25172a29545288112a277451c6cc50218ef64a549988753204244ec8a3c7e11b2544ee9b6906b8fc22e52810c77b26621d4c94a8b9b26da366210ad31f0a02165a089c3e90f0a517c9b6815133ea207c41092db13ae21e449c86a90cca61f41b4821502253f66975856c98870f9c1f08c429ee30f94b174db78d9e0dfa6d7c3c7179620b444a8d7e9b0b1a240894d7f87ca10926b3d6bd10dd35960c9939726e22e226a8c12b28be4afc5e54d4b82b21e3435e96ab044534e61de83c71a7134cec2f8423031a180c0d4882f25b616849a94ac7958e2a641ee856c9a2f0ef41e38d32844710441be83810622088ccc64c3f82de0414cab44838d3a120a617c6030a9a02ec89d84c2984f1824a1a41fb83f65a649a8835491c714ac3bc47b382ba4a4a367c59724b2635a089c7450b42184c301853f27ea1d7c3d9892b0f9221ac367830b0226238a5e5d76320f627425aac3df19f52b46079977a940f04cc0ac819b2ef63b2406b8139327a04324f6c13113d92036208940081cb203407240fd8f0a184ca67815301f926c67128b9b1c2625d60a8935a90331e340ae96748ef7066c2059146802b25d400a877b10322f2c00f854d136231dc0c68a0726ae1e54bad882b0faa2b448f683d716a926c63bd801f24aa26c25aad6ff2a8e15b2568c0151a4d281eb4f80151b2d26c640c801512ea1dec5e583d116aa281c6e08ad113623332568c1d1082e420c6e08ac387b2365a4bac0150ef6356240cc975078e281c5aa8b7d0b760054bd294fb25d2495c40c969f15a120661e38a95187e31ac6138c6507c203842128819267125d65038b5516fa16ec3bd8015185e2b0c0c697a529f64ba492b8d511a2e614c4ba8d4a9abf117c28988c727f133360c983c733452d563bd801f002a180c6668b552eb6357c6ac8131078e31dc81692570c6e37026afc77b003e49545aac77b002a357c666877b003e00546ac9333078e2d545a88c13253d357e63b8d592d3e365a3bdca070ef6357c9e085bb2656005461d8ccd2eb24ba4bd28c771a2e06346b0960b107220b49b88e209ac336dccdc8dae9abf3334503877b265600543018c3b1b825d640c9902d07b6390c2cd8b510c4223cc8f68881221a31dc20a97b324a933be38f91be999b00545884863831a468c93389ee8ef7281c43185bb002a333461d8d970f762df463b8b11031a468c0a9883b107a205c3bd8e212f4a53ec718907926711dee30a853f237257247078e310b3a) (ReplayFast.packedGroup 6 0xcdc0c683eb30be2d745c08b3b0f0a16749aa80fd147a117422f8b8b0a66551219bc337165e000c6334337866e2ca2484c909064e2c9a4f6cc7b173625d60958d32910f044c00a888712ea1f8417a8b0e92eb005408988870fc200540898887070a25d417a8a4092eb00540898887070a2962443c1d30a9a27b444389751c8d27b654e814513da407a54eca9d17122e6cc2f8c7a83f70f340fd4b89861e1e3436183d72e521eb254ec61f27222e6cd01913a948315340a28113002a10845208b2720de2ecc9c88753153a4db4b5c8d2e964f2c9c4848b3dad3e364a587d285161e28cc5ca8b5911aa47b4aae8c74961f0fa41f58c2494b30c9c089890920de2ecc9c8875305ee5d8c54e99ff26da3102520c3e91ee124266c981e31729221e9428e4690df02ec6c247af8b221b0cb6087ae855f1704ca48159055d14a690980f323490eb638b843112120682157c78d055d0c4e1488f6c8227044c0ac854d0626074498285e3075a071c29482e102b2074498285e3038e63cc29994650b1f4b14b2094a126e914a60ac81d1260a178c0e380d731e614cc288946520de17048a1947700ce014cace965727220d442948cc314823db2294caff15ee4d7c5824313802a163c189852910de221c3f08d5b1b8a34ac1ed8ccc910f1f842cd86031ab637140988193125a4b0c712882d297623d4b5f8e3490df14a4419c7e1162914a63018e471b7e355c1ef845982622152189c3130fc2116418981130b1e05642e080150c061534c118529161a36fc52b8a531a4a064c3da85d713a221bc3c699492af64decb0e929b29261d4c34e86f71c1633042ce807124f663ec0908e1f24926124b2a837f05f60e3c44388332ede02c439f84de90df34946c9841b32920bdc660822b2bd5175e0c9886f2a665bf222cc3130b1e1f84c118dbf161a0f7c0c9860317ba1832189c1130b1e170430e80150c06153422c878d0d7a5aac7238dc5162a064c1de8a631c4a0c4c695957b26f6524cb0e929b0ea61a7466386f51c26149403889f12b76508407080b10866666471a43138c3a5aac35e878d02b217046a5841102720df41c09249062608940419849006a175a36cd34b14f5175e30e94bb24265b742ee85eb09c51166089858f02b2170400a85d71b8a36641de83d9162a1b6420d8d2b329211646638a078456084487944598b82106c6e2819314c638942a686c3169a4e4417b93770ed20f4c4e896c108b245c48b680b91c2611d4add46d9877a064c58a8a631c4a52ec71a851d2b7602e4306c2f313a1175e00a8e468b1f044c2a6858f252a101c40c458f822600542c786d90fc2180ca628b0d1aae364c098878507ca18346928d7f3346224c44a85d7127220b435487c9179606943808707016202ec7168e1f301214b437e8e0b09be1674a33460da98a364c6ab81311afe2254416860c8db317043018e470b362c546cc8d5b02620f1c36c8cc7140e34ac1f09335253e2254292851d0d52384c71a93730d8210ccb4b4a079ab604c42cd86032ef62b4406b8e35267e1474712862128ea27c447f84331c26206c36085372a02043236ccd5b078e04c436186d91a560f84212889530424e4236ccd5b078e04c42cd85c10c065dec56880d71c6a1474310947328ea23cc47a87530866231c41687ab26ae46742ea96071c2518361798bca8b1f044c00a8a070fc22964568819b0b8218742a68a57161a294c6c98d250b1e33041089949045657ac83281c50c1a1b0439f87371c1643d4c0e85211c3d18362e099490f4e4ddc1b38b0f0ed24ad4c55860d2325163e5298a570266066c2e0861d0a9a1b0c59e860d292665249c885890ed24ad48ec86d90b1d29663f08b890b82323c5868cc11c5a364c69280e10422652411595eb14b23fb2647cb89161a38b46c98d252aa2387c6478cc385ee5d8a647c0e10e0e0f9436193772d82382cb1c997097130bcc3f0840b2ef606840998159161a294c6c989d129160f9405c81391f4e0c149244a078b82180c5038b8915a2391c2cd8c8f1b322c547128d2b198e148c108862111fe652440d822b14f643d42989844991f166c0ac85c10c061b0c58a8e250a46188447f881b2b96019c0c3953d02424bf47094b89940e391c5c4977b01ae2c547128b8da67e38d25c4cb151c4a38d46958b8381c24cfa503ca07297614b425395ff1c8e2e0c1158d99162a34ac66383e1042243cc83290f5038a14948e09844970704cc5348a6d167b05642e086c3169a5684587c4a70a5a57fca8585090e2a1644b3d4a0782b217043018a0701ae391c2cd8b151c6a147431088ff103604340858067016202e40c389d102421bf4a3a843309be14dc70989f105ee331a52cc1c520c9281e50385c10c3a391c52c8d99162a331c71a8d2b01c2084473b972d1fd929662cd8603162a38d4695851d01c2188447f881b0216290605c94c2940f04cc0ac861d0c065dec07780eb05e629042cd81a1162a29a471a851d140e57443104a4181ae06842e08b0f14b238bc66e802101722d3409c8cc32492019c04180392dbe39840838e0d1ef65d1440a859d0a363e34459823726c926c671287e11c3d1fee3f097851981000ecfa8003078e078a089c11320de00543fd89b114822ecc59e928520de16e45b3c78d0f521eb43a9869d14f22e1c5c099c516752cf68378b872be2)))) (q (q (ReplayFast.packedGroup 6 0x55ec8f6894f01ae0f1c0c693571056231c8f6969f315a3604a3790bb1b0e470c6bd4377862215341bb8d2f0f1a057440c9921043e58ec20f437787d641bc3c291a302a635345628bb3107222e441d818d0c2614fc6a3859d0a42565440e8c2f1aa611742e984a10a6646a2188c3111861087e9429921043d0c461e3813120de319c54b80bb1b0a2ecc63042ab866e044c11f820111ae1f841f594c505563f646ab42ab967a355a10fc5c1329205743c6837d06fe10145224201847e044c00a854d0402087c8378bb306ee0aac0ae92852af64dec3a9869d08a617241de97db024249248378bb3250a3e7cabd85c12c3e5aac35e878d26f60574ca48311083e1cecb3182f313a20f4c068966b13c10c461be83810622604c1a280572caa008417996e9006a1cec72c45c995be36acce28db088a7180c5578c9b196e32cc05d92a523a65dba155c015022608fc19b8201043e0ddc0c6906f1766180c2a6841d055608cc2e483bd0bf2114c3d38753297a242436c445387d6153435b845312122b4c6bd8521086a1cfc8c6490987d6063450197b922ad17e68378d8112122bfa2e4cd6915be36ac6d891a300e21484d06883c85570054089823f066e080410f8377031a41bc1558aaf1922326c65b83bd14050aae0c6906f1766180c9c887530b920ef42fc82ab0db32b4c6bd937123a64a922fccd8105570aaca6145c98c0635a46d58db1234649f49524377a0de2ecc1bb92852af64dec3a9869d182e319c54b99c518c10dde83786031ad6312c6338a9703260ef46da421f840208fc19b811306ee087c3f098231b7e17e4abd4377822600541008d6b083a075c83b421f8226235c19b4201847e587c19b85c10226080410f83770f1a05743d9830f250a4dec2e4837e86ef06348378bb30c061b641db976306e20ddc5698d7b1b02148405d91ef05e633c21bbc3eb031a41bc5d986030f0a468c0a98839107620f4354887d102e0ddc48480bb126a4c9453d82f31a1924d6659852123de0bcc6424909a34620ec43e81530f0a41bc29f8dfd196e167499280fd2b2a344422e8e170a661c8c1a6941086ef2bdc57f8a1306ed1b660c6906f1766180c1b8890915a635ec6c086d9192124261f5927086ef2bdc57f970f25490dc60c6906f17660bd417b89d105562b4c6bd8cf11b022b341b842ab831a468c431883924462bfa10fd06f1766180c2a68a9718ce318405d859d086a087c942957b26f6305c3a999f6843f41bc6338a97176631842908c4107ca087c60b8071116231b42998f23282a457210fc5c120de2ecc361939105ea0ddca5e82f701a23f0a100c23f0266587c2e08113002a24243c686bd02ba1ecc18796ab06fe087c36785ed0bde55ec15583b72ec63abc136826b256a089c010813904020d52155d61f2d56087c3d9815d0b821e34187837f0d9e55ec0eb82aa92130cdc08988d712121f84bb1818d1b261e146618cc126aa0bcc692490991ae221e3f083eb24e2364a19bc23f0226005444383371a72242449a906f17664a14abd937b0ea61a7452c8193158e281c1ee856d1a923234ce28d4e940f30cc63490bb18c50cde11f80150226221c2e08a3d140e41bc5d9833714660574942957b26f61d4c34e8a592fb604840c380671c263894c7d8b1494b332746d68db3338a2b82519d06f147a3664712987f16290cde8378bb3110e31346348a9918c6064c05d9371066e20c460c881714f5281e00a8113047e221c51e8a07146655ec6e285f98ea65f6c09085f8947b0ef46e24a33910e35ac938913a940f00540898c7a93db0e541cc837c921327b463d48878b821534484878d02ba221c5038617250a4decabd881932421adc202837f30e61b3a503c887126b242463d818d1c8e356c2cd83c725d624d2443c90902ba1e342e0961f0f660c3c1bf8887250a4dec2e4c6cf0bba1722443c90902ba1e34187837f2c3e5aac3d986bd0b82087c36785ed0bde221c1db9763076609b4b0e48878f66075cb6c8e8a843f05743c6830f06fe04cc35e85c10d862d3410f8221110e1eac910802128760d443b4827323b527b66cc969f1ab5242663d818d0c0624248378bb31b32389458a8e1310c602ec29089d123de0bcc69549c7831a324c6c18ad51afa1b6636c9370938b4b64b0e497d98860f8c17a8cf2921331ec2e08e471b320f8c8d1883923da1aa444999491212331c212976305e610845038d2a9213524c9c885950ea662d4443c1d7254d0cde8378c691766318c21a859d153214842e09949138e2714361939126ee1d4c95a94c718de14cca14423f866e221c484897d047e27b42dc906f17664a145b349ed866e221c484897d20d508fe0898337110e24244be80150a9a107411f906f176627b4a5e983308a527b61f58b81170e10d48ab497d87d6180c09587e132f265ecc5e94e91ad25494c114909910e0cdc00a8b9b32f23712443c015022631ec44388d720de2ecc51e48d78fc231d2443c113066e28ccc734337822600544f687e1002a044c44389ed0c060cdc3c689090b7241bc5d9936f32921eb43d485df0d3a1d4c51e818d07d653a44be8b8112f62e1c95290bb11ae23545ab8b8b23da4ad4299894f0e2a290606b850a947b2cbc6308c17323e319a484cc7507d6617c5ca4337802a044c44389ed070a153429f89090b7241bc5d9936f0bbe) (q (ReplayFast.packedGroup 6 0x80451e822306221d7c47d83d122762c549bd86c1308a1cfc292914c91f757bc89d475f862205641578459040228f41b084f11b8a356c1e8868585fa1d3489c44f18ed61d7a188c2230bfe0abc22c8201147a16cc1888b1522762e6cab299091b8a356c66381930ee10c4611182af08b2080458a8b9b1b8a55a46ad83110ed64e447128e6f198d088e15784591c8e0806100822302b21e24342801f09e1088e4f49263003e521c38f81a1044508069318201003e642c0d046858b661dac09e86851db91b1e22b87aa8d0b334caf64459855e000c7208003161211643428117017617fcbc88dbd03260f6469a4685b1c2363a10ac78d04290abe0018685055e0f1cca58d5b0ed61b1c0ac875f99a604f476e924908ae1e9a363d2951b321dac72385ff162a076c5cd8151091e384c2ae8e250176148c737925d198e019c3af86c7268e5b1cacf8f6a855f000c34288fb329624ac5198a1312f644ec98f8a09055d28ceca585b30a8a066c30e8a1302b244ec4f3957b26f61e3420397df1c4a1d843468a069427652c0ed92912275281e2a28a3f0c1627ae8ec98d891f7000c342994b13d624ac503897b0176148c47d80d7141234ac085881711324cd2504c0d715a22e3247dd94b14d2279c4bd8523140e18144af977b07ae34ac5c18e3513e2331c10893351126226c43c88fb267a1882503c605329616cc4bd80bb0a46281c06b8b9b02a24f64737925d091e23cc47a8cc700ce611446388b90d86568c8e48e34940f18144bd85233296257c1eb8b9b27124f624fbc531331127c62d99493272265242c887870ece195438a98aa93d7652c1b086850b6615140cd861d125617fc4bd89e714d23894afe8a3f0c1638d4484851d13d62e6c0ac94930b2e331c59289f701ae27c494d984493ef1474bbd8d2b01c208444f88ff10a6e61124f5c15124ba123c033984503c714dc0f149e1826a04eca45497bb2962c52495d94b1c8d24263c592d923b2475a342d94b0d0921ae1f48b548f071f0c89d8dbf10f6355a3afc59524c11d164498895127220b49a187c88db31f0c369d5f31c711a16af98e3a844716cc9ac8767044508062d993590ece080222cc0031c7110ae28481a08723112c2b14311947a60e43b58cd3272204842ae8b9b1c8e17fcc228dc52a5e331a111c01f290e16cc9ac87612556278c504897b2ad227da100c01f290e16cc9ac876114a64aaa0f1c6c12f4105360b2878d0445044e1e38d5a802b045c71c4003840200542dd92e90226000c188854d13c22c4463b8d271c42063406e955101765bfc71891ef107a14cc29088171c1e041c8e1846500ce5bea00ac00302260e4463b400386220804089800313c205342dd98f325d200520a6c11306221b643018dc108b20532001c3110402044c0f189e1000663cc00acb111c42349c29995511c61000e4f081e3062208040898015162238845cb8d272aa2000c7188d97080e4c7c06b842b076e0f1c917830f26224bfc66b8e0e885704ac05d8603034a361441788311c1e236440b880b2ee6041a0f1c19b0402182498289e1216e044c00a8b11172e10ac1db83c72ec6078c9178407061e4abcba585f8885704ac8dc8e0f14be4ba42c0857d0a72182430186651c621de48db8ce9094e1c6c21987bd2dba202c21584e08ccb01bc095845f0a362cfcb758433016202e426f83378dfa2742188c1130d0a0cdc36983110c260aac10086650b764ba4301853f187631dc5888dc11c421ed4cdc93711c6220ac29991ed112206dc250980e8da7044c19b86850556080433285bb25d200546e18c79162638941de83dd33724dc4719882b0a6647b431381b70bbe603a342c2010cca63cc2998113066e30ec2dd92e9002a180c29f8e49162237047108e3103261ed461c4665866e080408986850556074c484953f28ca19943698a7716fe2e1405d94d28d0b1a1433246d382620cdc08986030da60f7c42a46d395ba3d8c6d446858a9a0c9c0a283c70262278419b81131b822e5c1e883df13d61044822466593c20cdc0a6437788660dda0a6c1131b822e5c52e8a6102990e464ba8b96829b67d4a9083df0f6a064c1de9397105622041c886d312620e3c3a2882f11b224e430185a10aa61994309875f27ea24ac3c1886b0f926314342814d320d242608980151b862e64cbc8c78866f080448485bb25d265ac19b83c7022631dc5888e21031a42eccdc8e0f140e38c2484c337064e15340a283c7026227841008113172e2d0458889091c42000c05d8d97034a581498f882b105e38c406b88c725b65dc42bb92f492132c442058b970a7252ec97491b91c621614707851b284e01bc791904728865a8c1ea4337866e044c6ac890905e65d8a484c9e102260804cb58c7707d606342dd92e91c422c44c3f93713372365c4158e31061e10148f685330e464c6c48481b6866f27840898d59172e078c09597a92ece5d8c19b8cc5339a2c42503c7230e51278608980151c9124d62ce8513269d242606b850c903b18246dd46d987d20f7c67c45f9853236ea0f1c113172e078c6cb45c98a72137a2b6ca132c81114e30894a686ef128426d433793a202e4588431187be0fac62442ab831a064c62441e3b3ea078a11fc5bf2f15080600a930d02270054089823f066e0804155906f062206341f58377078e15b49ab87531056) (ReplayFast.packedGroup 6 0x178c0e382e1039101a60018141033201a4303821b029a0c248379411250a64242888533306a0cbc221886b0d1211fc22c8129084a215444b860525b633da23fccfb1b6255446dc44439b8a2e6c7128cc71ab6064c3028770865f2c5456f8a7915762bfc5628b050f6a1c1c8da43098c0e16e4837941125fe14cc18484c3065e110a184c607282214cc58a97b115be064c23f414da012181c2a285b90c3a41bc97f820106120534837821b0986159caf88b6516ba2e1c0c993712f9620ac5ab888126f1159e0a685b90402181c97f906f0ace0ef4c1a8db11b5636e43b58605017601bc2d58f4b086622c22b3c21b029a130c30394110a2216e410092ff20de159c0c997cb07a214bc43d81511a8e353403785ab32bd0cbe3b5832f27b9159e3098d691b6236ac6dc8785017616ac22f85c3288a1dac69b44c38c0e4bfc8378a3d1b8a2e6c6cc8e251c26064c0a8806f0b565f2c1e8995e829b16e4100860725fe086c804861d162a5ec456f8a7915ee064c1ef847f0f1a4a14208814d155e0e3c1e8938a88ff41bc57f86050c0e4bfc57b8a7908fe1dac91e939102421c44557438f8a8a536210dc60725fe41bc80485b90f12498c10d801f26b25fc43b0950486131e340b28411029a086c909914507061d84920832300125b9a0a6c78d02ca1044bef876b029a04fc91e4069800605040cc9791161236f40c980691a3e0f6c8378e1b0c0a36d2034cdbd17225e4403483d1028a355409483091b1e21ec9d78e4086135fcc2088e4107be4112034cdbd0326291c52197910b720c9c83793af1c36080472096f50c0a02ec9b88e2707be20ac41884a30a2e22044638a2908a6230426184c5071e1c0c38285670ade15042a186610c725dc43f780d9061201a4be642018a6603cca8a977c8333066430393050332181c10097cb0d0a41bca0892ff0a66110c3c68165263e479402f948901f1110e23f84430d1211641e383e50f0a184c0a881290e9a35fc44b874525b61c1c97c8e028e9b34648f88d0c8d1335346a9955119cd1a1630385b920de504497f85330d0a1e340b2931f250a086c8f280ef0aca11bc179864513a255b406886ff0fd11a1683797cb0c0e4bfcbf894110a66102c24587610ece1c5c23f82f32ec6274406883d50172176e7df87c71f6914be6978d812e160f1c294c12901764dfa23fc61314f22b4c5628b0515ee1e148f8445996922e1caa88b8a8887360467895511b0d0deec5491a4865f0dec3d3419984022c240cc81d132d6347c8378c7d1c3655447134199961241bc70d80bb172206646c79295250a32946aa8cbf065704a4ce64199972241bc70d81991766381a0ccc15103322c22100d94b04020744c7580d724620744584906f18fa4a1c70d8e291bfe627c7044201b2962e6c10093e70a2225ec303994b20de4bfc2998e250656384c3028d5b078e04a4188432ba7ce1dac91e99511e950c460379a0f0b5601bc51c8a371c32117c0b6939f103e208441285d50322063c463882d116a505c0d2847f0902036c05b865d08850abe7128e131c6a181405d806f0b5622c2100d94b1c81066603792f90a426834412414184021f84001820102821b642d985450f861874c118199055e0c441e8832f02b244ecab2937b1aae34943c686cf06560e040e2873721e211367ff82c922a50cbe18883d1055e16cc0ed91472aca0cac6ab4311855e64248a342afb0461f0c1b082af08360c441e88dbf1aae1d34956431186220aba0ccc1410006080436c85b30a8a18740cc8159065e11348a3878d08220df41c0957b253614a4900444d8f8623ea197c19930460d8419783d11b7e1a146ab432f86220666c1185b303b60abc7bc91470f1a05942088c1b2da2065c0cc85db2fbe03bca459227065e0f448418ef107be2b6c64c8b62865f16cc3b59320855f608c1b083e5161a0abc3b58b951b7e4e440c98cc100da4e3421285ab112a382c416855d08990abe3c18b94842b066c30e82148283080400187e10db216cc2a2819b0c3a0abc0ac8141161a14bc1978f791b2634943c68407263e0df42cb838100ba0c6418d92592422281cc8d8e1f0ece55448ec8e2d0a0203b42ac982a865f05042978d93047b2b440d085b30f1a0564203837d06320e042a2861d0b2e4c7c0cd8ad1239627849098083290505062d9819b0c3a0f9418894c5161a294c52b8d5708b234946bf8893112a225c44c886110f220b442988170ebe33041088365028238b4afe8e1f017629ec0d28e0b065e1b04344823c82831c1c0a0475f94ae294ca49939113f61e1c3d78a071c16387c29080bb2aa2042c71680d713e111661888a5714a62c34a62854503361874568977b1c5a035c4f08d7f1132205c99c8e1f147e182c92d89091c16524c28d94f919810c460ac84f0855f1f0c0ed92912276076c58686d90b661e141f28b9502a20abca628d5702520c446928d7f1126225c3a2887925b61c1c1b692f902da38b43fd8e0b00ce568a188c40b20ed0abe5ca8a5714a6076c9488b0d0b66151430e876b2722330403683112ec60abc692972d124e0844774887f011e209c2ae86c102da1e9409081a30b2a158c7b3959f2d8d0c465ca83e5271a10942d588931c1621e436089270f4a34942ca877a855f102cb6b80eb01de5e4c990422387b2109442a88930b8e4bc2100c2af08b2))) (q (ReplayFast.packedGroup 6 0x13e22b3c56707c600742b5813d090a17fc63b87d129f6349c9958d97234620f48f6881711e62c445a889012e0e383c05d925b1c4115ae00e80031b4d159e00e85670f861f422b3c01d1c92159c0cd83e3003a000c3dd840f288225ac4a499110b061c7c06b81a11c625a6c58892e5027a1db499f92cb1c41159e1f1801d000638dc5278a4d1c8a16d409e840f161653ec4b592e51a461c0438f876d1c564b2cc3b8e1c87c70f8c00e930c8987064c8069968875b190432883ac87c715bc2b383e324ae15ac261456f803a0f8cbac902c8acf27a41f1c01d07c6159c261848507c600742b389a718762c445cb8b5127124f822b3c2b91825122e00e8c3a87c7007424583e30985122e00e848b070a0ef40ed8ac3205a105cc6d90828987121400e8c77172e2c445a8832c891740b44a88dc087c7365c1f18c76890b00747214137827e04dca454443885e10c4b5a4223877a088a040da1331221e540ae84152fbe15142da96a92d6e04f40c39885010a483404041e38e561c9a0b4c01d078e3562089d153222a0b0c7ff40698f1211643b58761088500760018069003a078c0b493e702260dc639f937a82274f9c29985110c0e4bfc0e4906f02260dc4242818d09160f1c6a68d2f1aa64c2c6a3448b87d606342458a0313b9122e9ed8d80890b0fac0c681c915a62b141e393da86e3044c9f385110c0e4bfc0e4906f29962a5c633837118820f946308c1700e2674a1b8d06f0226319c9f38533152e0bd463695511851044e24587670ec24f9c29981a103920dc41e398350226278c2b343718b7215bc1b893e70c0e4bfc0e4906f031a130c24289c68adf0dc40c693e70a6607248379861022625f417a80fb084215bc2e1987f337236222e1d3db1b0515be55e8b0701c640021b8d3e70a66144430392ff039241bc2dc94cb06e22a5c2618c6918c631bcc788c2a8987007cd0044438f12007ca824371a7ce14cc288860725fe072483782f5043631a454c8c6318de306405d807114f65bac40981211172467cb4a416983c641bc2dc8e1b161202ec1b89565176631cc0c684431c0e130c2908168898732943d99790888706348378e1b26e220c440b8443197d0dc6639906f1c3618141b88b0920de386c6c78cbf234620f45d98817088729ec703421b803e32b20f1d06f0b7266c410d81e32aca110a0f1c21b03c666c48378e1b18e606346c796b11a3e1e1441c9355105a32fcbeb94c28437078c2dc936f0bc61784cd8821b098615bc2e18b931a420f9c31cc8372999170e2dc913c8adf0edc65297912cfe390452487690ec6159e955984c898716e4cd893591c81086ecd88c7283c716e4cd8906f043655940f1844398e60fac5d98b91197e381c0a793932ab9086e2dc936f0bc232b42f199b103c631cc6c8821b076e5d8cbc88d8f2f8209a48d187852fc60eca10dcd9124e2363a0f1c5b926de178465699b11c8106d6508818ba3b2062c32a401d80d2000c0eb801d0f1a06d40f184c30a8a16cc2218567043615bc95093d50276559494d808b1d1247e22b7c18d0b6617fc3f09245173655940898771198d086e0018069003a06d40f184c30b66110c10d4567836a078c26185b31066110e0eb920b24ae5d6438f83d1306a03ec2218fe1158a5a0c67344c383c606d458495f3022e148c05d8ca52416495cbac871f2ea6308c8f78c7283c706d43c681d71c7215142d98c750986391c0f18b9525424f54ab28e8902b66602261d4c503ae482c92b97590e3e0f4407d84431fc22b04b418ce48887495cab29740865f03747f041b5836a0cbcc84818d1612045c05d852323de57ccbac8d1e865f642463941b5b21238e200ec069000600740da84430bfe130c1e38ca513ca278c5628d2f234647b447989011a8e49143c4920b065e47a2261c1b5031a075c261920b0e421c7c07d90791fbd110e0da818d298a110c6ca93db2275110e90593690e420f5c22193db337e03746764443a7b62b3a0dac1b518ea16cc3f08c7b133627043c4920b26b20cbe22c9794836b329431c8c72803b01a40eb8003003a159c58481b518e638e43f0832e836b170c639401d803a15bc3e184430db216cc3b587e12f8206341f581b5107621f496d87c32ec60edcc118b0d172a364c3c292f906d2382c17d855d1c3e1c3409092c90bc2590a2b7c01d0ade5f04197876b24c62e6c6cc8e47162a169c1f185ff091e2674c2285230aba3892197c18d16123904bc88e39002a27d405d852302d347bc68f401d803a221c46b801d8ade18e434285ff003a366458a926b30fe0484c1c8e24803b1dac2d985452c3e1e24cf38459265e0cbc009801d02d228d438f948715e617841eb92c9024224cc93589628d0b498c72346399612170e2e1811730fe363a2e1c4f11b1515be6398c7b0ed616ccb0f878933ce116499789c1065d159e2e0876b027a334c76e8181293e1b1a278c3e324e1130e89d848587c64f6a23fc6e730b2177c9e592c888b316cc3b3984a83c70faca62955d10764b6c6ab812925665f740b68a650b56019c0f18e0a889f144ca0b4443843631d20e4c76b03910cbe9688a312f8d0c2609d844e85d30f5c959421b8fc231ea0e4d33109e1066695a9390829b0ba439741418e7e1e9a034c141000601a40cc814d090a0744c0f8c7d083661c40d099132bed05360ac81d123c6) (q (ReplayFast.packedGroup 6 0x358c688431f99e236046c398f11af5070e1f199b0837f66c432880030f365e942d792e9010204640d093bd0c0e185c2a2895714f22b4c57f8b0515ee2b7c09b85ad02a21dfc30286110946117c0c9838b1576048491e888308121d940e181c5037e4aac18f87b10f9a5cec9098eb31cea0b2474d431f8b5e4ba49de86072dce0024002923d0eca220c9f399b12f4a06844ab813715762bdc328879b010225b430b85452a0a17dc3c993ef046226ac1e982f70e7e2abc34f90f682334f9c28893bd2f4a16bc9748003003e122c0e88119096653ecc1a83d12f8e1e3c18f857109e614bc6189447189515c6c008a968967000c25985032f3a41e4297894f078e20f46a38d531a9a15be466844e8a5f000c279877f30fe468c0a98e17334e37f2281cc6d18c2319cc788c2889e731044ee8d8089672a5c5698aff160a2bdcbce90790efe054c22f85a925f6113a08cd3bd2f4a16bc97486070c2e151492b96a92eae1c642378005001e5cac08c84b289174ef4bd285af25d2181c001879b33620204328983507a2563424584f30a06109cbd38fa501762e1c6fe97c91b61140eb4a8a0f240e3e9481980bb1a9913ce2978b5c89172b4c562944715bd1026bd281a1277a16bc974860711065b9c200c00b0f950f8e30393bd0b5e4ba49f397a5034204dc3218019001607a48a297a72e561cf4179949113a10cbe3ef8002815b35a48d18c4a8103151430b86070102066c3dd85f7081e02b4200958d005d02060cd87bb263e140c2044003800600740408e3c81df054c96f91a281d71e3cbe3408181d6007404093e70a6648c407781d10a7230ec1978c76871766d49614137882e1c84ac2813712b504d605d8605026a1092075c38b07c6020491893e701d6007429c85331c42365c07781d10ade054c72487c51c6103be00e80eb1b2e0e2c04093e70a72388405d85330c0e4bfc7078e31172e03bc0a88f0f25f1100630385450c2e17dc05683b5036a0ec21f1c401003a0204a7d93e70a2216bc1f18d2716fa31dc0c691ef01764ba4710440181020074a7d840116fa2ae404093e70a22181c00e94d115fa479c9de85c4880302041f1c607337a0aae90d99b0836b0d0c1a2923c832f1db4bcf40ef80de146c08740eb8006007471e85c3010216bc3038401055603bc313851125fe00740cb841107c60684bac8b111c4202ec52f80eb245e2e5c9a48e0e81df020400e84010556065c2089759003a388400e8b11010216bc30392ff2462181405d8e4909e637045cb8e0f03261ed41ef976f0b5601bc41588b108a610cc7328e550abe55e467540eba63e03bc075819b0822059430385450c2e0c3cc4687650eda06d20cbc41107c606840b2860703a2619c8f981972626591429d964b29150f8e07987230a6655f2155c401003a5d64155856f07c60f1cbb197a9245d0f8e04085af0c0e189c299832f803a1a12155c0810b5e181c313853325fe1004bac923103a60074155848b07c61a242b888590db237ec70a86c7065d1b66200801d33724dc47008831102e29ec17a8cba8ae302042d786070c4e14cc97f84012eb2007457e8b13160618143da8571105606a4363c12131924e9a344cc65137626f454a8c7918be31ac30293710c261ed4251882b106228a444888c711821c1438185410a86113c8cc994c826b225444d882d118651540d2411f826a047a1f1c3e315b91a165888e21337238c2200c003003a100471e464190722324a3444018802170ecde80808803007469385c3003a19042008c3a8c8319042e18081003a19443428e228ca30594328468582ca020430385af003a189c97f85110a661a14328801d1c6663c4708468582ca2c4c328c795082a4954d0985f52d9a073a320c5c3003a3884724801d18ee020430385af2f4a4ef43138e310a2266e42e2c01d152a2bd4581818d08be038c32484a32de5170e00e8d27071600747108081003a5544279c6070b5e189c2998e3087c73584624432fa92e037c28d845f107220f441688cd25861714279422385c254320b4c7072f2d020600e8e43003a000cb4d8169010200746e04081803a610c19783e3003a020432684170342088c52f958484470cbc1f18081027a007c999408183260ef41f1832f02b216d400e822307162d440408e2126e220c440b8cce8103007404082230716365c81683bd0bfe496c707890111fe227499a438b803a2c42111c01d01020f8c090813d1ab2088c6cb4081803a0f8c19798432eb20202197c169003a370419783e30b8604f400e8169065e3574c218c3b18ee365c588815330fe2d44710899d24b60e2a2e1c01d02d2075cc218c3b07a2007cc2186412f8e67bc839432f803a05a461d81d707c616d42a2931307a2170c3ca96a9003e5d6c8168c770fa62c44c7b832e8c83356417e8d968b870074a584571a3da114c2b8928a82d300740b492570fa115ae38a826d1a29121630c87972ff9100692b8e4882d305a400e92d682d300743e88169090a10022b3c4ab24b6111429b81353171100600e8400890b0074bb280d7090a159c4b58b110e3e4cfc7184567a9f60074bb2856b0ace0f8c710819b081e1eec0ac861d0b6a151430597a30a020dec2cb96d51d3200bc14b83d482d353ec2b7801d30a606342b3816927b6365a2b7c01d18ed13e622e84f8889f128c22744f98e02) (ReplayFast.packedGroup 6 0x9ac00182af077a5d8cc2b95f12f4a36e4070843b1ad249542f085c888775e946dc80e10006517c2e688251b56205c2db8190855f09ac30197a5034210ec3aa81650f2a1054b8e925532fe5f7c38087190bc21ec42f885f50f6e4bfc0e7920d06ea1894332819309c204ac9cb82af128220ac2198e031452063c6fe44e183422d245c5872b17020f6cb6e851b0bae13848b7877185522742332cb651b7236ac09586652f591d566788d6916ba19261ed969c88775e94301980d16922d945c583db032603842128bdd1a6a224c4e880b10176231c21d426b810251044b592570b061c043aa8649076e5d8c211992d04d625ac38094410b06103c5be898912925e9497489cd24361cac00280532bba188c095923f1dca412c0828f608eab33c4bd292e91b0e61dc6c0464992d61c04a20858316fa252419780812f4a4ba4324872b025635444b783cd139a577481c472b96922e2cc3b8b868c93339c6a998771a9917e60408b65082e54e4bac93330b0635a42f092e902a24bfcbae89d683235e949748db9032236c22e4d2ff05ee24dc6d5443b970e46e440e8b810942654a185d7a525d231b4633819181c24ce20c7d6dd09b5014663d85c9147a01445cd85bb03a263ccc7592e928ca14cc06b8e251c262d1c71a40518b9228f40cd84232ec60ef41db832f003a48bc1e3812b00a2101c1879311255e5d2c97f85f91c26585c7124051878e04ac0018a6b14ce39ac2cf853f065e3664aaa936d02a2552c3aa89d7103e10cc43c836d06d2192471288230876172c0c7819111c20c2c02888708c9329a430491b9236e384ccd78e348b93000c1e386030b3e17245cd85bb03a263cc97494650a6638947098e35017621bc21a81210e5622c22e4c3c70c0604ac2e48dc503264e14157894100ce01b42198e13198e14ec9f645c9878e17246cc832f003a48bc203931f061e035c32487831c4919261e385c91b3204ac05d8cd7034a192441788310b6e4b6c40b81490ee21b146634783ae524ba22e4c0030256167c0a8954b1aa2275c4108433105a069405880bb1c4a1bf42e4477181764ce408581071c6a14442908067251a384a3a8c1210e57019cb2043c781022c24040801d132e16ec1e3818d25d2390470d97a50176389ccdc80df0a2e6812297c4a114810f1e040801d132e534470d8c731c82074462398f32f4a519468f85110ea2389a197c081065e14bc0018b090fbe020400e832f0a5e265c2dd83c725d23904ba68e1a865f0cbc3954745b04e4c12395c01d01021d1439587c5064e1dcc1e3878303a21dc41e8908e8f8b0c9caa347838e8a2a5a3b8cb7d16291d7e0a297088e9b495c58a474580061f7c3a2872b00060f1c1938081003a1dcc3a683d10ebe1d748aa475f864e1d341e880811c3631cc040801d064e1dcc1e381d1211e3904bd28c4731e651947138d1d0a221d46c788e068e9b0f1c001874d311602ec7128b7d18cd1d360408c7301022df47204745a9a21cae00183c7010200744cb859f0c0604c43ae887710ea0bec0f68327028a1dcc6874649a4ae384a2b7c64901c615bc41e4727a8b65a52388ccdb1ccd109e2d786072af203342138a0e8e1b01bc0388b328e17145c6644705831a289a2fec5fd326d1b66ac9957e8d8f1e34b31442dab5e10b2344c6592cb1149e01485268883197422042af8c060aba342c51731610eb621783ac805f1eec0174647868e4f122e2c0271209170e25f89f28ae31ef43a845538c06202a297d78d00050c262da830889e714c45a544b38fc6000a00ec79b0039122e38c87130e3e068432a40b5804a02d2225c64731c5044611c811088131e2ca1543efab26649a1f1c5ad12e10e2e32f9618863f0b0c8d342af8b42154a0e1c0671e8d04fe1ee91b0810348c400187df010204fc0e88c7b031a2c542d793e725d2070c28885331c4a108c71a80bb01be55020e1c081027e074463d8b150b5e4f9c97485331c4a66e471a41bf81465e9a09fc0030fbe04fc0408dc5032628f45cd86070b5e2c549f392e925fe14cc7128e13055e181421994531281065e92d83510ab904fe00187df3362070c04086070b5e000c58a813f2aaa36640a893e725d24bfc2998e251c260abc71a955b08661844c7488210abe1744416993e827f020458a8a6d038606fc30385af263e0c443b68883032e3d2c09f8e252b3e10cc22580bb1c260abca21806f0a4214cc76b41c3800602040e143118336181c2d786170a8a0c3c0b28407325e04643de97c283871f7c5cd41bfb37a0204303854d00061e6c91787df27ce4bfc1e38b9b162a389428885331c2604a43028310831714ec24c413589d60b24385411983161e5c1f740818c0e16bc97497a5277a068408c896d010207442b0813d0eda1d94b4a98c92dce10cc9d3800b00124aac09a8325037e070c1db8354838714bc6368c671896653430280bb0326231441a81aa837f2a5c5698adf2f6265ca09ad247109d020608c93e70a224ef4bd285af25d2000c3cd99b1010219440df81c3063e0f8c30284090b5a04d4090838b1b5636e4c788cfa826b0464001879b2f4a16bc97499b10102194430393bd12da48f4b7381350eca00241db832506a910265c58b8131e22d2209ac0030b5e4ba4bd293bd037e0464cd881c327ce1444328831f07c6181c20483d702690f8e5c38e171bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c31c8c7486cb0b3c000801d06175cbc3e842cf80061f8c1b283bd002a05ac000801d0fa240d46c98a5333ea265c1b48d57061604dc167436987b200540a880030b5a4bca1b2c0030002007418587e3065f1f44a7d8dbe8617000c000801d0fc640b417b80150002364c0a880030efe0f842d68cc104220db443f882730762c32181c3e106d1005625980030fbe00520fdd12922e20aec881415583fe1aec33e401583f600040aa98230616005400081d7060605547238dbf07ba13c46c9841320ed0c2e181815500020634692843b01ba66fa181c001002a31d20aac15500020074a7d87d082ab0554661830282ab0054000815500060c0ca628e471a4a330463a932b031a637c6c9430380020c2c1818d928617000492b8e468607000400a82cf89e231d200ac4b3002a07ee0008b0c802b055400a82cf02c207ec181841702b226bc11293e92eb617d4ae9430386060c2c05c83c90002364c71c8dbf07b2180c565430b800219340d08a53026d0c0e3dd933283f70054167816101720f2413f80010006007420b861d07aa007c7d287d50b0609ac0fd42fd83363b22167c60d002b12cc00a42178da2013434382bf0427085cbf38708802b058400a815504260bf42bd8001059e09fc15783d307921e5420a827f02b21f542fa81cf1f4a03443bb94b329de16045a642fd82c2084c00a81550af6103c3dd827f0faa160c000976502b22d34a59840f0f761f543c7819b322209fc4b598a10e66122c0ff888a859f02e4586421382c2005400f827f04264954157c001161a0f24000801d205a364c6df83d90326130c2e38bdc84d7034430595b08427007c0cd840f07aa62841d841fb8ee65e048aa4015896600540b08155082a26bc0ac89d1342649542fa81cf03f30bdc4e7410d800e04320c8d74f2ac2525200ac19102aa00046c9821313a2000400e9823205a36fc58683e1032610944498895112e21e441686a9117a214c9b881fb0006000470f83e10efe041c0c98a5514a20c9c108933d06ca0c0c15780150c0604bcbb780b30fe22114135879d0eb607e2135c6030efe09aa157c5b5027a496c9658e0b0ea65532109c21313a109aeaa685510f3e197451742138002345c00e902d1aae36fc1f082fd084a224c43c8365042207ee17b8cc0832327440008d930002058420787bb2eca1f5ca2080d70e021c7c2c1859106f60644b6a896f1a4a095c4e68b0d1c5a0f8402982cf10ce1fe4cb889651c15064674c802f076e095c69283e110ca10920b0c001003a4c32083c213020d055600080030fc62e52083c15506d903be30186051c3502b6a0a99d52c81000600187df0001020629d84948003000407797b115be02b40408b152eb2041a056c00101de5ec455d8081087602b458a818d0b760f1cbd292e920f22c1457f81b7094638fc2b7883d0f622bdc46692ff0bba0584bab84f912f1058656f8107b2e62b4a040c0ad01020f1c001859f0c0600042dd8b15152e5e94974815903a22c1498298f315fe51942f1851109462bdcbdc81c701ae505c49a88c900ce1aa4bfa9640815b02b408380ef00020f1c53c97592fc1041e0778001078e29e456f8abb2f621922077c001162a53ec0018001020e058458a818d078e180c2cf832f158a2aec99583e715a61dfc8d180ef26aa20e48f682fb155e1aa4449996903f627420b0c10700022c545be8a96820f00041e3810712ea29e2083c001078e02043a680ad2f4a068453c8957152e2b4c0a889d7081e51044c4843325ca160c2c892e924365ee431194e0815b000458a4051af06484a000c3c700a225d4083800129f606c4bd2975902c20ef4af880ad1b7216ec41e80df25d2205c99c8db082c30584bd2818d0322037ccdf41919b7265cc6c3400180a20f1c4ba8b9b0b764ba471280bb031a180c0008a3d1b8a0f7469a400180a20f1c4ba8b9b0b764ba471280bb065e356c083818d0c060644bd4830f080a0574b78976301a20df4cdc8e351a6a1c8c0008fb0832301441e381070c063664431860c820f01441e38107055e180c4ba97a520f2063421d81b7107a205c18585bb04d60ef40c8985688770f74c16430b969257c41f3826a855f180c92b82af2f3a0634bd29079036e20e441689ef29850abebce818d03625e9407d9079036e20f440b82af0b764ba41858cbd267232da185d79d031a41e40db883d102e20ec43e800306164ce4688986d1b010c2e68c986d1b0d0abe0e98fde84d7063469a99bf0176035c83c80dd304a3442083c051078e25d40c681b1010234ac5cd96ff01ba16ec41e92e9102e389405d933923de041c71a85110a42019c70984652df6470a086c4ab291d01461e3860300a2043413594fb2eb2626c6258c411c0a064c1ec85bb25d236d4633426b988e53ec2fc8c472eb211a499985830bc24ba497f826b16ba5c2c9c2426b83260ef430199f507b234d405d8b86821b0434614826b1882495cc4d8c4b03260abc2dd92e906165f4463342af8c062cbc0e9812b28ca2504630426b98525e9463680e101f609ac2dd92e918ce145c281853b200509ae0018b2f03a61734a328c60821b180c13582af0b7605640e8930531e6178c304851127ae071c1eb80d7021a10941de98571b620644bd29465102236e46af8daa821b225444c882d102e042c08680bb00ce36c4bf29640855f) (q (ReplayFast.packedGroup 6 0x222176c86705da25f457f4a6194c24c9c52f8237097a4352530d187097a3eea4d9c863136625f64be8a5f0202404c11b8fe894bf3df411b8fba94bb0094b484a59a05a1e6c3f34a578cb2197c86a4a5593f6461a529d17f21a208ec7974a51a0ae419c11b9088949f13dc18390570f721e6c52641f58cbe1e6c19381f5256929368448ef120ce1a0c4f742bd9dbe0af47894a499dfa3ccc523c2851e25291685590a1057a3fa2482c90521e1290e4b79180947f28fc85e4a4198fe321c3f08c82947f453c11d8f1c947b462489482c3202528e62f385ed2a12594cb2a8057011605742489788946f13dc29882ee9467448c866828522e5241611b90bc811b00e41228057011a652227dc9d509f6241488249bb93760bba4fcc2ef11e323c44ddc30706c925ee4bd918113763ef227dc9d509f608e48c384bf1f75244e88a8fa522a2244c8a548fd8f12521c3d393770d3627e2136c8fd045208ac136884f0c7657524eec0a7138113de4ee84f6945f40547ab82911fd128a68669173144f0a447da4a138fa6213cc3d4a11a37661ec3eb4a0f860e0c4a504d84d2ca126764ce91048827104c16d9367045d255e4ab910493f7434c142912893bb277411b82391df904468c5918721aa44ac79991050cbe04424f9d079185127c67f482851fe927be32f823b27fe17124f4cf1304c63b7a4f2cf131e6a0b0c76f49e39a1234943f08d2a93c30afc78449dda1a63cc411a9102910b151444249d5a2f23cb411c90fe86cb0d9483348f193aa23c488382bb225927568919175057e43f24e3d52d0c365c743ec85832e5914c6b6f853131652706b2f9a13330523c616382c121d11bae36586eb11e2198c86949bd886a1b4a4ddc4bb22f526c686b82c91fd126767c7829121410ade15b8e58933746044c6d0d105223ee24becf8f02023fba4bdd775097a12e47db485da4861a44b2a90151e66012c275810310b925d68808f0902063fba177c2ef220e43a41618fee92e7460c89382c3057e4044921910085df25cc17782bf202d25ce89682c91fe925c68678285224925be893828521a1258e8c182c92021255e850828521d115962d7856492672ebc4998bc292a34504607494195da2c4449bc7df162924ce1088bd48fd3025407f87e88fe312fc3f8492bb08a382a48fcbc1178a1f845de417f964601bc5fc417b82fe05ec2cb4905897e3e3a47dc76124bd238ea9f894d25d1235e5f78c0f0fc6303245ecc0f18221f7c5f7427784fe09da44ec1d909d1226e4fd87a690672bb44198b0c91331874cba489593ce295a443d407039d218e4318aec85db03eca2082ec91075a1473c414d8dc21a540a6487f80723a72433c9b11bb51ee64338ca884271a1c109422191c61604ae4421d8f761ee496895770442087420c4079804a01e2209c4132e3921ee2c085830d36538a173c0a705cd19360e8864c90ef2fbc30ccc0d0fc2304227dced11e6612fc79642eb8c320bac27d83a3314921d63d685810d3521c6045808f0b82056a435c5b90f59085e7fa9017042e3fba433c43f198921967608eb70a9e39fa431cb110fc62c32333c53b0fa110fe3f18cc08067199c019843f301653f2430c6632c12263242cc47913a90b9e17397aa818b025c14580c490ab0b64370883690a7547cc3248458cce00cc11a804d08ee623cb13483785325442413c25300a60b5c4e6980901161cfca1b481384a61a44169965490174c4426e4803855a03423fdc675054e438a3f7c0950fdd1fe614a96888fdf04043f747f1805a200c21f40c1820a12ec06047ef88ea12ec32e80c08fd3196425f990c8f9b2a04545870715211f1653f8b1700de2ea23cfca89175601c45f947979aea34141088ca68f0736546fa83fd1ae91d6e20b872112b51d562a78a74819f09fc067474d8e3e25ca3a2c7452da62f841f28bd08e8b2f645f883f117a519962f185e1082e19922ebc5d70e571cac1ed83e917c11cae5dd83df17891996a0d87d48c9b05643a2464b95b201cc54f4649956e01cc54d46398c72596c06e80e315cd18e65498c5301c23082312c6251516038c540462581ba037c5df45f9980210d45fc45d9952202f460045d7977a2f641fa8bf08b930fdc1f58da28b8f00c484e4503800218146ed43778a7e154c1bb85d889f316ec0ac939c89e3000454980bb18a113a6018908a89c33e9485e828322290c4e845831320ad130e7d290bd05224542259c5b902ca306c10a443b8c7e192a1e4d9b91bbd0f1e69e84351a750e5e00080b9017e2b921b4d0d71f7e0a0c89641bf8a8a06fa197c0dd123d0c2e576886f1ba10b3ecdc8de4855f66e46f14269872e0e6c1be416182c22a840398ae282c301bc0368c9e803b09a44e6401581625072001c0e1089d0006167976309660b3c0018001002a05ac0d881d513a200741578d9302c20c2c92b975907a65cc469242af89e2000e259800118ea00540b58001003a0abc001880d0bea49543e84003859e0abc4e883c900061f8c00a816b000200740b08369082e1f8c19783d31b260f640ed9082855f00540b58001003a0abc4f487d0855f0f1c16789d100061f8c15743c7802a05ac000801d134e1f421dec79709d10c0e3bf815106050da64a88c7486cb423415f906c859f12cc16783652eb205821b2c2cf002a05ac000801d06ca0ef40b0902d13d2) (ReplayFast.packedGroup 6 0x26368a989bb2291258e129824f04660bd417b873f0e6e27443bc898d21961b2c09a8a2f12c601344dd8a0f1451258e77e82911da11de6ac986c50d865794068902d0fa25bbc3e985910ef2295c3bb896280ab01548fb49c380725c524ddc6cb0f8e0b1c10947a180f63ffa244c7a10f46122443849b384fe032a4adcaed00e23742489c1db1de124260828862912b178c8d04079809a01e2441d0e32cd6214e33c87a6904f3bc47b68105210d13ee2d985bd24090bb62f0944e818705dc5a740198032030c42982ed052a274417c82d505ae0b644ad8af303ae218c68988d685db0bb4246cbaf08af00046544401800235da176c9bb10a6030c00c845705da1cdc16c871f09ee26cc64542ed8186214c176845711ae0004431801909be28ec0f487410cda1f2c16a902d0802209c2468649304a295a200c40113c22a64d098797042213ec29281f71ad9115e51d81e92cda2a72176c853018600644dd82ed10c6235c0008ddb0176244c4bd8f8f08ae297a176ca3b03d21e24b3683ef19160b6438f8a6105d9214e061801910ee0004429829513a22bb417c80b905aa0b647df92331f69214ead989bb2b66277c00c80c32b6621dc0008aed146e291442982f313c6137c3e8889503d21d0435b86c11256293441395fb286e023c4e188830c16072443889093051293654c85251be529162f1949c946f21dc43380bb1f1e2b5452f49df8e6e2a724ddc73f1539244e54c9327122608d486a84bd1ef9244e79984bd1da1214e4e882f905aa0b5c18981db03f7075c0ac81ce8187006415b81e510a60bcc06195b3190a1ee40fd87390e3e28ec5d780011542329c6518b830a3a328484384df03b624ec56241fb8186214c1798c8513762b02061c85305e6006415b80c303f600e4029808b146e244ca79886311ae000447887390e3e03ec8a689af13bd28de0618019056e07ec01c972300a6022c2df885305e607944f188950fa221dc36080010f5a4dec5768591057a1ce424a867b081245344efd0f109f70844c0c879683f7030c42982f300320adc0f28a3713be1cdc39c87130e321c7c51d8a4509f62b149e881fb10c529165e180011a0a2ad468089e10a3a3c8c11c917e93bf28dc061885300320adc47882f303ca277c816966d11f928de061885305e600644f1887700022bb415e87370e7207ee0fd89e089f7137c27d49e19f1e3c240829100857b23c44f141fb857a0c1c54d823903f50af684482391de1030e42982f300320adc06182bd14ce244e30d803903ca277c816966d0f1253cc3d6857d10e10af642982f314ce278a061c2f304fe0adc0f280c313be278c8168bc32cda00046828ab511fa1ce438f88431a0214748bf823912e9030e17787370e72429415e91051f1e43a44ba8f092202196401280970d9a12f406142bd84720af2429c01910a52266360892a90a70be415c82b723fe244a327c1d71ed110060eb889886cb0be416a8ac08033006414c80a1019600d4a8e885505f20b545668ac080330064152803f2e2e52cc52d811193a20be4b08875b03ae13a2066c0d1096a0c14a5984f714920104429401980321cdc06683650f1204441b394328223044400c80cd0e6e1ce4389871f0e320d943c4840106ce076a200c4f7190a1e243cd8a3b05f209fc327991313c21e942e0840120ad278695a8a4f26d1193e3cd8a4d148910060ed8a4c86cb2a743dc40cd80321cdc066411180321cdc39080cd953a56ca00cc4010222006439f80cd15e62a7464282ef1d960d92066c9e3146e56ca00cc4010222564c3a086ad0d6e1b044f0920b2cda521c00c800b0bc217c406684db21b207240ed83650ca6193cb4649e18e821b044f188772b6624ac17780012dbe2bb403889e088030444111c9f92059044617995e505722744088873f0446564c36098d313a2290ca2588772b6624ac0008aed00e2149428d8a49142e378401a83050db1044606887410a6e133c4b899a90221088e17989d101a21cfcac98a430fa2088c52b86b915c252cc170840095c31d6c56fc1d7111d088e11187790b2254e256dc6952b9e2b6c1164add85be0b6c5794adb801e495c8d94ad99e263ccc1458ed095ab2b3439f845712f52b4e01a9702959f44548a8828521792a6654c8f2e9133419c778823520ad0afe8809127057e460a02dc89900b52b368788f1d046a42f2565c05d13992b1e92b822a958b19ec023820d05ee083a561c9e3141240b2560d5b315e61ee255ec4a72c1d2ae674f8e971d6e3ae455bc47900652a7e9bb995495373c4c15d8f2a94cb29ac5324a5790c6295c292851b1c59295e54d8dc90a3a3732453ca5512e2295c23c9865114e2444352868122a5278678989e11e6923f60f288fc90a729544ab897114ae1a0c23c8852953b24148a74a9b9c1e1f8c7054a99a1a208d48804a6fa1ae0a148964915a2fa43fc164900e90873cbc76881011dbd19264b1910084c72cc43248a6e83bb245448b8857108627a413190ab225208ec0ee42639532171486b82631fd12a668c48263202527a64f48f34948f0174aba411194aa255c523811108f23cca523c781148e3bf24b8c97122f529b65358a6c952b1d8c2454a6da2f2299623d8f2c89f7275424c84fb1bfa29ac532917e94d711d423b8f3094cf57d48784a659e4608e4880497d88c61cdc51f4089a536))) (q (ReplayFast.packedGroup 6 0x6401382b704860be4046912b23161b444e88019004e0adc08a91871f7a025c15c82db05ba193c07395d9202a06c4799891d009603fc0728924822b3ef412192430e6e1cfc80a918b2302040408a827f05e6217208ac73f048627448ff897b09be0e5c544408d822a006401382b70486023416f9661139e1cdc39c8a0f063e218a08ac0190a62023204ec73912f6137c24c8dfc811b023408a809d0032009c15b824305e60984b2f8263063f4dec0ed907484c70bcc00c8027056e090c3e88777138d098600c81e70886091408989e3290e67841304245822640b2046c115013a006401382b704860bcc3a0831f00ae21fc01c808b011a0914b2985bf02ba121c34b837504c50c7e08a82f304fe027400c8027056e090c7988ed1063e597c226937b12251136226902c863f3cd44f489e510be28a43fb8bc301761a220f1c499141e25ec26f8af0822b2744013811481cf090c0f380572222438c31d86792caa1e9c20987d0813b009c15b80190d22490c221809d05e6078c12280e683c700649218443004e079c39f81dd941e1ff2073c0192486110c04e802713ca0bcc39f88431451027601382b70cde0064921824303ce2744b4591ff2cd60b6c0f184d10e7e25ec26f8a0f15f62c043f08ae4804f027417b802680c7076c845402780c6027489582a521aa09fc00c82f301ce1cdc34a84630e72273c8c3822d1e66460480a80490b8a009c11d847b02065992073c2f3054a435413f8ebb1d7a00648c580e7230e1d0434081111e6654245698123acaa594c0ae849124b1044611d89ef0f361ee2073c73f10ba460204ec6ef0032027434a82df045a090c073409d80c6077400c81230486025404e81108247461c06884b513a21d048c587e50a6e25c409182f90466091c4538f32824744ac36882b905ea0b6c5698a3302463cca0eec01903ce490c39f87370886405437991811e66040c3fe40cb863e3cba031c01903ba0b7c23186950e02198c39c806324220274523824305ee032c282871f13a2010427f89fb14ca1de63e899311255018e00c806304861de2031c1dd0e72006416f84630d2a198c115822d05f2018cbaf82a5157a14c4404905303ae42247f09057210e040c31c823b000229fa404c8770fa200049bd99310ddb05845ba453188c63c72226cf13089a3cd218fcedf1e263cc44f48f351fb60c7a0eec66300321d040ee82330486091c17b89d101a21f9452484b5114d077633187410032077416e809d0a62270404a867f947e56ca226c2c10899077633187410032202415282f303ba5424b29803514724dec131d7570fa1077613f84430e8200640f388ed03ba07d4baf84b5099e14dc13088612312435c8be823b10b1098613199dd205907d600c89c703ce08a4116975734260dbc322801f03ae28fc1ab908920ae07d43dc41dd84fe23b4130975f096a133c29b867f10c24624896917d0cb21b340ee86ec90c31b2c48a82c3202621847f44915a15644a4430c23b10c119fe5148a41123e01c40008cfe84c309fc476822d0cfe2424130918921ae27bc11d879b2c99098613f891520263fa411d8260922b0b0cbb64909947e2902476cf131e6227a479a89e50d9a217c34088ed0e121f0c4f148098cc61d0400c89d101a21f9417c84b50a6e0ae416d8ad3022227ec537897114662924365812382466192088d71702211bbe00299aa8cc7006412486910dde274433182f32ca9198e37789d10cc6006492187371ffe0064921844303ce1cfc17987fd020625cc4f1966d20591ff643198d31065198e39b8a5b1dfa198c78986cd0dde274400c8249248627a442f87f70dda12d4baf82f32c9d1bbe52d80190e6e1bcc3778a488de7490c39b844304921a440f38ad32caa1b0435c82db03c61f42377ca5b0032490c4f8873f12de040c53784eb04fe1cfc92186ef00020344c0e8a8a8ddf09fc92180d12a162b9a319c6ef0c661bca164c2c90d96084a14ec0a1053a5472274c0bb31150d9e3e9985926010b1e924859506cd0b1623c999130c9006600c90f0819b449caf08fb8812b0a94a8e4019a2a2006417a82f7058a033411980952d1213a412682c7009a26343bbc30720e90b1eb448f3515860b1c226c9e11e5502560668019012a08cc3bb824d089a1ce478e8a0f229e19647d28a5d2299113600c82c505ee0bd42268ac28eef0bdc274c9df13a10b16162915089a33b441458f12858b006406682f713a204567d2828b2229033600c82f713a20bd404a823301a212d4066967d0dca215405091df0e825474020803509a214b43bb8ac3058a045479942c5922a26c455c82c5156e404a162c2c5059245d475f83a2822b26ec7988edf059219640278a58819b006417b89d1012a13a408a80cc89d3006417b89d105ea13a40ed8a6713c66184816477985ee039e56789d0812b1de400c809504a6093c17a82f70e7e27444ce8957014220dc3bb9067249a50a4a4181da812b00643bc82530e7e1b0c4ba886280eb03fc04a81db03ae05ac0d880e700e91de600c87790ffa3ef41298f330e7e1b0c48491808ef30064a61827f00320bd439f87370ef11ff64b1801881cf039c40487fc94532ad40008a80941f283c7dc80ff2021283e08281031ead27861838ef093bf42f41488fa489ff09fc52184ff14dd26ee52488551e6913fe17284ff0eed) (q (ReplayFast.packedGroup 6 0x4ddc24a4255804e0b7c22182db03ce006412a82ad05ea0bbc3e884132b4a1be4b4942ef8032095417a8a4b0e7a048c01382db05be2b045298add05de136424c8a6d12550bbe00c880304ab009c16f82d305b6048c00c873d05ea0bcc01189d110c62b7455582ef23fe1264576892b14da09548f542ef80460274ae18213011a0da411d847b0f8e3fa457c84eb237e2c1a117c05726f61704ca4822e85cf0394b5342cb937a24aa073c0e71bad0b1632286fe8587435c7f482c321550afe25a84d9058a0af68be900f05864492141cff505063fa2109c2131da10a7e000861881cf039c28f85151b910a66014844084db16042c8941284c71e0c62b4261a2fe0956797847922ed08a60479723044f16f401d849484273c4c1418efc804f009c107c733003107d604793c30b7a022602c8494805710bc218842a804f022400c802b01aa19d401340d5ac1a110c36d81e92602569442780d4804f009c01580192c1a110c14d80890db607a439e82f50dca2b0c5048a130a1619242c1859126025d8452b4027803200ac14d802706c9022600c873d2b2600acb0680890ff60a7c33a81230db607a40fa82f5106e05d401180072a86083c96c8875033107d600c873d0056583404487fb1496088a044c0190e7a564c015960d03ea1bf437c86db03d2084c17a87d1106e05d496c800f000e524c0448223804620ca109c0272b6507d600c802b0db60a6c37f81e381ca1f420eec0a1260d048e39d80188057048c015801903ba1cec39e959311f907760ee82f513f2278a0eec02b00321fec153873b23fe1cf424c892b2b6627545358f2308f245fa0bdcf5f1f6e153c7e0414d8a0e0e9423594e28247048c015814d00321cf415386752b26079417c82e12b4a1f420a6c0190056053439e87fb0046218a0a6ca4b02470bd4111411191ae000450f40e79b9a144c6f0402b80321cf4ac9873b0056048c08880e700560bd415e412381ce00ac17a88f12059039e00c873d2b261cec01582f505de40b408880e6822b076c0e341118f12095407287ad2c6e21ea073c2ef13c5039633897f6813b434c7dd828322510236866912305063ed203ac4d310050186cc98f6c805700ac0008027175d012615682f88057006439e873b009200ac15f8c8b18fd00ae015804900320be437d86fd00c2329c55080638a463282030c0190e7a564c39d82bd14a223c418389db0f95012601582e1004e2b02015c2ef0056009c642402b85de006439d873d00923fbc80b8fe92022404c343865f046e00ac0008aaf175a1f843f1851d0c6a599c351402b994e00ac550404980321cf439d82ef004e01245578061220e462486b804f0cbe10fc3f3406185de018488090d1224e45fc02786d10cbe1f9c3ef821280c313ac0308cb92a1a46fc65a8521195d018627587e10fc6149431a8921121e1fb43189633220501261778ca7154200ac88090d1224e45fc027865f0fce1f748c186d1042500ae291851d1942542c651402780321cec54e4023941e210a00cc0230032009c48c82f713a200ac42a88052d1256fc98f80488057454400c802304921d0417b89d1004e2464169802b159614b406889de80570064013802305ee00ac124874113a224644ef8019004e0b4c01182f71a52091c124967d0fca034498f853703ae24aca028ef08057008c17b89d10032009c48c82d30056284c34b8231001e1bbc13a896b0093075c189402b80460bdc013801905a6274448c802b04621bbc4ef402b804e0064169802305ee274448c86450d2e20dc3e8949303b60c4a011c0230032009c48c82d300c621544be869508c62b6c0a689cf0e723ef41168f3309ce4054b07804900c200ac2f98075038d018e011918b0032009c48c90d51d763af416982f904fe0a6404691870e821a040888f33013a015cb2a92530d321a5c0159a1302ca04543678007092209f4047817b252100ae0eb908a80470064013891905a6008c4be8adb2b65008e03180270532006448c82d3011a008c033802b13ba19fa015c0670056009c14c808d04fe006448c82d308860394c34800f03e9039603380270532023400c89190cfd00ae0138299011a006448c82d304da19fa011c02700c60a64046801905a6027401182e72422277432298a52522039c0ed402380c6009c14c808d04fe006448c82d3004659547688efd1e6a00ac42387f70dd5008e03180270532023404e827f0032246416986450d32089c07280230116021c08a952d12f1008e0038023007600dc13e931f03ae415c8468f6d210a1b2c25f8335206d045604380e7a6f61f42072c44300c6009c14c808d04fe006448c82d303ea19fa015c02700c60a640468019123228fc015409d8032009c48c82d32cbe594c114826d1ca63cd47288edf00c25cb448482cb1e5640ac0ed85c1147e5932046c019004e0b4c0f3924310261cfcb27967308860014007801130d21b640ee8f2f1e6a3b7c42184eb0f9a00045734063804e006416982f8804f02348958019004e0adc1218115230e0274179806308c6273cb3087391e664604507847b10c6078c3c684fb0f59018e04e82f3011a006401382b72256045475d8ebd04861d040728f3304c2597c131937b00c5039602b887f0072048c045409d811a006401382b7225604548c3824323fe039423187391e66460423d809c81cb) (ReplayFast.packedGroup 6 0x4a3c25b87b5032614fc2908c5b077a66e446193711bca24fc41585330f9247b444887010a5e06da274c453099609542dd8155076e0f3466880d117de0e5c6ed8ded1ba24a3c29084b718b666e40c68a031b0a37946bb81210a662acc9d344b782aa63cc32682450a66035c03384b689572fbc6ed8ded09d2350a229c4cb04aa05541db8bef1bb64bfc29d85df31e6316ccdc818d1bca4dc48e196db1056035c68491ed328109562658b75099609540aa83b71bf22fbc2818da31bb61ed40c980bb26e220ac417883125b6236440b845304464f9c29d83110aa9114e5f781930a7e04ac2a9892f08a6052421985550c6a32a42db86c52d2d0c46037976884ab132c6fb84cb16ea132c0aa83b704aa2fbc6ed8d4301766584c45806f04464ef42aa4255899605541db8bef1bb602ec18886350a664f9c11185f3025612ac437806700da155412a8ca88623132c6fc861302aa376c5f780bb079a034451183b70a2e66e4318867f04464f9ca22853b0eda3744188845f00de397c6bb467f97de66e43188517017612ac095806d00de06946548555105e14ec36288d91f9a1e745ac46638f1a05741bf461588be16a430a81530efe64ac8e7465f8b52037c6704155a9a20552327c00116e919264cb8c068c6f303c0008df68c6b300c0008de48c63316c0008ba28c33265c60445f3917a00041bb45c98a36037c80d8f5905163fda10ec21d10f50c7e6b5831e8b8b3794a2c8c5a8aab4cb46e84155a0de0552298d5a90f8e4fda28ac151250111360c6814f089914160a883d933c50ad622f806f0a362cfa0aac1552f4a0ad2228caed1bca37442e68d76856b11440aa8609237254fc29c92e903a64f9c2c1944108d237dc11181d307a62fbc5ba8aed1b4637946e88d090326184407082b50b9a1ec427fd2551aed11460aa97a502aa46e4a9f92e903a6160ca20846907b70edc15f41f9b426414c0fc89ae857f00045ef8bf716422a3c6018bc300de146c1ed80e124c905562658df902aa088438d90b70c2e1824ae4857d0a5618b40e9858123c203c407995db0dba33a426582bf0f7a287c25391b730065b742289817055252ca15fc4cb0a724f9c15f822282ab132c6fc84cb2a7e074c5f789410a724f9c111853f034246e45ba8df71bca3744095877d0a3666bc0a88d7702aa5bb43b98145209d12465ba8aed1ba235dc037849089a3054423144cb8002254225bcded1ba2379449a8dda89572dd45f7812b15da36140d284631ba220bc0a8853b0b6e4b6c46c8d770292154c203830f195210cc98d9810857f14e430482bf16e912460a880b908c5121e05d8d9c88d74d04a0c44638b4204acb5981a482df1684095816e889b1684cce812b2d65110e05c8d66888331540008ba0887f2b5c0008a82885f2a4c0008a7c8857313c0008b9e857b2b8c0008a86856b0edc29f860302560af40d482b5105620bc44888d9094253dc2a943f787ee0fd46104413982a32ac64a431f863e58fc6bc43bd877a37e21fecc5b07fa35da1dec5c918b50c7e502831e874b5bb43af437796ea0cd462d41cbad12072a1bacdd1032e376a1b2c193076e04841a181a90c6e20ac68491ed28d6282c6bb4335829e0634301812b25824bd218fcab1186d0b1609595bd25e90af615e932285871dfc9df42c186860df2122c1d10489031e25580c7103905560b28bef0c0604ac2d68a1f0c1214e430b83b7057e066c20383cd061e334457680b9034a20bc96d88d9029215542a98ca90ea610cc1de8ec513b227acb6e8154857f2fbc301812b0c260edc1e98da30dfa1ed40c981a9057b20bc41a88d906ed098630099d684ab16dcad142498326368a113c2271d9d091e77784b720f909162dd9476845f00045904227abc63c42111c99717d1083e70885211c45048e5f38a850a2e2f92089c0311de50126024806d00e22dfa024caf500e629da013caad1671008e55191bf154d006600c80270046017492182dd0226091c23196552ca61a6439e80490246684c3e8412385ba03eccc180a90a0d044e01380232486044c091820f147e1ee2107c0270046048cc4a801905ba597c39e87330226490c33f9487342617c4aff80fa82470064399873d0226008cb06802705ba017417b89d1041e1f44816886302465cccd0982310c761a6411141238426570c0828122841f0bdc4e8802700321cf439981130046583492180e526ee2a7c111820f125601841838af284471cf439982dd148e132ca1486fe841f084c12a809c82470da44138f97060e0b040464113804e008c16e8019054e203a065ca6d04c1008e01380190246008c02b824708c65954b29964f0d320be439e829b048a01269bd808f044e021a011c1230032044c39e80230196218a011c0490045032e0138019041e048c089873b0e7a1e6c0658023045e0a8452582ad147e32144f282bf2d2608b408ac63b0589032e39d873d155e2aec17c827f05360a9c0658a3d04760b0a089c1230032083c08a873d205a218c01182a1022504561078443004e09240f3801901ca088ca439861243a17d410e85850229088e00c873d004e09249bb820f0246278c3bc82230542274c4f28a3d08f20af2111c0190e7a088a12ac47b2b8508be8098f31020645fa091c02705be079c12a82470886015c20980190e7a1f44091822f011e021c2de803b05df)))) (q (q (ReplayFast.packedGroup 6 0x300c54790791786065428b83f3258e234c80c421f803a14ecbd281b7096e05541e694fb01a206c407d8c03151e274483c8517017a3d620dbc1b7174600744c483d328ca099c10f8bee84cf0074bd28c470c9a091402980f905ee3e7a10fc01d13125194bd283b704ce199415f41b7858606dc00e85b91322263c9d241b7803a0b0c2dc81b7043e074419f801d31aa16e41db97a50d8206849d2895d128a264c4c3850513150cfe2dc94e700390c6e07085172e725062185c1f900390b0e0db801d076e2e8c6078bdf03a22fbc59082670bc2181c92a8c0917aa14fc1ec97a5266618d41ed8611084a224c44b887907c64b6c161845d2832337c4994267803a12dc1db8bef134a2684bd292ff04ce0afc09b8c0884cf2c845f78a8f2f4a4bfc31a82bf17ee1d6c03780d71269087e4c18981274906de0aa83cd01a20f3400e863113a262844b5802f06821ccc445417f91b6175464041618be61f140388b1a8233000469f99b9185900760bf8001003a37e2035c53b31e5007600e817f090e06dc1e88155076e1a64035811902c213e41b893e682c3087c22941198a9a087c27c406b876e055434c800103a666c463e806b088202461e48b0880d70edc0aa86991156024200ec48707a206dc00e98f30c9a4c140e8996b0a7614cc303858e803b121c00e817f02aa0edc33f86990122055434c83d504fe00041db811927ce109c38885110a6601ac576800116ea02ec30980010b5601bc72581610f0a054413399611a7d099e98182ce82c301bc05d80011a5a04a4b75406b8232000415e8b691a76372405d8129034a5114cb0882f10621d4c036887311820cfc035994c823300046a08b6f1612372c03785288123030c185401d836e05fc1ea83d10b7205541db878d080e4e6c259870f02ca5f7c00e869901220584303811882c300046a08b6f161229d42944091880e05943c697df0b721c3c9cd931f0002185c2a680c3028a402c04885550b2e14cc1008485241a189c36785e107060c6c133856b0e821adc32a4091811e39347408161086a2da200ec40702ca1e3498f819b0b72185c97f853b0d8217742f086070f4a02449dd9789003a0ed418d9527196218f4179872f0e81121e0bf8697090e124c0aa83b70d3213e627c818d00022bb45018d7689f3000462d4493836e124c27c44d1800218c41fe985a88a700042208b091c36114c6b944878d2e05540bf8503000206dc2dc97cb0cfe121c5b4896712d22dbc5398b6b086a167405d852109a21b0c9c887530ed21eb4a638b6d0a661022268cb6916d629cc2908b6f0b3a10d40478b3500e222c45b685331dae528c7a04487af9600046f6815509a21d4c21fcb5911be20d40958001076e24c40d28193072e33441e68487087d13460aa83b7272200040b0812b0d3250c400082bd1ada02ec268430b80020c2a34cc0011bb51a5e0db85b90f1a1eb43d4834506a21a5c0ae93a728160dfc12580571402272a34bc1b70d2e1a62351c00133fe316a34cc1d327f61e342dc94c88d2f06dc3c685b90f520d143c6816506fa10442dc87ad0c2e4a146db85dd275105ce03989272a1e05ca130c59d04c1042e06f93f71022042a2fcc59d00e20982085c0bd021505fe6088a8f02fe12dc0db85b902aa2fbc590869717460fac34c8c030a6622ac9f3862717ee3024bdd85df0a421a8c1e88bdf0bf22f5420e878502a64634b808591201517e6abd815d0bf20d44c9e46a38d32300c4558bf70a4214cc0aa93e72f760fac3518bcd22b245741c999d528fe5802351c3cd01a2274405e8fc51f960e4ccea94bd28fe0d6a34cc3eb0b72145c06f8531102222ac5fb845f29f250e45d781532aca2f5234bd8f30c9a4c1429d853301ae181c27c8bf7180630241e8893532d6019cc514493b1e6091424991428d2b148428b8bf48d1316ac41497d482ff2a3c0b584b7036e16e40aa83b70d120f441e997cb02fe2fa45f8853f0b42184c4558be30a4201bc21a85f917a61d143c28151168a2f9c63e85330d22074c100841a8d233ceca0a918c8bf31e343d687a90d3a1d4cc7d417f8d2205ac5f088ab17f205fc2fc850517ad17e660585f902d616e43c692852016023c7904691981205ac2d088ab17ee14840378691180614cc9c68bd5250a023c791469197ee01bc49a80e10d211a263448bee823311648a2876102311a263448c108233101c2a285b90336185c0b28119073a0bcc10a468982d612dc0db868903a62e8ca328c7d17ee53d46014689896e06dc34483d5179a1a543038c09285e19fc5fb46958b720edc31392ff0a2214cc5fb8c030b5601bc251845f0d2a4e342128bd511264c7c46393f08d2b0fa4348c2f317851a261db929511562f545fb815107ca678a259c78d0b724eb43d687a9073a1afca9398730c0e12ca33fc8ab036d17ce0b5806d0f8915563c685972426017c1c18a3508de18eca9344f98c9a13e4122805306a24e44b2b449386a2124c3d340c38a9a000409580c2836f06dc4a0452f828a1dcc0b844e98b5a5f7225bc15517fd06de0db84cb1bed06de26581b71bf112ae0be98c8859f02ec41588bb034a5e64ca642559c3634f460e8c50836f132c12a8155076e06dc9f3923103a22fbc6ed8c5b0a660b3a229c18d140506de3be8613099609540aa83b708a612ac2748bef01de376c6d18ded1ba2) (q (ReplayFast.packedGroup 6 0x521a0d2c1a50f1206a40da86c327224a6c90e87630ed24714245884f290e27fc10e41b5834a1e24a20895883530e144ac41a5836a0bdc66841978326254a083c18d0fea254cbda81211bda60e46ed40b38f3604640018df30fc61e6c5f785ff034a27441e68da30376342400180b30c62041c0cb8d7703ae2bb43598365261e37420cbcda31a1251ac41d887d30da5922083c1bb0f3634240d289d1079a368c059863117de16941db8b75066a186457685fd0d660dd2059c79b034a274405981f91aed02ce10f81590f362fbc0d289d1079a368c0c985ff037634241db8aed032e37b45318ddb21ba27445768bef0326298c6ed86fd07da1dfc2ff8a1d143e288451185a511e623d447b8879105a22cc0d481ab025e049405880b305ee32a4108810706da1fac2bb89170c66086c6e8895b0a4a5dda10dc53703ee137c31a844701c214743e5901b038a425a0cbcbef0bfe16940cb890128f60dd20cbc13d17de0f346d181930bfe0edc47a88f7105a22cc0d593710162376c2d2860b032e3744292821b1bca1bf4c0b421f8f362fbc0d289d1079a368c0c985ff00060edc5ba8aed03b665fc6bb8151091e06fc6e88619032e376c9b891cd316d06ce0d98df283771e6c0dd421b8b6a182c92d855f1ba210cc22f9814837f4bd495f8952837718340dac1a50c6d06ce0008c0c834b069408cc00102310696001827f07a606946f98bef0bfe1694bb28aed01ae02e44b5871f0c6a147444441a598b609fc1e981a5265635dc0a98aed17de000c6f9818d0bfe0edc05c81ab105620b48f688f50366535c51580d70c6a33bc6e841a598b62dd4576814f17de000c6f9818d0bfe0edc05c81ab105620b48f688f5281a535cc5b80d70c6a60946ed4155ab6e51c42ca8a128233000c46b40e382a21dfccd740bf827a02fa068c5b1072102fe30597ae812323fc40d9934803b1784b65400381a2007400180bf2f4a00041db8cd101c606d40aa82c3023202449f381bf055e1ce4905411982325e9400081a5055e4da410d83d70c7206349ab9267129d0696bd2800118b2314c217920b04361c04c3b8c2082ab000c07181b5003a034400080bf19a25e940aa83b7034a06ec04893bd037e0f44bd2800124ae53ec31c825515ce2b8c5648ab50b52117c22781530efe087a12ac18d000266e49b88d711a025c4c41541bfa77a5e940008c53085e10ac16788c7089e0bcc31c41bb803e5e940008dd515ca31440dd80df031a4f9c9de85111b8e5b2c30a87951add069600180e3036a00740688155076e15340dd811902624cec46f8835183a13c40d241bb800209520dac01d16fa0f42071c00301a2000400e83b70586181413381b53362038c3248b6f08823504174936881c703440da99b104ce0b0c001801d2f4a00041db81bf0b724da410d83d707a2495c9ac87530d462cac08c8b6d16b62d0c0c6815301c6618c0dd41bf800231645b996ed33fd06d613382c301a2000400e8003003e055430b82ab16e606d432485af0c0e4ef40df8dcf15d61c4497b42ab803a000cca583d084cf0344000801d000605543cd826704460aac1e8426781a2000c3cd81b58a9a030c00083a4800703440008003143e0cfa001c637076e0074068800306860b0a001c0d1000202fc668800304ce18c2001c2c3003a5e940d080d100020edc1628223277a66c40da896716da2da45398137059e2d0c4638002836b007406897a5277a06d495b81a1000218d450f8aed08a204dc0708d08858b03440008b75058618c40688001017e33441e6830b01a200046d181931aee0b145764267b1e614ec13341ad82d6153429740bf817e669208cd7a50002046455f40bf84fe0f4c05f80d1058600741db81ad07922df41a18370855f00041578aea879303440008967067e2dca0d6c0bf01a2000400e815502d60aac0d68649142a0cfa0d6c01d29f602fc16197a501a200041db812b06820dc40c699ff035a1d4c415945d23da378c4d48d0686e3034400089ad067e31621a0d94b0c6d02fe13f80bf07a502460488440817f0344161801d076e0d0c05f40918002024205fc0bf003a0344000834086875e94000863533722bb21a0c63116fa2dd205fc27f017e0f4a162c151104502fe0b5879b05860344000801d02aa0edc1558223017e495c0008d7702a20b12155c60705550cfe00e97a5034251b2161c0d1000205546ed41b7836e374215fd25717a9034606883d1151e03441ea801d24ae05541db97a529f62ffc15f8ba317de2ee431a851727ee4e0a15fc01d29f65e940689441081e0decb6a8297005d087e1fc92fa836f2bb42e28b74832310d42ce845f03210346068821f28ca0074bd281b705864a8c1a082be85870344a32801d2f4a0b0c0db421fa5620072068c1b7003a5e9419f80d1043e12dc5ef8c0317862fdc5f781950add0d062f085dd0b760074bd286170f2a0574bab96a924261c64237837f00b20d0ca41433f81a2636a161cc03151e2fdca2c8b20857f0b0c5f740d1843e0074bd281a1036e06c40aa87bb079a53ec0e980d101f616ec15f98d5290e4e94398873503d225144c989990b92261215fc1b7003a5e94a7d862524ae087c25b82bf0587303c6018a8f17ee197c5ea42bf97da2a145e98be317ce1a5430a421fa5fe178400e853b2f4a06dc25b821f31b606c407d801d17be) (ReplayFast.packedGroup 6 0x3ddcad9975f278601b477b43fd8c3e1d4c9c88d771cde56ca1efc61f00022dd457683f30bfe0f7caf9876b27221574ad9892b0a4a4f246bb43df87e6187c17b82f307be278a1fbc06f12024df447b43f38bfe187cc84929d0da624ac095852500de2404a3988f70ea622cc96d84830f4d0fb60008dec87b71e2409592fd25360abe0008dd0832f00340cb96ad07b5065e30f87d10c3e0f6c00085ff252a193c1f6877b1aee0abcad9819715d90fb694a85a70c3e00044f18df91aee0fb4af9876b272256ccba38aec87db00046bb81511bf21e142d385ff0c3e183c29f812b07be1b0c9c893770ea651cc5ac92e70a22235403388e132aa11cc6e843df800235dc0a88df92b66672449343db80023344006861f00320f0e00083c31b450056354882d32ae00542a941cb8e5a072cc964155b14205521eac5b50955064628981908217145c08540c188ee03021e9c6b511350b3e21882ce847b1af411e43d18d0228321e7c00d21650f3600689aa805700acac043c9801a48aa1d6c6070ac90e96000872a87231efc2b54377801a5cd21bac00d28490dc63c388fa86cb0034957435f801a63b21aec00d06b90d66006835886b700341af4357801a0d5a1aac00d06a90d4600683d4868b00341e84343801a0f3a19fc00d29090cd60068ea286170034c7743098a2e472210ac16504290be631e847e85d30034a1f42cf8612159a162c3ad026d0b0611c956a85571e2c9ae42a98516229212fc78b0895095600694fe83770034ba841ab801a5b220d0c58d0a0103ce07981a12915041e3df94da816f147c571400d800600340d940138e0e4d8a006c00d002602466fc80011821004e3f08107001a000c1db8091002602dc1e689d10fa22fbc62d818d0bfe1ecc6bb9197107220b40d581a581722bb205bd8db002702441db8013079a27445f78d0918b617fc0c68aed017254d4ca140138122041c307800d00062fbc6848da318b60ef420f85ff0f6a064c3e881c9002637b46bb853f0b361e140a9919701fa4d344a1883908ba13b428888ad0c6a12848d44091820e00340018091016e0f340cd813315a25dec20589d117de2bb431a80d7017214743e88a2302b2287ca468139037649245a98dec816f636c048c255020e056405b83cd13a22fbc2ff8aed05f2524c9c883510f5e49246e880670a4a024448040b79b46069408385c1001a0edc193924b13a22fbc6848d770836064c1fa8aed039265246f682f70456298c6548ddb04221bf4885829705520a8c8758f912146097c05b41a5834a041e3f08106832f39bc9e48ddb0a3a52ec6f24107801a000c3e88b75020e35dc0a88bef076e065c1fe8c5b09a267e46f68121307213e46ed419797de17fc0838d7716ea065c00182ab1b46102c3bd82af19522bb44af93c901e6147431a42af8b2a40a2155c2ab032f041c6848b7517de169c0068003032e368c1e689d10fa22dd46bb8151076e2bb405c974719521b0c9c887530ed637b421f849108c614dc0338a9e832f041c6848d7716ea169c1c283d315da5d1cb244107801a000c3e88197076e1e345118a1f16ea2fbc1608c5b055e368c1e6830f080a274498d9729020e20b447a93e10a224a74b0e94290587374428c8634855f514415742c1832e4a54c6d4197832e09563ee8636832f09544e883cd16ea1e340068197055f64246f641979b462fbc1db96af032e1d4c416892311ea61149f0852515d909561db82af16ea34245f78c5b031a041c1ff8254855f09fc94a83d285570e14c6d41a582b20692009c15d0f1a0b040094267800621da12ad267273109269b087a70d6e10220ddc1590ed604f476e9249037600eca4640b7816e40da10ec461094906a61ef83f6834b55ec9bd878d06a20d14924837f14025562059c76929d5006e49d878900364e4436197c70ed248743e587cf0439004e0ae940b068a4ec2006c1a90f12000c00980b30b826184006936125360d4436f40b3802606a40598001076e06941e994fb309a495c38f8ba317862f540dcc1b90c690696059800100262c841e68bdf17464ae48f6889307ba0edc212401b8d86006a009c1a904921e240d28012849306a4124994b07a509260598001079a2f7c00180b303b600045908a8f049265fc5ea424983521e240598001076e141494d8bf683530464059c0b3000606a42e098610f124d8494d835100261b7c006c00b001a24ea009c789253661842e08159145a061c49d80130016022a10dc2f319a106fe2cd9646836b07ac0f4802f13f906961a89360822f07a4a8d849e816706940598003076e06fc08b8df1142e28645b8942d3212086c3a981b51bd107e63ca942d26625b8a08bc1bf0f2a069405983b7022e07e492b929b3212086c5ec8b5f192a31146cf82491b3507e692b8da0822f06fc3ca80b3076e0e141e982551bee288c5f7975904ce07e494d99090ea6045a12ac79516e62c64bac81f925362d0c5958b690d6629ca08bc2552d5e045c9f04267b21263d208bd7c5022d095647988f523da20b40cb84412e1a340a124c0730899086e10d89ae843f15142d986ce8437684c4e79052837f000c6f98b7503521e241db8d7717de05449318ded06ee06fca208248837707ac0f2835a835302cc6fb401b8f2a4e4494d91c5243a5d643b187690036122c0d441b598ae67fc5f541a9843a))) (q (ReplayFast.packedGroup 6 0x4f405f876d325a376c66a80d1139a628429180bb05ee19b4acf853d00a61ee47e68f2304723e4a08fc01502b2187c0848107081e5d9492b94fb288225ac2c1878f0e3e0dec08f92c5064200bc4e68053030d047e083810912d61c7c380861f021e5d9406b925729f6000404185ff001a64b4b4d902d04ae62842cd82f70f7235dc6f282110a3a0b344348620821f020c30f88628213026c0008da281070424000810f32962894041410f813604240008da513fe27f400a861f12760f7a084c7c3020f000450f80838c3e1f4400080831bf102c6a6e87af2721020e4f3861f01620f7c00a85c102b218740008aed01065dec56880d71bca041c2a2810907e60b3c99f8866821302c40008aed0106187c1ef8d43125628ac47988f5118e20b408741078002187c1ef801515a2379428e8d432be604c4a78841b11e9020e0008aed13ce187c00a85c102b2047c04186d30212041c49541098c3e02c41ef89e7033657f443385230176151400a81590c3a28ac47f881b14f656cc361939107a64ddc1b8876723b2195438a84ad315617dc06b8559327a0422041c0010162350c4f380150b82056430f8131024a24ac36084f301065a5c2a58433277651d496c8523088e219a092c61f13ce149497e947310ce1d4c2968248823f000400a80b10c3e0f7c0928d7713c62bb44f385c102b218746f2812f0da6151408f83f3059e5544433411f8c3e0004495816911f228aa087c01515a200046f2977b01ae17fc6e896070baa59c410d41078d8227da078c5c102b2187498f878d080e047c07880ed0702008410f813b328902c60008df9002a1704ca489e7001a026c0ac80011b4604cc0cd80b108160bf40838139138a4ad4102835a8163000404d8da3252a35dc00a81330c3e069caf9800d0032279c21889e3025e3794041892b0a4a28ac47f881b026e0bdcad9895b14f6219c087852d0dfa02c209bca2b11fe206c292861f002a069caf9800d003205640008cd125525a3c1c495b2825f1474070870729e223cc463893909ea174c12f40838b821b04a9e808300fa008407684af27d504962e0879b02b21874213878d2af64dec20383810cd6206410f824b140261cc92491d90ab2085204dc09b070a187c1ef800d2c46006204dc61f070a0f7c10e809b0c3e00542ff8001027a072481a8637026e16948168863024a0abc92d8ddb0176148c0ad81bf1bc9049604d80150392187c000812f043a218c31b85a50a4a28ac47b88ff1166206c0928ddb14f60fda092c1c90249087600a809b0c3e0e141ef81a783921f4204dc61f070a026c1ef412f870a0d0c5bd80188137026c2d2879b0c3e064c2ff80011bda1f4429f8863025e0abc0d38ddb0176148ca3d88f3037e3794c3c815b0f624ccc81641bf99de035c44441a78c3e1f44006801916f617fc00081f70dfa14dc6f2851d0162056c179902c82b714740708888816302c40d184df086651d2097c09b0f36187c006801916f6218c0008ded0b4a064c2928a2b11ea23dc35488b3025e376c494892d2abe1ee40908376825f1e6c3e88125a66e0fda04dc4310c3e003400c8b7b002a056400086371446170404d86c1253a4a6c21599490f4e0bcc6bb87af1bf24ad44f18ca90f6a13cc6f282d1127a097a04dc0011bda064c1c2801502b218741578a2b11ea23dc41686a91166026c34c81bf2632557c09087530249026e30f800d00320abc51588f30bfe064c307853f000200540ac842b1bf21ed444888f5105a04bc47b88b30d5224e42928b7b096a1bf404d8d770f0a0fc43e4815b043a04840ce9475034e1d4c21980b127221e9c26f8ca90d3a14b4038830d1bc9087630f800d00320e1400a81590c3a492409280670ea62ed40d1947282b71c0406b84ef2a163792092d39102b5026e51588f7116614942cd80150b8200045108a1d14461e34abd937b2aca58743a9869d19521b24a398071024a068c5da8481061a026c10e443180022bb2167c5370c1611142ae82cf0ec2063a217c13d0ed63b74669920706b506fe00081bf032600540ac85c10d3224b49478dd10242606c29192490ea6019c9dc92bc82d337e46e88de502d23422215d6c31275109eb558a1a86ef1d4c1bb441f83d607941ab415b8b8249241ad83590072022c00883250a921e1c0ad440189122aa21f9c78b279900561f9861f03b6005421343f38c3e1f4420f80150856193c094861f000217fc57683f310424b6c41688f708024f6451598b713a2144428e892b10ce379436085bd238254f423282f7045110ae30f81db002a4a441ef442793120f7a20fc0150002350a20dc82d0c1a10061e5907a87fb16cc1b89949140d0fce2d380011a8654dc6bb43df80020d1400c961307b70f046d1425f8f0a0fecca74197ae5a08ac2a2825e802b065c30f81db07be65fc4c483db0002003400c85ff206a218c20096230c9e05446d1848f03260abc00a8997058a0fcc6ed8e6f07ef0bdc3dc43f38dfa15749ca87650eda17c49f7848b06cd00560a8800128be208ca3088211bb6144437e801487b70f7c1ed926307d90f6e006861f0032193cb1183df02560f6c34c86fd07e61d4c3b4876328e6122c28883ee87e7193c09580010bfe47a415783f715d90f7e30f87d10c3e00040ed8b7515da0fcc1ef8867316e02ec47a86a907fa2d64af9876b2722) (q (ReplayFast.packedGroup 6 0xdda1cdcb9d02322e9a14bd081052e41c218ed3d925ba0dc208ec00d0736047418e48098676409238ec7d30fa102de38e8523016d2016831905b1fba3b9c293905c90071dc4018829d0ee2141401884610732492a3fed11b22ce0a2c7d6411982320d123fad83f06fd1fb639d937a82330464000800310ee000415f4119823206e6000826682330464006801f00020edc1a289f5321606e45e147eb8db6183a282c00d0fd6350a034c0690a091fae000800d17991f965e380011a611a9632c868304721a923efc3c300311f2613d819b0b610f0e1e187c88fbb1b8413c46f18cc21bc23e7c53d11091f3633a820b066d1f2e14f8877002a37ca3e4c7bd17dd1efe2f885e1007e011c26e47bd87762f7a160c65d08f20b023dac6df325909fe13f958e88ff09fc23f43c984fe0f2221dc27f08751ece13f95c084af09fc12b425f84fe097a17bc2f713a11ec6c2389d08f5f558c4e8411f84fe047a08ac27f02291ea613f9456839709fc0e5415584fe05523c8c27f2531031e06389d08f0709fc441477d84fe28423bdc27f2bc91bbe13f86ee8ef309fcb49477784fe284a0eec27f03b91db613f96688ec309fcb3b475f84fe61023acc27f249909ae13f826a87230e444e8417584fe05d239ac81d13a11cc613f93b48e5f09fcab8472d84fe562a395c27f23a11c9613f951c833f09fc0cf430584fe0c12388c27f28951c3e13f991c8e0f09fccfe437586ea274237fc27f13291bf613f92288df709fc97146f784fe2cb2379c27f21c51bae13f93e485d309fc17446e584fe63f2371c27f2b8d1b7e13f98a08db309fc37146d784fe61ea364c27f31311afe13f86e48d7b09fcb8c46b584fe59aa357c27f2cf11aae13f95b88d4709fcadb469d84fe5a2234bc27f29651a5613f95b4835f09fc0d7467f84fe554a332c27f246d197e13f91fe8cab09fc8fd464984fe47d2319c27f1235189613f92088c3309fc8ee42b385662742153c2a713a10a8e15189d0854b0a944e842ad855a2742064c0c913a10a5614a89d085370a6c4e8420984fe0822105c27f0415081e13f820684eb09fc13a46158dee2742307c27f0dfd09ee13f827a84f309fc13c460b8df627421a8c27f06a117ce34286d68bab08ec89845d38a7a1eaa2e4cfd70f3a3f4a024ca71166601c45b040278092009a228c37909ca0d1c93a43cd88a242a21d3c11d074e0f3418e43df83de431a0b3c78d02ce0e0217bc3df05ed03c61ef80f08b8b0f7cad0413987be04e20fcc3df03f109261ef824880370f7c00d411787be045a1fec3df07f90b9e1ef82e6829b0f7c0a6405b87be016a1b3c3df06cd16d61ef95a48b630f7c443458f87be62722c6c3df138906661ef8198831f0f7c0c7406987be01a22b5c3df3319159e1ef961c8acb0f7cbfc455f87be5b722aec3df2e7915561ef92ee8a7b0f7c96c452f87be472a296c3df291914a61ef87ca8a3f0f7c3c8440987be1022282c3df268914061ef966c89f30f7c35744f387be46da278c3df1461059e1ef816689df0f7c91044ed87be1c92269c3df127513461ef93a4896f0f7c95a44b387be49da257c3df260112b61ef92d089570f7c8ec44a587be1952010c3df004112865368f2e893f0a4c8634493851e3c9c11a90f889233dec1478fae831315f42c58188890f121c8708281226d121e147828921610c4e4cd8313051e0a4c7c04485a29a454c8a590bd1e3a21148784483878a2fba240c28f05263dea23fd5e9056d11ce0d48d0b18b911be1e28ca888c7075c80f908106764152230d01f12fe4152198ce931d6a0cc475244539f660cc47d14451a2420cc4889444d854a47fa225c035253621c2223d0b5051a3e82189d0df051a3f3a166c2cd06251106820913f066645aa21fc031212d10c63ca81e703d610540b283828857287c00089a0884f1cf415b441b8bc255ca1fbc3df03d2546a1f9cbb70002338a1f8c28d21610f261e783c92e92082a1f3c4751e790f7e511800113490f4e19283588713134c970437786ee307c67e83eb19e90dde1bb83e72cb90ddeb168c4c86e30544a894343a8fe0d6a186c759242d02ce9c8984d01662a520e6c1db03990bf66eb800117f50bde0f488dc85e7443c11a8f48858730540008b9c8387070c79140e78586039a168c2891fc90b3e1678f5105263faa167c28f051a3d6a166c2cd051e0a347ba42cd9eca0a4c83042a19e3e1f1c39c8f28852f0cc482a425f8dca0e9c2bf4257814e1b948ee85f68497164c24a4061b3265714030417382a205ca10fc18d28c6557210ec76113b1086e301933b0262475210aca8d002a2c2a102c59f0eba04c4afc4163825216b40b141c98f0e1ea20dfc35b02360d5a0dac5810b2606220b4c5a12e8d058e9a991af2819056e2db96e08277037c30a4139a60250f209bc63f064104ce2d399b2825f0c844dc41258f1a087c1c0411f827a16d43b5842f023e51f42ca923a823f0d6c1ac83473315043e26d82a109b900460088cd8821304ac41c883b105a4b6c61f410791ee4b6c47a882d11e647b40c6812b029e5034c8c995681a3003490f40bfb2461aacaaf40158212041c207925729f651044b5878f0e3e0dec00a832101373a640178083852e0d4200ac107021225ac38f8083023e5b1404d8001036a103c3e5925729f61eec0cd81630c3e043cbb28015001a) (ReplayFast.packedGroup 6 0x66f44b086090a72000c30b82f50c4e46e42be9443291e095c2f883b1078614e400183288017238c0de81c50016001400380f905ea41bc4718961012a043c0de81c50016001c00280f9337a14e400182dd04b20c143928759008200cc1d881bb083500ce8dc8539096a000c1e1829b14921cec019429b91c6038c4b0829b0dd9096647181bd038a002c003800501f20b9416e906f12c2025408782b9337a182429c800304b21efc01c83b107860ca67d2914d020a3c7212cc005096a0adc0dd94e5008a13742f883b107861212110c7650ca9043e47181bd038a002c003800505ae03e2076c0010796350a005c53927ce238c07694bb0a72129caff80e30c1241bc00187b30016088439287590082043c0c784f30a920f0c98b874f0e920d7419483f30fca09648979123074a5bb2110c6090a724f1c39982208f67129c30485390d2e46e4a474597a3c2160497442af855e2fda27fc0e3053508be11789f28887023c07d86390dda3b6a071d2e92a7e16ec07181d2845f41e4b4040e3a5d2160c2348443045e038c000860925fe5e945fb86351786146c0709363335a1c040a89a1317a9110e07182b580022a3a117c0e325d216ec11740e381c641bc6fb40e381c62bb415a859720de4ba42dd853927ce265c30185830c124bfcbd2885d288237446f28da300de146c22142b595da165c83792e90b7614e49f380e3132e160c30492ff2f4a0cdc42e84691ba2379468482b501c210cc2e6841b09fd165e97485bb16e9038e97485bb16424ba42dd85830a724f9c30492ff2f4a41bc42e8a8504462f8c5f3846900de14fc28d80e3310e3c8a071d05301c62f4a2a8c06500410a6e83784ca812b0a6c5e6809520de14e42a893e70ee50a6e04a906f0a72000c9f3829a8aa3000c48389b9028a046cac8429b8ee6051400089972dda0a6a285c0011799025629c920f09420cdc063809509bd128690787b3035e137a202cacf080a42a4147911c880b0a0414490c680673cb47988f09094200cc77e43c7811e452c78e91550eaa40e2142c40506c905c67488ea11d760a1474b41699bba14846e940c384365dfc02d853302e231f42dc906f03a205140b4859108ca402c0618177078e41349478dda878f2bb4114cddb0a423742061c14517922afc6a08d3d1a760f1c0618521209905a6bbf821b02e231f40e881450a6650442ef85dd20de16e402d86cf2f4a000c30b94290e5a1424c5281c1038a08a42cb93110f1a1e1c19094c30012004441b84550a162afc6a08d4507e62d3c69681691911142e0bb903f207a3d749448ee082e3086cbbf805b0a6663cc0a282230ee6350c31b817116e910261478f888537410c48380c31791086e299821b0c12217210dc05b04365dfc6f6421b84360a6a1a1c4b70f4d0a6e204829b00b61b3c29997a50c6237dc5f78df91bb62bb468488ab017603741ff937b1ba21084290901924723f1210dc54d081216ec14d805b0d9e5e942cf863117de37e46ed8aed1a12140c0c680bb0436650c6a18839107a20b435488172632048428585510ea60d0ca018dd0868716ec1a196968a1710ccb4b928e8813102402d81d30a660a6c36794c30a16217431785df2fd1142e0e991f3014e5be459b96f708aa0662204c53303a61b3c35f872d0b0218ba14dc6cf0a661cdc22b885d014e177c47441999ba2376c9478aed1952256c96a40f597ca2f8c542836b174d016e299819910ba016c42186cf0a66066405385df0e6e620202dc29b10861b3c2998199014e211407a805f2852629413c96f922c62cdcbd280030c2e07a4b7b850b0bba177c2f085e30c0e57fc22a882f18fa16e40e9805b26f60a543c3840930a219f425b83208a1714cc285429b8d9e210c0538533033203d402f942904f20a6a42ec627129a18b2422c8451086029c36785330c12129c39a8175278d15c625b857090b300045ff484780022eba422c6cf0a66211430484a7021e01048ef484590861b3c0cc92389087210c2c085912f4a211439b87ad099521162998456908714cc28485df0a17504441741998a6620bca0885df2bfe4f9c63e81d120de16e400086cf2f4a07a46088a8f17862c846048bff07d2210c28591bd0a121b845fb97bb0b2201bca17852120162f347a08199011d210e8378bff18fa07445908a8f0a664f9c0e2822917ee5eec03785210d2108a629994110bbe52ac36084652dee1a74a618228905f5e942654765861e5d2a367c5330e460b5c22b45e5abce24142f28493136d17962498efa8a1b327c2908ca089df1d94cc344b1a216436c11a8f3e88af143428585812a290e7600a8ba681331b4404c97bc86fb13bc1d9434b8b0660ba0e5c40f039506766ba8bd3186e588441788d9033a35ca18ccae9002a2a12134d5c305aa3f12112d0871ee60a3482e4057868a0034a6185c102ba1e343fa8225295a4a8402b803706fa625c2028e890d9d089600181d680af0e7418c874b0f1a057413487f513da1704006842b295a4a84c728057006e15641a58767004212c42f28457044a1dc4b1880ae88af015c3a594c3314e10ac22b822c896317dc92c84b10949055eb01966f02ad0ed625582f70769115eb0d84a48737115c1cd483380061f42418c17d03b520a6257884e9043000c3dc481d88f211d479148198c361f42409c5050006075c230480f88e6))))) (q (q (q (ReplayFast.packedGroup 6 0x80c33c86f30a3601f410195192e2e13ce2388e611d563ac4154c661097e0aa42e1420384060acccc782a4840715f42c3820d0ff601f400682b30a8a080c00084f31bda376c27f800101762bb2101c545181201f400684f908e23a0c29384ff0bda01f400682b309f22ffc10181e50bd616242be8ec3052a1ce429d86e70fa616343e845279d8e39cc2e18661097e0aa428dc2951d4113e627c852710ca3a0c28d82931ce5149e2a28c0889f313cc27c851b90ca3a0c14984ff9cae153c73444f98a8a0fb2279ce851ce6068c76044ef9d6a0ce473e44dd872656b2128ce571ce60ccc72e407d8a8a152cbf585870afa01f4106c49b0e7e125a03ec4dd08e2161c2be803904a21fec34a824d0616125414a820d1d42195c03e944d1cb63a3c7468e8b1cf6025c0d187f080fb00e4126820d0bda13742f78695052a161c2be8251092a07942f5854b0b1201f401080af0e725b9418389770fb6199a26ec5870afa296c152869509350ace29b85eb0b0e17742be84db09ba125c24a86b50565139e5b78001163d130e12787ac8953130c856828d0951130e04682870951130636a860e895302347cc82811efd114e2298f7a894f0394307437185d20dc414689c8888f127c0df811b137209b21b4c369088e0a1c1408f86893f0d6c483826c892328fc18ac3d5050e0c547d244879f0e0a3c7df4485a1b63f241469172845f08bc83c8a96890745441458fa4890311e4c3280292fd911f623d881d22b91126018907e887342441498f6e886f101421b82d9051e454a21bc40505b24322123c2470d5e10c683f907505263daa210d05d212e0a3c843441f8b16161c2a58550882316042c2806487e745348b2828f21850b467fc89f1051e0b421f8ca4307e20a2414790ae87e344d414090de87df3be41448f0085a30b447fc43eb9f9e0a1c89a428385060ea21f4c6750086082a1f2c23b1e210e8e1d18f9d052644da1d1c289050e3f4a1b1d11b229e0a1c1408fad14964312160c7d90fae160c1b1409d813a0b0414383a287ab42a47ca828d22290eae7ea918b051a439216ec6170a8a181c16e432f865e31bc0708c2a87533d4c7a882811ead0e8e1408f8287231afc1d182dc871f121c52a43719a363eb219bc33709850db621d971086bb3ebc7d88f551f523b3c2938faa866f12047d7828d218d0c9e1448fae862b3e541408f7a861b0ba4182c73b22a10ba68a7879d22a90b7635f86d7111a09d2167c2d30bc90a861508acc85830fc47ce4181859e28ba09bc2070412002409b4035806a00f40c042a18922124c24f429b900a418213eceeb05023b9a136c50b1a85097e005998e818f642c2f8871f07de141c13680c684b312bc12bc7330fa508863bc93c28403194c2b84167b25e059a034c5b300d107ae21585d283830ea412f41bb864e20fa09dc51b027505ce2d5817282bf0034110414d80520b0209ec0010f79043e2d08370821b0f2c24140db8862157206cc615072102ce0f5874b0949006e059801a818f05342da4033883e0ba2009c7c3002622ac26540138f86132c005800100662fdc9f385330a2216bc30382b50c2621644cf89a31806117c0638631260a2c842d5806f00262f541f2878502a21a2497c84370872207c4128879118e238445a836d292a113c2a0854326ca1a0c38180db01b22392009c2b5001600040198bf70c0e16bc9f3851110b214cc60180c70c624c14590806f0c2e55943c6838f00262f0c20882a0818f117c00083eb0a62037ca1c881102a653e45ea9565175d00ce0008bf7001621643e184cb000230242dc82b50a4200040058435018e268401986350a6631f4086941103a62c842ef820100de2f0c1f48691038a142422b85910e2a159a019c59d086a0ad401987532abe236c07191fc8067139c00082b527222ebc038893504c200cc05e860c818f00045e68435056a1484000942f1642267c4d180c7021a300c087863103a219340ac80d7126a019c8d5410f8946167421a86010a420facb92853101be042c46888af11762354420847d0982557c1868578821b16e4005853318fa5044c7985df0c620fac086859120164572086c5070a121c8cb7c8455060e4632063c7c30002000c22e85770aea117c31a853300b65044c7985df0c62141cb80872317be562406399210841038e46d88c111aa231c21a86012ef203fc22740d18cea19bc3a040c9827a13bc30385bb12da0f54b958355274e5d22063c5e12b35002e27f8aed2a7e002c2cb91b911c641bc0718961018e18d404882af09962dd40098d08818f14e400585972372238c4b082f5011e0584068403382be18d2005c00b298600ca04ac2371e1500ce471853901c625840058337018e00cc06491df012a07140de860900064f9c31391b90afa05840689317184e1f0432183ab062a1712068cf230c6a146c15740c7a86e5c8a019d1b90016238c0e28033066e14e426f99bd240900ce39a84a9066e14e426f8609278e238c4b08095018e000c15b860d03d262a407c827d000a5d2c18b803327ce5774a4c835a806714e42db84f90891002e47181c5037a07044b086090a72000ccde800b0d2e00ccb918095021e46e434b948f021a17c4254816103760f0cbec83b101a214b413c41618dda00040b041bb84260b5c13c410f8cbe1f3426f403391c6002c34b81bd038a) (q (ReplayFast.packedGroup 6 0x12c3f4812900ed025e7c68f9504860a247d2800d0a0a1bdc37e8209040e3ecc7ae863b0c7e001400483330cb608b4c4a8fa311420b7c7aa832310ae3ec41c2809880f3009405a80290852196444581df0d0601343c0809704320d8403c8f9505121b3415d825b1f4a3e9c282864904a23e8a03cc025016a08e423c80790d4902d644580b505160a4c88b820d222902d64458fa91f2a08341448482812f214447584790d490096445911d1f5e0784143809722a21414185820d044e457c23c80250852197409b916b080619fc1198243208243e40268253109602d445181270531094e026868303c2086444f836104ba189489f825185fe0c044724137850e4544106915f0cba1414006875304a21bf410482072082110431d863f000a002432d8323026e22841c283611092215c10c90f9045a625416f9007013245a2128c479050e4544282842903c208cc12190f90d0601e4353875d0eae0a64450884911ce097444f407988f2243448888a30ffe619405e8078839b028416a87d723761b620ddc5b50fae07fc00f41a3879e06ec136418f84be0ada0c4c2e903120a249124189a2d61e748b3412d84a61eb2024c12d0091051e6e883b91b5504b6325870d192d033e1a7920a818b140490e40af8b7202bca0885e1069e521a057c73f243901f615a8aec80eb05940e640658a8a00cc90285ed0bd616242ee857d00ea019401f8a5b054a01f4126973f1f3e1eac067800b09b61ce438e407d80ca00fc03e80af00060034a8b81da815f0194152803f1d5202bc14491df1d4102be03a8eb080fb0194152803f00ea477c224406580ea01942a28033240a15142f585dd09c6386c03e85ed0b1215f439c873f0fa61eb46f785451bda004c720407d9d8639a473884b91cd901d639d857d0b121eb439985ed00f901962f685890afa019415380750006003419f86e50f561ccc38e407da9be1c7203ac07500ca0a9c03e85dd0afa189c3ef407d8e7a019203ace8700ca1ccc03285870b1201f401f80750a8e1cecb43407580ea019415386750a8a00cc90285ef0bda15242c4857d1d420ecc05783490eea1b943d640af90ca0a1c734812d1cad01f603287fb00ea6334153867503ca17bc2f685870b1215f4105824f04861a6c2a383b1060e02bc0ed8389331d01d6032807d0b120a9c1f48243049e1514019920503ca17ac2a485870bba01d4cc787330d36063a03ec06500861fec062873300f903162a2854b0312050a03ec1e500ca1fec02182a707d2090c03e80c5015e0c1c2c48065054e0fa4127857d0cfe1eac2f687db29be1f42057c5ef0bd602ba062c243049e0a9c2c385890a8e1aac34d407d8b120a9c35e834707d2090c12782b10bde17b42c383b30a8e1ccc34d40658a8a152c032807d018902be057841e818b151401992050bd6177406284e31d560abcbdd84350d3103160a385450066481403281a30692219406281e5007e0a941448ea11232028412886f306690aa600587d084a3028448c82a5007e079431e86650f22107a0d1c545006648140a381a3302601920d1c86509de09b20a3c0c500ca151401992050a92152c2c4858b001a0a8c279835f09ba0c8475083810516090c7348e570dc604b62a78e72818b01942a28033240a0314c098e82818b15142a5807d80860d1c0a340659d6217ac2ee85450066481403284e30bde17b403e824312323a8409683b3018a3aac25f8202818b15140199205055100b63668661005a12fc3f980c4825b141415186fd08060a2c128407d8a8a152c03e8043025a00340a3412d8bd617742a28033240a019427185ef0bda068c14a8ea1076604b4154ce691cc639741c3975c825b0a5475085eb0bba1514019920509c63aac01684bf0259068e03282b2825b1a6406288070fee1bc203ec5eb0bba1514019920500ca138c2f785ed00fa0c2c22686792f6e3a841d98eab1cc212fc7548e7d1d4a068c24d407d80ca398403285eb0bba1514019920509c604b4151844d0ea616242c5837f06b23aac14a8ea10a8a00cc90284bf05520ebc127807c875f15141d78bab00e6393a1d7c00101de04ac9d58d6e86b31774c6685eb0a8a00cc90284e31d5612fc58e800116d501f67558e4f1d5a11e403e412db19a151401992050566003428286e51d5639847278e7d1d5a12fc23c812d16f10ace1598e6080cb07942f785ed007e0a9427c806506b23ac427983b31232028419ac697083d0196152803f03ca17bc2f6854b0b0e162c19a83b3075e2464050863d00421bcc34b806489f30a9427c8ea10a360cd427f8eb08a3713e47508eb1054a13cc27fc2891d510d66152973f06b21a5227cc2a5007e079448c80a111de1c1c31e86f3083d13ce001830b100663340ed43af8bde17b41d983af05aa20da226c5dd0bde151401992050bda17ac27184f9052a3a841d9844c89370e1c5ed444d8a8a00cc902849b0002376c6f68da3251e113224dc5450066481460497bb17be113643283871d4d00ce24d80330cbe1514a3f85eb0bba11343d8449b80661514a3f85870afa093c12697fe841b003437582a2840721646ed403380660a9c14a8ea1054a13ca03eceab05523982019c07d04060d1c1a985870afa00cc24d87fb00fa00341068eb105670a4c75440338cde00ca106ce610566663a101c2030afa161c10642038ff6) (ReplayFast.packedGroup 6 0x1dc30682f501aa002c9f3843b06da0b1c0d78251079253ec26540d5806a08b205bc03500ee18340ee831f0c1a01dc17a803503ba1d8405b814d01aa0c841b182b9331e1ccc25a800b09b21f443dc87c303da42a486490c103c21b44340842908ea19743848921121e480c48186a1087a1d0c4e4854d2e2107b611b82810476439ca848f1081ab183439980d483bb053439e8733016e01dc30682f503ba07b406ac0d50db609720f6c20d06c6197c3b6849903da11f46598b8100da2bda0f6cecf050e3c420eec01900164f9c307836d0db6083432f876d07d212641e3414d816e01dc30682f50572025416b82d303ba0cdc32f876d01ff03fc0f690f1229e429c78e8ffb229503fe7d790f9200e459c793915f01fe05320f6c2931d9e3e347d687811f51077617a860d00ee025416a81e90a5204d612f87d0816f01dc30682f50e761cdc39f809503d20b5416b82d30a5202743b083f3040e02dc08f9169200e1f4421187c709d61b3c6f3411f859e10da05bc01922a243c48a98fff00161b2c1108acd0269027619b865f0eda0d7404e82930652250204ed1651e4e04144a04095880a1d8403cc079012a44741498f94812b0a1c19340798906445201ac1ef00f20cfc0ee803503da01dc30682f500320a0404a81e905b20b4c04e80b70e82124c360808e816f07a439d86db2a0e4ddc29e830a812b07b4190840507aa144439d81f507ca0d8a01ac0790c1a07740f88095067e07b40f7879b00ee0bd408f803500320a041658321080a0f5439d873308b60d8c88f82ef016e445a165c077067e07bc00c860d03d2089c13883c283bb025417a8ca8812b025400082f5175d025603c81ed00ee183404a873d080a025401a873f0e7a0cfc03c81ed00ee183417a82d503e60bcc04785370442108c0fd409d8e7e1cf417681dc806b1cfc39e851100f207b40f780770c1a1e9c01a81dc812b01e430681f1067e07bc04a85c10c1a047c0f6879b00ee0bd400c8281013a10141ea83210e761ccc22d921d06c6447c17791170596242a04ec60d00ee00641dd84fd03d20b64113858f04e20c0204ac07903da07bc03b860d069e0a3c04e809505b60b54169842309610b6e0f68404812b1834140873b012a108c1b082db0baa3c521b0c36121da08d478c4361847608dc782409585aa0b4c2118095221208d479e4095847602521afc4231da63f1c11c8f90813b1834147828100ee0bd404785bd0d820d7c39981f5013a07a416986db0a7a1e9423384b6813b0a3414081ed013a108c11b8f9905b63e2a0fac22109b207d21afc74105b20b8c211913285e70a3c1af82d305e608ec11b8f0c86bf0a3c14081ed071e08ec78d434f867e07ca182c2f506090cfe03b800b00f207b430682c705d3663c19b42c78016183c36d998f041901e60f780770c1a0bd403c85b9067e0d3c455835f03ca1d843b6820b00860b1c376858d1d9e0a4c1438f270db63c42163c65f0e5616e400582c729061cfc174435f8c1a01dc0058359066e1fac10643598016077a1abc7610eda3b421a7c00b217a22accc7876d1f4a3c741cb879f017a2bb21a3c53b306d0cfe03c8001015e004c6084305860a2e9a176c2f5011e01dc30682ed066e14dc11040b7816e242a19ac3bb0dd90b3e211923283bb1cfc39e851100ee18341678320806b0c8419b803503b90bbe2e086c105dd0cce0bd8a7486474a2425d8f371dc6153c70d41a59e4645dc8238755230901e630682f503e60c8c0d280790ec21db4105804324de076c7b54079800237cc00a8078834b00040d243238c1a0f0c4fa8876860b00040098bb080c70bd46538aa10a3a14940318ca325da327a0f9c077003107be30682f5041209b4191810d0f3601dc30690bd03de07cc027831f0419013e03b82b905b20b5c16991531ffe43c402781350fce1b2c182914e8647183417a820904da1e6c03b82b906420b6416a82d306461cf439f8207066645448a9914f153a1f1c1e8433385ea183403b826d04120c8c0a098730e7a0cdc39f832105a610ac1e283bf08de09c474a89bf0a7a112a191d14d218607bc2374321880a1cf48a690c30502446218fc25f00310c56005801886171a6c25b43019b7e1f846e242ff863e5762176c7410f4e1d8c38b42e98cbe125c0cc42df80020e5c3768ed0856310e484141fb890a07ec149828f1efd07ee51390cc806b0ac4005860d05ea1d8403b803515be18343bd84d30f9500d616a82d70142477c3ac803506aa0e9c0fd42b1801601dc30682b1056e07a416a85290f960aee0eb82cc8567076c16642b1801601dc30682f50cbe1db433f84df05da1cfc65682c703b63da416982472b650a9e3dd87d0853302843ac849e84bb0aa4307425b908e094e2868aa084a3197c3fd83e92ade0662116c0770c1a00643e894fb0785089e2e0858c8433083416a91491f4e0a3485f420d862a1382103d14922b60a3c85f41dfb31e183209bc35704d9044e21f80310226040c7f14127873a329a05ac08f0dda3c8a04cc5250a3a24acce58de480c7018c653409783ae529203cc1d720a901de1a8860c80534ecc11d82371e11009644587fd004a00a4113830b00ee3e541448fa480ef0a2c14991148053009405a888b005211e403c80970516170c14990e7115244541218801001a141437e8209206218ecc4a8ff301fe))) (q (ReplayFast.packedGroup 6 0x42540118fe281ab1d0406a81a301ca0a3ccd041a3a0c2417c82d878120a101260a0804905a61cecbac809d025e076417a8aa92b6505a605087910c19012639e873b02825d6404e80630c1a0bd402481f50fa10126031816909b21cf439d814100ee027409781d90032183413e8499009105a6306998f00c5012630682f50dda0f141dd826d050a01220a0c077013a04bc0ec801900c6183417a803500521c84be981cd111e1cec39e86f90ce6088413e8499066a0122097c09d025e00a4999841708d217d44a5412f813a01dc306812f03361f7a097c09d1019048e20b802881cb0a3c7f190690716426a05ecee71de20a3c77940b594920fbc14782811e3502761ac8062810f379c57785171bb9018e03180e5010e02d416c82d5013a00a405e86c7099502f6306807700c6021c05a86cf01ca0b6416a809d017a048c0e982cd0e7a0892091c60d00ee018c04380b50d9e039416c82d5013a02f401482d30002185c17a8165279e509c2f185ef0bea4bfc387808f060a0c4c1e1873f09ed02f6000800b0026301454885171801021e0728063001601dc30680bd072e021c15b83a90e661cf41b495c308ae13ac6f2408781ca018c16c82d5010e0276bac875b0582013c0e94087810e0b5416c860d00c6002c05e839700ee02742ed8063010e02f430683cb04da002c01482d500ee01f41e18229061e2e3a043c2d90c1a018c00580bd072e021c16a82d9028237e2043c077010d02f60728063001601dc3068a8517ca02f409782d905aa1b3c091814117e2021e04380951f71050603b860d028207ec3e384870755050603b860d0e7a3f443e38268825f002c15b87330e7a570c22b8122822f2a1405e8be481e7004c2ec40e585ae02d63068077041902765778ddd02d2145c3948de6812b02743064063812a1ccc03b860d0032018c04ed7d30785018e04a873d00521f2c031409580ee183415982b705760b5c3ad81ec80c71cec03b860d05ea02540eb801900c2089416a82d306f22aa40318001078a0eec136830f1749025600593e701120db41b8863681131e34435404f80521c8401a863f00ee18340058c4729f6663c027885d01a217843eb82d5056e19c40d1404f806a002c306998f010e19e402740878e7a08b2027c73f00521834a7d800b331e02bc03b809c807b663c5f78ca9072e569c0f84029807a039401481d126d6013a014c0e500161834cc7803500ee0bd4014865f0cea19bc02c808705ae01e2043c2b901fe0b4c03c40598072023c043853b0b6e0222014c0e5006a18fc03b82f500521cf433880b5011e16dcbb0946500b253941ad8094816b00d401486730e7a1cec072800b0c1a663c03b8499016a570c248800b05ea0c140008252816b00d401486730e7a1cec24c80e527ce002c03b860d05ea0b5416980f3060a096c00080b481e71264cc784f733360d7c0cc402981ca002c306998f006a01dc17a82b705a600a439f86b90626023c150825a80530394005860d007a663c03b82b705ae0b5401a86430c7a0bd4014808f1f0a14ec2db827b0f92509c01d824a80530394014800b0c1a663c03b82b705aa07ec16982d905ea07bcb144029807a0394005860d331e01dc15b82d7006a18f416a81fb01e6001c13d94270b261614acc82d305ea00a408b853b05be0c1208bd98f0626127412d40f3807a0b5416b91a505a60b64072800b0c1a663c01a86430c7a01dc17a87c901e6003c1e18745022e0b7c2c28593297103ce0cd840b01e65f3c2d8411f908e049a072c7cb0079013e0ac81c705c24f5a01ec04f0fa200d401e866f10a501568448f6d1fc2421484383970fdd00f601e804f00ee183415d8035009e078a01ec03d006a183437c998e807b013c03b860d00aa127c01e91df15bd0256223812f04d90156027809500ee183410387d1006a01dc30682f50ed209b400c846f023e0f7a027c60d0016663c0a080770c1a08340a08055006a195c03b860d0d9e0cdc39d80e50ce20dc40278b111c62077c861828d1f55077e00585171c4a004c6ec404f85a601dc8a68a9d009d063e8a68fa522a645443d090f08283183401a867500aa002c04a807701a20b64cc7885d2b12078202ac73d001600d403b860d00aa19e417440558a6614ec39f87390e7a002c04a80350c7e18ec03b860d05ea05043cc86170c760ae40c782d705a6077c19b865f00ca03fc01c808b011e16ec02a41df81aa034c33e418f804a1de4b1282f0812b18341eb82d505c602540ef818f0e7e097c01241f183e22baa0c7c03500ee18343a0866f031d077e1eb82d5012a0b8c01a80770c1a077c39f87d10f4e19e420241df81a22b7a04ac03500ee183433a86f9331e086201ac2350c1a0bd40f280b700ee00d429482d5012902763ef800b0786666cad38636806b08d430682f50eda027439f81df016e00d403b87d10cbe14ec299872b046f002c2658ca9099625040f882af00e21a7c76c8f3105263d2211ac1df016e08b603b83370c1907c65fe8dcf1bb2378c2fc8dea83df3c0c3e3809083db19343e5409d83da0b540f48529016e0b6416b81df006a01dc30682f5013907b605b80770c1a0bd404a41e1883a0bfa0efc03503be002c11641dd808218340e682a906e505362568f4d095e1f4a011c10308ee13ac11a802281ab133c0208372816f1cf439d80b7006a) (q (ReplayFast.packedGroup 6 0x19b42b1979a81cb141406886370eba141400188d70262410a068c00301a21f4206ac1db203d0346335800d296e1d1cc2e40c18a0a000c23140b785ee0e64967408d8cc20302040cc07000237aa03dcbd304222ef203bc0030002046446b994b1745018e6f985a717de17fc0488631029e06340078d0929da0ffcca180dd0fa20abc196810924da14746f68ddb0c6a111412040599a862fbc057863700c64f9c6f687732dda04c402c863500f60f046d18aed00ee413c0a2942329022df431880f7203901ee057863700c64f9c6f680590c6a5bb43b98003230a2bb403bc5170016376a031d7a5015e18dc00f8d430c6a018c6f687732dda01dc057863717de4cec46a91ed0d52144403d8631031a2bb49fb864129ae0f5c380986b02a635da03dc5bb26762354463851100062df46d183c1067a3b046bb96a9289222dc22e870127c6376a031c0af0c6e181c03d9305015e18dc0318da31a8618c4aab80811aed018e03d97a500c618d2040c08101135e9431a40818a8a16bc03d96a908ba1e543188aed17de0634288801f2e0901ee03d879b1a862fbc5ba81290b5a0204c488631200a0224281852b0c6902260b180df15d902066a180031aee5634a238da31d32074c83a407ba7ce1e6c6a18bef000604341e08da32f4a18d40318b7524ae35dcac68e990c6213a41eb83f90f5e3422031cbef16fa18c457680231bb614d46e8813b309d01662998bef00c606343188aed31e60162031c00b1bb6350c0318bee80ef06b45ba4063840a01f202cc00116ea350c094800327ce37b40a285a100b2368c1e095cd208e5bb493488ab045101660008b7500c64f9c6f68d43025201640d68df680b349a402c406380024f9c6f685a10a7e350c1eb99030c62101c2078d7701221e14087851502a2184c40f96ed11c216e49fd845d0c4e071491640598002376c00180c30a6656249f397551bda374411480428047145c011405596862d7c1fa8b76809f62a4b014049801e15ea021c0bb0c0a31c4aa4843502fd00d6a04855280530f5cc358572804f12a404640238c0a02ec3858685024222ec393400f8052009c00780230cea02dc306860f0db6018a014c027001e008c33a80b705ea292c30681af0e7a197c03b806307860b540af830f1015009e17a860d0046003c39e873b0ff619d405b83e9149601dc0148753006a006401e87a7004d00f62dd93a6806b01dc18a40278ea6197c24c80190e56069401a832322f23cb43ce8026806b197c1998356805301dc18a82f50c1a008c32f800f0e7619d405b8a4b0dd201dc00c872b01120db47e0830d17f9003e011803d053a00d401e82d305aa0bd430680230cbe00a437f804302ba0de427296e908a2191c2c881870de61ad431e827b0156003c7cf808103ad010e014803500ee183402787de8053010ca7d8028808700f401a82d30c1a01dc36396f124ae09b4021810d0031010e306802305ea1cc43728209007a0b6403b86cf0cbe1cac068853b046d00d601e82d305ae0b5416c82f50c1a008c32f80770086002c02c80d3006a01ec138931f03a6015439f804880ab4c7c0e98055021a09b4187834b262218aa02ac00b00aa3bc429d80bc806b008c01e80430016034c17a860d00b20b4c16b865f00ee0ae401a866f01fd01ee01e82d305aa01ec1bc4097872e045a03dc2f50c1a01dc011803d05aa0b5c169804300b2002c06997590c8e01ec319865f0e56074c0b293290786132c04ac223333605ea03dd6d1048e0ac4209962b0585010e01e82d305aa18340f9804300ea4f7c1e14075821a09b2024c65f03ca1d0406886b50df6147c1878049069649441c14049853a02f47918ef51dd23bcc76d807b1d99010e03b860d0052010c0ec8431007a0b640e6860c8087008c01a866f0c7a00a401e82d305ae0b6417a860d0cbe01dc15c868b04fe09ec7c280fe807b01dc306803d0e420b9417180290086012404a80751139025601e8721012d0126021803d0e4200a439b873905ea1834011865f00ee016424c806301a9010e01e872100521cdc39c82e305ca01dc306937b0086097cc33885d2bb2562426583bc808700f439b872100521ce417182f50c1a008c03b801900920d941e1403d81ca025417a860d0046197c03b801900161cac027975900861bcc35a867901a24dec29d85330079010e00c85bb0cbe1cac00580f50e824dec29d8533008619e401ec4cb007903d633780438416010c9d340e5812a0bd4306802300ee0354072807880b3197c35a805881cb1d84cc7853701a1035604780bd063e2b6205ec1610dda29e415e800100e61f1204bc02900c7018c30640958c1a02540148063821a0f0c142826c801f008c0f2800f000e005c2b5852f024500fe01f87a88093197c13684a10e620f2c1e2849901e9008e04b80630c1a012401187ed2eb204d204ed03306aa09b2024c0490c1a01dc2024097813a01dc00c80290e420252024c04900c6028416b82d9004602743068759017a00d4014863d11de1a2c04b840c817b018c30682d900461b1c0e68134809305a40314023813a018c03b860d05ea04bc0ec81412eb2012444782d90046088404785372b561d02011c063013a04bc306807703b2012444780a105a60b5c16a82d90282006417a82b9017a035439f842100460774020816680470a6c147909d20d2) (ReplayFast.packedGroup 6 0x16543c4800f0092061413c81750c7a0aec3af863706a6665a060c0030f6902ae00181e503d20182027c0ab0362074c02780012f4a51940db40ab8156000c3da81d28157000c0e58630809f000c0ed81cb0c6200045ba807d017200040ed80ab1be6169c92b94fb1aee34249a683f930de04cca95804f1bb6048492d8222815702e405583ed0c0604ac10f83d7022d02ae001878901721eec30d85b304d63db4076842b0ed6116427840a380060c52043c66f0299020e001818880d3584c21680ce8053000c00b998f001600a456f800d026a0064c9683c2805701dc0018017005601044d9809f331e002c0148adf03b6056434b81cf05a2135c30e817101460fc4388800d106201a405a83a10e9e040c19282150632105449b402b800600a41f88017331e002c006841b112a00ac18382d1093e20c405a810310c500ae0018017331e00a400583b10fbd00a60018299002f00a4005800d002e030401587390e7e46ec2658097010618da015c003018207ec00b80290016012400782b703d2003418980d50e8202ac34e87dd0dbe4c7c0cd81cf000e132c0158d09010e0fec6bb40d580161cdc36291bb1282132c11440c18006005c15b839f00d102ae0018029001e0adc10d80fb012b08bc0c0408380065664ad3879d0812172200bc0030052003c15b86a304ea1b2436b82dd000e005c0418bcf0c9a050c24f40838006003c15b82770c7a09d4003802900160b7490a86c90302005c0f4800d03f614a44a0808306ee11cc0d4805b065d020e001864d074a0f0c0a180948053000c15b800f001a020c0fd80c10d4609d436486d701561f44c6780288183000c15b800d0fa21b7c15d408380060adc007808304ea003415d840f0fa1020e001800f056e0034053808301821a8c15d919b0fa103060018083056e029c98f82ba8107000c00b800f056e01a41cf8c3504ed01de001849e80d3000c4dc8136809f37cc57685251ba1003600687a6805f000c00c40118006223a006c6c30091002628c831c8007046c00180090fa200440418505001a000c00f8345009e03940178108809f004406085051a1e00340078345288225ac20796d50e3e0dea008c119002201a4006989101060d14078800f12d600bc38f804e80d30d44004807700222084006800303ae2aa4a5f8345001e2b1a008c8330013003400880d5001210ac2828003068a0e4c20781d508c201a40a240ff96ea41ac5cd40f78dc204e206ac00d26d2004205bd13b1aed00460dc801101aa02dc2158345033618741fe40b797de01f40048003002202dc28283b7002a375c08c80bb0656049a06ac1b900060034004850502ee051406a401180060024008807c819f0f6c5f740cd8b0652ba04cc00b094d015e39e93e680a3045430784ad0e261f4a01bc0cd07d60a4c1448f9a80230a7c0318b7480130264004801106a2015a008c099001a00dc004800303ae055a004c099001a00dc028989307260d442e081192c0659bc001927300220024c2a86770482033a004c1590232026430e800d006e0144c1e96030012000c2e0966f31260e4c939848926ee0d4421587670f9e0364067c60d06f501460ac861d006e02642e0800d08561e349bd99210cd615143468345095601443fa407b853e316a01bc00f068a1704ca4809902320d4401b822b24224c7c02b40378132046400185c1006e49ccb9b80cf0cc6099c000807b0006075c1cd906501ee278a03dc00100fa000c08f807b213e3c1c11d80711132579a01bc00d013204644e185c13292003cb2a80ff006e625c0be8179023a0e6c7448400823b0464006809913861704ca4800f2caa03fc01b989702fa05e4001861d0802047a07fc663001e033c08c85050006204c14f807b205d033e2e0800d019d026607f809902361414001810983ae0a5a07fc3450336056430e87a70132046c1a885c1085614149b0833105561e1c35b80ff08160ed207fc61d0b820034abd8119032e0d14ca5809902361414001829f00f643ba04cc7a7068a0e4ccb2957b023a046c00186c1001e1cfc09180ff03ae0564a138099023210ac7cf8053049203e207fc07d0a0a000c9eb80ff02120a7c495852504c50266091957b068a0e4ccb2873f0236170400187cb068a659403e85050006075c07f8109053e02641314123801a55ec2e081c92329046e1a882a28213042482c411986a2530a08bd965068a02bccb280192c461552087c01517dd04360868f3b231a11e48c8410d821a3ce423d918e821b11dc1f34109a0460cec84940ffa132202482e40f59e2e0a2c76a40f180065d941a24051a63e101c3c685c10336056430e8545110a08f409281a101e2156402840d187724a0a05bcb19002a2dc203dc1270f2e005403d407780061f441a2800d085601dc33597270e6e20a203bc34529f60344006801f01ca49e492b98a708564b3c03b80f501fe1aec3628565016e12943e9858305f103fe0018505205a1ee4b3990ef01ef08446bb40f5868a53ec001850501a2003400f80e5205a01dc46b927924ae0484c53842b290208c407a8395081e0f3407b856506ce376c3b884530176218a07bc00d2dda0d141c280030cda1aec3dc90fb22d645841088265033903d639b87d681cb003408d83932daa1f52068c00d0856141400180d11066039400f8345261201dc3ea85290b06)))) (q (q (ReplayFast.packedGroup 6 0x1f40c6800b01de016409d9459003a332c382870b015a019c0a58121011a139a00ec07d2f4a002c15780f11ade4a8c3ca801c815b02ec342843511765de202cc0c5021e5e9400580bf015e0abc6fb8ddb0c6a16a4308845f00b237b494781910e02684c6bb877f01a22dd40e8864d188e02b4ac189b515d9034629f815127e6154a02cd7a50c6a02bc6fb80590856181c32882c5260a2bb46bb8d091ac62dd2062cbef017f043c1578001017e2f540c28a8e817f000405f82af021e038c59097a50c6a002c5ff89a1028e0f643bf8151030e2a3c03780c5335e0c6c40f85d10b9e2f0c44080d1058a142a0c3c2af08be18445ff85130b523024bdd853f12aa23843ce94c081c75e9431a800b17fe0744326923101ae2a3c604893500ce038c2b64185882a0004bd29759342630f431a8bc30e024d8c590410f821e000405f879b11ad051e0c38185028e02fc00082af181a2a3c15f800116fa2c8404d82fb018a207c43c830329f62f0a0c3c1470fc602fa0c2c14700022f7a0a3caed055e368c0a38b7d021f043c6f94147934e0d0492b97a51292035c5ba8d770b9a18d205fc001028e02fc60741478002303c000814731c22f520a3c14701f710ac07d41478012498c0008b2102a20abc60485fb091e0ad207dc4d3001103160a892f880cb0a7c004c42b018a019400480bf800202bc6064065801216f42d98581015e09b4032990b29de1eec05f406581f6652c03240fb803e03ea05fc02f077202fc6de40fb995a170405781d901f608bc7ef40bf828e0ee405f8db0801316f42e085b30b3202bc136806524ae1eecc858dd116ea37cc6f68de51aee17ec004414380ea00ba032c0af03090136026806481ef25ac20780f7028502fe05f833925f90616034802e801b1dac00641838f4e1eb43c584b68197585439540038006032a0c0c003084d01e6001807882ff000c56f417b80060da20bcc00309ed0276001809c82ef000c1064037800600da0b8c00306e105a600182ba82cf000c7d24165800605c205ac0030169058e001818082bf000c19b415d80060fc20acc00306f9055e001847e82ab000c18940278006009a0a9c003104d05360019598828b000c7764143800664b20a0c003214d04e600182d0826f000cae1413380065622098c0031f1d04be0018e62824f000c881412580063ed2091c0031f6d047e001914a823b000c796411b800643fa08cc0031f7d045600190ce8213000c15b40eb80063bf2074c0030761036e001914e81a7000c76840bd80063c22054c0032299029e0018f56814b000c78e409583aa0182049c0030426040c141406180060182046c5bb0305021e1d2880e80cb08e4240405f8f6e03aa02ec0031e6a3cbc76886cb2bad012e00197a500ba003c02f804b00ca0adc04a94c280cb0174005998f2985012e025805d0006093478e405f8006012c007805d2f4a002c02f81e50376530ccc7824f049a1d040328ad880bf003c02e94c3000602bc005998f002e0adc02f81e90eee4f9c3a087930f1e5c7c35d84a48097000c007805d015e002c02593e7010e1d0435d94c3049e663c00b842b056e5c7c4148276810f000c02593e700ce002c0468093056e663c0434093800651fc39b80cb09320aba046c04b27ce003c02e97a50016033c05280d328fe530c001869d0fba029c04986df009e08bc8078f57011a4042052c003001e5e940058087331e025634e80a703021b7c1174087a9860172025c7390e7e14ec007805d04665e9400587c3019e530ccc7805f03ca090c0dd920700ca0254025808701f60714018409580063e3c14590e88097000c02582c922fa4624896866108f203a2043c003042d0196001952d0c360e44311815501f608bc7f0405f800654b4bd280af0c360adc00b877d0722181c311971f02aa199404a405d80ba5e94007822f01f6000c7ff405d8006002c007805d0c9a25248298fff00be3c747c2808f2ca6559c29d8fa5031e45348d9810114ce28a202fc003017a14ec8a6810300f9017600797a50016033cac1811502320194002805f00ba021c052873900063e948788f1d229e453411c8105097a2a92052c003001e0454bd2811900ca001402f80870e8214ec08440878006002c39f93e71e3a056c05e406580065e9400781150232012400595833152644c07c89cd0152029415b806501b6178408d92790e6e021a06dc003056e64b4057800b0c364bfc2fb83ad003e1edcaef837501b61dbc1e9411b8006002c303947f1e3a062c05e411980a63e1407c4115af4a0744a3293750489042605e8f1c81e337545728c511b8e51645b540a38146663a076c2430091039e119804881cb01043d440d5b1e6023a067c00322a1006600193e70031029e39086a2809f013c060800100165e946f28aed18b617cc6ed404f8f76013ccc7877b014e1be4055c6f504b1029e02780c103ae003c001998f0dde0004b9998250c723f847f18031051e0a747ee404f800603040eb804f00021eec06a80cf014e09bc05582bb009209340da94790faa1d34001863920fe3f841498f4e8157013c06081d701aa033c13987bb04ae000c05381d7015600042c185910f1e1e4c257855f0cea19cc33487330e7a089424a91c701cd03560018f6900c21ccc3fd9479109d033e060804f0f76033c1c687dd0fa5033e00181d70b06) (q (ReplayFast.packedGroup 6 0x9c005810904be00ca01bc471006e05ac016808f0072530a01bc471005a00940138533001600dc01c94c310da0424c79821a80730094013825f02bd00de238995b011e2dac290803e805b00e4016977f006e1b3c02d8025004e14cc005804508da215439b8053298601f4246963d0452070a029c2af02ae05340aa800708f611d422a811d1dfe0a3476a4045805a14cc01b872f0072016c00594c300fa086cc79816104523c8a01cc02d08ca16dc4b2402daefe00dc01285330016030c01c9411005a0abc2db976b251a1ae434781aa805b00dc01c977f0a66504402d821b005a088c03e800b007500e62ef94ab0a6600dc03e977f00b60094013800b0e824b4c0cc8039045200fe0aa94c2806f14cc9f38025004e0424299800b006e528c020846502b500debb58025004e0424299800b006e00e6cc794c3033100debd2803180260242012c00b004a181c01b82af0a6601f401c802728fe011401f8031298612341b58202806301241278030807f01f401c8037055e002c01286070bbe14cc02d8295011a086c3968245049e16042c887ad044600ee5f78ddb19ae2dd201cc0250bbe14cc01d850908da00e201dc053007300e401b824d011500de00580250c0e51fc2ef853308ca16dca558737092900b60e88628804b0094299802d29865d54c798054805b14cc42e40258a66009c030802d001600fc01287408063000c01b83a308ea11ec07a8f44804b1fe4012402d805a0184299941125fe0abc01894c300fa18dc246869f00e22174c75808f1e4900c6299806100164bfc90382af009209340018243005a01dc0f2807503fe07f4299862708ae160401d84110e2a1cbc01884a480ef17c403b402d805a011612f82a4805b002c97f9207055e0184299802d009209341e18002805b002c97f920700c214cca088027052a530c03e83ad055e123403886370d3e189c2dd808f1e323d0c7a48ed9008a00b203bd40f0a11018697f8533049e189c2dd8055811e01f415797a50a66002c246836b1c4a004c6ed40278e76009a022c99700ee1a62013d7a50a66002c01396f7055e4f9cbc3800f0e66115cb068061060e01f4086807f0c4e504442e85810b7606f428385f101d2175c1d28997008a015203fd3e70266021c2eb98f30d320fb403bccd70c9d0186317862d0b020d32022ccd70d3100ee38d959680630c5c0ac4027806214cc00580270c2a182c9f3953b0ff600eca61808e807714cc2dd90b90c4e05f42ef8077013a57fc05940278ff6009c00584c10a66115cb068176804f00ec03e97a50a66002c31e86750ce21ccc22b87292c1a0c1c056817b004e02640b887c7041d00ee299862f0c5a16042ef87330a0d00c612f82ac804314cc9f3800b004219f4a9d80310212663c019d4c310d900c629980290436530c06a40218a664f9c00594150076470cace805302120fdc0df80c2802318dc17e87e31bb500360108033006200440058a450a6e02843759205001a1f42019c00f085600c4008800b09b219cc37a873b00661bac3e884fb030500ce2f485ef0bea178c0cf87d1005e1f2c03f8074806300c40f281e9006600840844033806200442fa800b0e66521c0884031802217d40188673015500c600780110bea17a42f785e30042291439c87d70722042433d83668043004404f80411365004621580bf09aa131c008857f0dea002c39d8733012a060c0a14011817e135437a8673099a0124008800b018a1cec01080c9006207a40bb4031801e14f425594930062076c0308143030607041aa4031808a00cc0968030818b02fc33984cd0092031490286f503ca0b9c362800b04861bcc39980d1095a1f42068d5972469031637580bf09aa0124005824f018a541c2b0863703b66652062c6eb0ed60312064c3c3005d02fe05f86eb019214dc902800b001a0316062802e819302fc02480c90dd61b0c27d939109861dac3c180cd24090326005802f001603161e187d1009e235a05fc011001602860b4802f0f9603041e1409590324864a9687d081070634c6f407f844e0252010c00b004200ba019c5bd119d00c699792350ab5008615383c2802300842f385ed09b2133c26b800b00220794375867b0cbe00cc14e807f095a003c52d82430de61f44018876b276e526a018c65f0cf61bac02080830f561b740669205085e1a5c01840838d8607aa03fc011006601fc38c86450cf61bac0f2858d026901fe008865f0d62133c26c87408063076c08980310b8e28a481390688067004414e801109f6136452d8033010618da019c01109f61bac010867f0e920d242ab82548023136402091df00221114005817f021e1f2a008c4d9008200848ef804900521d2433b800b29361dbc00880b103b5008626c84c9099e010426b857f017e161c2a58545006605940f480a100520124010949b00fe561a019c5450066481205fc4c909ae587c2fb40ad830204da046c0490529022600088d68103530c246401f80b24bfc2f09254803b016462d8059003a66c403e923100162fbc05782af031a02240118dd9027635bc92b87952d96032400f401daf4a2fbc02c82af003a074c62d86350b7601f400580ef015e02340408e1b0276332c38598051ae5023603e800b015a376a00ec05918b65e9431a807d17de002c07780af055e00746f580ad1bb10076157845f17de) (ReplayFast.packedGroup 6 0x4e05d80352ef100460018001001a37cc0058ddb004218d428b80bb04c200ec3a88042800f000c000800d1be6002c6ed80210c6a01f405d930525fe2dd41578cd71bda16bc0378517000e20541884009800a01f400880150012000c00094fb002500560018001003a009c00180011a1216dc0018001002a35dc00486312ff620f44668839117202bc31b818d31be123406e800b28ca1b142818ddb03a602ec0428308802b000c00080090022495c009c02d1b45004600180010039002600180010012007c6bb400980b201ac001800116ea0544057863700b216dc21591b91bb602ec0048ded0a7e517c41189d7103e172c0c9843307c6368c22e8989129203dc90d862331865d848d64009a77a0162001c003001218c4008809100b25194002400997de00540048bd50006003460680af0042519431b8635055e04ec03e401180222fba004c00917de495c00a400997de0024bac8014801300243188bdf032a000c5f78bc3000a0084005863517fe51942b782ae8013000c5f78005002665fc048400397de002404880030026075a001c0170005002600180090c62005e0e88004801306c40eb801717be000c5f78021001618d40048bfe802f0afc00280171786000c0e8863117de008400594fb0c6a2ffc0048bde802f000c5f783e1001a30340e880af00fa18c431b94a9107621f4010800b30da18d45ff848d0216530a006c61f0009000e002801700162ffc0108635015e18dc001800d17aa003c5e18b2100fa0c6c03680808007003c5e18b21001a2f540a88bef0006005c00c883b0042030431a98310c6100660068bd51642003c5e18bef002e02bc31b800310fa0c0c17d809b03a5000e5f7800f178600345ea83e11642005c09e80af0006109431b806708d5005e0188bee802b0244008c013000900360028bef0062007c0e9400989460f741c281b10b7601f428b80df0216582c41e88cd2ee2113c27a845d055e1c0497f952d0bc25aa4be387d70c1a234a003d2db1ffa51540b64005800e003c816807d0366001431b88d70fc6169400a85ff0012368c318910d0bfa1acc8f68011055e23cc0fb86210a3a3792004c1b3002a001c0029257009e35dc01294c30f71001e003800500121e24931929b001a005c000842b00b2006c6048bdf164218c4246813f00f9005e0028007001a1e2494d82af0012045c0d9842b00b207545ba84d1003615f42c0848d00e6005c3d387630ed2006424586452b2e521c2f085f1001e10641b7807d0886023c063803705d6051406b885b17b1006600487a70ed20d0c389858e802f00243d184b303f2017a006c42b309a1c643c480090e2608042598342800f03ec002c1b3000a0abc43b801500fa21dc03d818d053e1f44360800f13c60244031994301fe20ec9bd80b110fa02dcad9878526490016002852500f900162d1800701fe003400b807b034e00e4002800f13c61f44017887700d201d49a680b7012255ec9bd821d0ad21d9c35684a501b23792006c00d00f6005e00a8876801b001c07f86d3001a56cca7888ff1036003c4f1807d01ba53e2006c7d127221d4ca398121294221dc00a81d6800f168c00789e30fa2001cad98877053e00549f08c5b11ea4d3435480b72aca4e442d9875316b21b4a003c29f0fa2001c05b8073001a4f6447b801704da642436992db10ee00540b7814f18b5005e96d807302da04a443b400d8bfe21da003c00f13c605cc0484005943e1f8453440038146001c0528005001a033c001873f029a00bc29d82af08f2048c1488114800702940028003005e039c01f400d800a0032003c005000e003639e800c800f0014003800301da0294017853b00fa0abc03780330282036c026811e801b1cec0014007849e0122002c0a50082006403c8045005e010402482330032033c023800d0096008401f80050b6e14ec24e86930e81001601086bf025e185c0149207000a001c00b89cd0c3209d4a5e80a70c0e17dc0cd822e808f0ae416982d505b20b5c09881250232029c3658687109a58ca022c02f008201f400c810502be02a4023800d0a7600a2020c045331e133c020801923be01f405a815d02061a5c09c4045b31e00bc8dc80cb2409006602a86730e7a003439d801903ce0114bc380cd005e0144029816680ab116c022c057005d006600c800302f200bc00593e728fd006624680032986003400c82af240e00a40038041008a01540174045819e05540ab814d08f60112014d20729aa4ff401440198006530c006807d001e016c072815300320174002800701f2008411f81da80bb51fcbf792150cee00a202dc0032986003403e800f0032663ca3f805b00ba05540b181030202034a02ed7ef000e05d202dc0930159015600580572f0d014e03e800b017203cc04b404580ba03aa01fc73b009601f439f93e700161234a61824f0d8a1b0c01482af297a04d40aa810508ee048a01cc065011100de276850e806702f408d8479024d000e24c8003055d00b68dc8ddb17de316c013870b004604841f6800100fa06c401681d70366148ca78859b11e6041c8f68b7528d616fc93a8d76805b00842f98634804f008431a402598b6020c816402180fa00cc15780210e6e1ca2010c027004a002c016977f00660abc2db84650a661254a9d8677004100ce238803300b600da019c02d004a))) (q (ReplayFast.packedGroup 3 0x18d42f9807c800f01f40038003000200346f980090016376c05d80210c6a18dc0488631031a1a143858ccb004620ac45d812100ce37b4cab994d0a7e167c5ba8433251e16ec29d803d092e35dc22e80fc800f000c000800d1be600240058ddb004218d403e85170176128c2818091000e181c6f68011055e519429d81d116ea004c2198015098a1ba400b88cb2e36003e0078d08802f04ac03e92db11b205245ac848d0ea61b14a61802b049a126200ac003000237b4095800d1be600240058ddb004218d428b80bb0c6e024445d88bf118a231c96d88d9106a5c6c7f3814916b2655c6848d77091a5bb40c997671b45) (q (ReplayFast.packedGroup 1 0x40058ddb00fa145c05d80e12e36232446888b9103665342198011055e4a3c303930532ee2dd2008c947068d00363188005000600040058ddb0042) (ReplayFast.packedGroup 0 0x30002001c0028009001a02440108635001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39848 : (runProg 6 (evenMask 217) (s39848,get4 s39848 0) p39848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39848 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R (R Z7129 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z926,Z4520,Z926,Z926⟩,⟨Z1594,(R Z5171 u78 78),Z1594,Z1594⟩,⟨(R u45 Z2334 45),Z5799,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z3589,(R (R (R Z7360 u16 16) u28 28) u92 92),Z181⟩,⟨Z1100,(R (R Z4754 u72 72) u78 78),Z1100,Z1100⟩,⟨Z1862,Z5331,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6206,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3765,Z7533,Z357⟩,⟨Z1258,(R Z4882 u72 72),Z1258,Z1258⟩,⟨Z2035,(R Z5544 u96 96),Z2035,Z2035⟩,⟨Z2787,Z6789,Z2787,Z2787⟩⟩,⟨⟨(R Z612 u92 92),(R Z4122 u78 78),Z7783,(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R Z5027 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z5685 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3015 43),Z6940,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R Z7179 u16 16),(R u65 Z34 65)⟩,⟨Z971,(R (R (R Z4583 u62 62) u96 96) u126 126),Z971,Z971⟩,⟨(R Z1623 u96 96),(R Z5225 u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2457 u16 16),(R (R Z5835 u62 62) u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z7402,(R u65 Z226 65)⟩,⟨Z1131,(R (R Z4789 u72 72) u96 96),Z1131,Z1131⟩,⟨Z1890,(R Z5374 u96 96),Z1890,Z1890⟩,⟨(R Z2649 u56 56),(R (R Z6410 u28 28) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z459,Z3821,(R (R Z7595 u28 28) u92 92),Z459⟩,⟨Z1304,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1304,Z1304⟩,⟨Z2062,Z5576,Z2062,Z2062⟩,⟨(R u120 Z2822 120),(R (R Z6841 u28 28) u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1505,(R Z5067 u78 78),Z1505,Z1505⟩,⟨(R u43 Z2246 43),(R Z5714 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3080,Z6968,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R (R Z7253 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4676,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1755,(R (R Z5256 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z5862 u62 62) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3675,(R (R Z7446 u28 28) u92 92),Z269⟩,⟨Z1163,(R Z4833 u72 72),Z1163,Z1163⟩,⟨Z1964,(R (R Z5410 u62 62) u126 126),Z1964,Z1964⟩,⟨(R u120 Z2671 120),Z6594,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3962,(R (R Z7695 u28 28) u92 92),(R Z506 u78 78)⟩,⟨Z1338,Z4966,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5611 u96 96),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6863,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z755,(R (R Z4246 u62 62) u126 126),Z755,Z755⟩,⟨Z1525,(R Z5110 u78 78),Z1525,Z1525⟩,⟨(R u107 Z2278 107),(R (R Z5750 u62 62) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3153 u126 126),Z7007,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R Z7303 u16 16),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z4723 u62 62) u126 126),Z1064,Z1064⟩,⟨(R u43 Z1793 43),(R (R Z5283 u62 62) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),(R (R Z6062 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z310,Z3716,Z7479,Z310⟩,⟨(R u88 Z1182 88),(R Z4858 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1993,(R (R Z5508 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z6754 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R (R Z7752 u28 28) u92 92),(R u107 Z554 107)⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2204,Z5656,Z2204,Z2204⟩,⟨Z2975,Z6909,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4460,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z5147 u78 78),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z5769 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3274 64),(R Z7059 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R (R Z7134 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4546 u62 62) u126 126),Z931,Z931⟩,⟨Z1611,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1611,Z1611⟩,⟨(R u109 Z2357 109),Z5806,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3608,(R Z7365 u16 16),(R Z189 u72 72)⟩,⟨Z1104,(R (R Z4760 u72 72) u78 78),Z1104,Z1104⟩,⟨Z1873,(R Z5342 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R (R (R Z6256 u16 16) u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3774,Z7541,(R Z375 u16 16)⟩,⟨Z1278,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1278,Z1278⟩,⟨Z2044,(R (R (R Z5549 u62 62) u96 96) u126 126),Z2044,Z2044⟩,⟨(R Z2809 u56 56),Z6797,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4144 u78 78),Z7788,(R Z616 u92 92)⟩,⟨Z1477,Z5035,Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z5692,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3031 107),Z6944,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R (R Z7192 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z983,(R (R Z4616 u62 62) u126 126),Z983,Z983⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5233 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,Z5842,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R Z7413 u28 28) u92 92),(R u65 Z233 65)⟩,⟨(R u88 Z1135 88),(R Z4793 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1924 109),(R (R (R Z5380 u62 62) u96 96) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u56 56),(R (R Z6534 u28 28) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z471,Z3830,Z7600,Z471⟩,⟨Z1312,Z4925,Z1312,Z1312⟩,⟨Z2076,Z5585,Z2076,Z2076⟩,⟨Z2830,(R (R Z6845 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z694 u16 16),Z4206,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1510,(R Z5079 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2250 43),Z5722,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6994 u28 28) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7263,Z88⟩,⟨(R u88 Z1022 88),(R (R Z4688 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1770,Z5265,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z5872 u62 62) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3682,(R (R Z7450 u28 28) u92 92),Z292⟩,⟨Z1167,(R (R Z4839 u72 72) u96 96),Z1167,Z1167⟩,⟨Z1976,(R (R Z5429 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2681,Z6658,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u78 78),(R Z3984 u72 72),(R (R Z7733 u28 28) u92 92),(R Z511 u78 78)⟩,⟨Z1342,(R (R Z4977 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5624,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z6874,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z773,Z4272,Z773,Z773⟩,⟨Z1533,(R (R Z5117 u78 78) u96 96),Z1533,Z1533⟩,⟨(R u45 Z2301 45),(R Z5754 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,Z7012,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z146,Z3543,(R Z7316 u16 16),Z146⟩,⟨Z1070,(R (R Z4730 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u107 Z1819 107),Z5291,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6074,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z323,Z3733,Z7492,Z323⟩,⟨Z1187,(R (R Z4863 u72 72) u96 96),Z1187,Z1187⟩,⟨Z2000,Z5521,Z2000,Z2000⟩,⟨Z2734,(R Z6765 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z559,(R Z4084 u96 96),(R (R Z7763 u28 28) u92 92),Z559⟩,⟨(R Z1383 u28 28),(R Z5012 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),(R (R Z5661 u62 62) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2987,(R Z6919 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R (R Z5151 u78 78) u96 96),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z5774 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7139,(R u65 Z25 65)⟩,⟨Z941,(R Z4556 u96 96),Z941,Z941⟩,⟨Z1615,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5815,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R Z7373 u16 16),(R Z193 u72 72)⟩,⟨Z1114,(R (R Z4767 u72 72) u78 78),Z1114,Z1114⟩,⟨Z1881,(R (R Z5361 u62 62) u126 126),Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z6298,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,Z7558,(R u1 Z414 1)⟩,⟨Z1283,(R (R (R Z4901 u62 62) u72 72) u126 126),Z1283,Z1283⟩,⟨Z2049,(R (R Z5564 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2813,(R (R Z6808 u28 28) u92 92),Z2813,Z2813⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4152 u78 78) u96 96),Z7803,(R u45 Z627 45)⟩,⟨Z1490,(R (R Z5045 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5697,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),Z6951,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R (R Z7217 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z988,Z4632,Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5245 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z5850 u62 62) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3653,Z7418,Z247⟩,⟨Z1139,(R Z4798 u72 72),Z1139,Z1139⟩,⟨(R u109 Z1936 109),Z5387,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2661 120),(R (R Z6554 u28 28) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z478,Z3861,Z7607,Z478⟩,⟨Z1316,Z4938,Z1316,Z1316⟩,⟨(R u120 Z2081 120),(R Z5598 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2867 120),Z6851,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨Z1516,(R Z5087 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2270 107),(R (R Z5730 u62 62) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R (R Z6998 u28 28) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7293 u16 16),(R u1 Z104 1)⟩,⟨Z1031,(R (R Z4701 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1776,(R Z5269 u96 96),Z1776,Z1776⟩,⟨(R u113 Z2518 113),Z5994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3688,Z7455,(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1173 u24 24),(R Z4846 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1984,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1984,Z1984⟩,⟨(R u49 Z2694 49),Z6722,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4020 u72 72),(R (R Z7737 u28 28) u92 92),(R u43 Z522 43)⟩,⟨Z1352,Z4982,Z1352,Z1352⟩,⟨Z2176,Z5635,Z2176,Z2176⟩,⟨Z2942,Z6886,Z2942,Z2942⟩⟩,⟨⟨Z810,(R (R Z4362 u62 62) u126 126),Z810,Z810⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5127 u78 78),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2308 45),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3255,Z7024,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,Z3560,(R (R (R Z7343 u16 16) u28 28) u92 92),Z160⟩,⟨Z1083,(R Z4740 u72 72),Z1083,Z1083⟩,⟨Z1837,Z5300,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6086,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z344,Z3756,(R (R Z7522 u28 28) u92 92),Z344⟩,⟨Z1200,(R Z4868 u72 72),Z1200,Z1200⟩,⟨Z2017,(R (R Z5530 u62 62) u126 126),Z2017,Z2017⟩,⟨(R Z2759 u62 62),(R Z6770 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4092,Z7771,(R (R Z588 u16 16) u28 28)⟩,⟨Z1398,(R Z5016 u96 96),Z1398,Z1398⟩,⟨(R u43 Z2218 43),(R Z5665 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2994 u126 126),(R Z6925 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z895,Z4492,Z895,Z895⟩,⟨Z1585,(R (R Z5156 u78 78) u96 96),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z5780 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,Z7146,(R u65 Z29 65)⟩,⟨Z960,(R Z4572 u96 96),Z960,Z960⟩,⟨(R Z1619 u96 96),Z5207,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5822,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R Z7386 u16 16),(R u1 Z206 1)⟩,⟨(R u88 Z1124 88),(R Z4783 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1886,Z5368,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6334,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,(R (R Z7591 u28 28) u92 92),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z4911 u78 78) u96 96),Z1292,Z1292⟩,⟨Z2054,(R (R Z5570 u62 62) u126 126),Z2054,Z2054⟩,⟨(R u120 Z2818 120),Z6813,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4162 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1497,Z5055,Z1497,Z1497⟩,⟨Z2242,(R (R Z5707 u62 62) u126 126),Z2242,Z2242⟩,⟨Z3047,Z6963,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R (R Z7248 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z999,Z4647,Z999,Z999⟩,⟨Z1744,Z5249,Z1744,Z1744⟩,⟨(R u49 Z2505 49),(R (R Z5855 u62 62) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3670,Z7435,Z261⟩,⟨Z1148,(R Z4823 u72 72),Z1148,Z1148⟩,⟨Z1955,Z5398,Z1955,Z1955⟩,⟨(R u120 Z2666 120),Z6582,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z499,Z3880,(R (R Z7688 u28 28) u92 92),Z499⟩,⟨Z1326,Z4949,Z1326,Z1326⟩,⟨(R u120 Z2089 120),Z5607,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6856,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z749 u16 16),Z4236,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1520,(R Z5103 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2274 107),(R (R Z5736 u62 62) u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3145 109),Z7003,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7299 u16 16),(R u65 Z118 65)⟩,⟨Z1044,Z4706,Z1044,Z1044⟩,⟨Z1781,(R Z5274 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6037 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z304,Z3710,Z7459,Z304⟩,⟨(R u88 Z1178 88),(R Z4850 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1988,(R (R Z5497 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z6726,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4044 u62 62) u72 72) u126 126),(R (R Z7742 u28 28) u92 92),(R u107 Z545 107)⟩,⟨(R Z1356 u92 92),Z4990,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2200,(R (R Z5650 u62 62) u126 126),Z2200,Z2200⟩,⟨Z2956,Z6895,Z2956,Z2956⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z4380,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1573,(R (R Z5138 u78 78) u96 96),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z5765 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3262 u128 128),(R Z7037 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3572,(R (R (R Z7355 u16 16) u28 28) u92 92),Z164⟩,⟨Z1091,(R (R (R Z4749 u62 62) u72 72) u126 126),Z1091,Z1091⟩,⟨Z1853,Z5311,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6136,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3761,(R (R Z7527 u28 28) u92 92),(R Z349 u72 72)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4875 u72 72),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z2022,Z5539,Z2022,Z2022⟩,⟨(R u120 Z2772 120),Z6780,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z593,Z4112,Z7777,Z593⟩,⟨(R Z1407 u92 92),Z5021,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5671 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2998 u126 126),Z6933,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z908,(R (R Z4508 u62 62) u126 126),Z908,Z908⟩,⟨Z1589,(R Z5164 u78 78),Z1589,Z1589⟩,⟨Z2329,(R (R (R Z5788 u62 62) u96 96) u126 126),Z2329,Z2329⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R (R Z7131 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z927,Z4524,Z927,Z927⟩,⟨Z1598,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1598,Z1598⟩,⟨(R u45 Z2336 45),(R (R Z5800 u62 62) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3591,(R Z7362 u16 16),Z182⟩,⟨Z1101,(R (R Z4757 u72 72) u78 78),Z1101,Z1101⟩,⟨Z1863,Z5335,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6218,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3769,Z7534,Z360⟩,⟨Z1266,(R Z4886 u72 72),Z1266,Z1266⟩,⟨Z2038,(R Z5545 u96 96),Z2038,Z2038⟩,⟨Z2801,Z6790,Z2801,Z2801⟩⟩,⟨⟨Z613,(R Z4124 u78 78),Z7784,Z613⟩,⟨Z1412,Z5028,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z5686,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3016 43),Z6941,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7180 u16 16),Z35⟩,⟨Z979,(R (R (R Z4584 u62 62) u96 96) u126 126),Z979,Z979⟩,⟨(R u64 Z1629 64),Z5229,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2476,Z5836,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z227 65),Z3633,Z7403,(R u65 Z227 65)⟩,⟨(R u88 Z1132 88),(R Z4790 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1892 45),(R Z5375 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u56 56),Z6434,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z463,Z3823,Z7597,Z463⟩,⟨Z1305,(R Z4920 u78 78),Z1305,Z1305⟩,⟨Z2064,Z5578,Z2064,Z2064⟩,⟨(R u120 Z2823 120),(R (R Z6842 u28 28) u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z688,(R (R (R Z4183 u62 62) u78 78) u126 126),Z688,Z688⟩,⟨Z1506,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3092,(R (R Z6982 u28 28) u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7255 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),(R (R Z4685 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1756,Z5257,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z5866 u62 62) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3677,(R (R Z7447 u28 28) u92 92),Z270⟩,⟨Z1164,(R Z4835 u72 72),Z1164,Z1164⟩,⟨Z1965,Z5411,Z1965,Z1965⟩,⟨(R u120 Z2672 120),Z6630,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3976 u72 72),Z7697,(R Z507 u78 78)⟩,⟨Z1339,(R Z4969 u96 96),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5615 u62 62) u96 96) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z6864,Z2893,Z2893⟩⟩,⟨⟨Z756,(R (R Z4248 u62 62) u126 126),Z756,Z756⟩,⟨Z1527,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1527,Z1527⟩,⟨(R u45 Z2298 45),Z5751,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R Z7304 u16 16),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z4724 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1807,Z5284,Z1807,Z1807⟩,⟨(R u49 Z2529 49),Z6066,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z320,Z3719,Z7480,Z320⟩,⟨(R u88 Z1183 88),(R (R Z4859 u72 72) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1994,(R Z5511 u96 96),Z1994,Z1994⟩,⟨(R u113 Z2725 113),Z6755,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4074,(R (R Z7754 u28 28) u92 92),(R u107 Z556 107)⟩,⟨Z1371,Z5007,Z1371,Z1371⟩,⟨Z2205,Z5657,Z2205,Z2205⟩,⟨Z2976,Z6910,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4462 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R (R Z5148 u78 78) u96 96),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z5771 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3283 64),(R Z7064 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R (R Z7135 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4547 u62 62) u126 126),Z932,Z932⟩,⟨Z1612,(R Z5182 u78 78),Z1612,Z1612⟩,⟨(R u109 Z2360 109),(R (R Z5809 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3609,(R Z7366 u16 16),(R Z190 u72 72)⟩,⟨Z1105,(R (R Z4761 u72 72) u78 78),Z1105,Z1105⟩,⟨Z1875,(R (R Z5350 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z6258 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3793,Z7542,(R (R Z377 u16 16) u24 24)⟩,⟨Z1279,(R Z4895 u72 72),Z1279,Z1279⟩,⟨Z2046,(R Z5550 u96 96),Z2046,Z2046⟩,⟨(R Z2810 u56 56),Z6798,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4146 u78 78),Z7791,(R Z617 u92 92)⟩,⟨Z1487,(R (R Z5040 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2234 107),Z5693,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3033 107),Z6946,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,Z7193,(R u1 Z41 1)⟩,⟨Z984,Z4620,Z984,Z984⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5234,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2484 u128 128),Z5844,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,Z7414,(R u65 Z237 65)⟩,⟨(R u88 Z1136 88),(R Z4794 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1925 109),(R Z5381 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u56 56),(R (R Z6542 u28 28) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z472,Z3842,Z7601,Z472⟩,⟨Z1313,(R Z4927 u96 96),Z1313,Z1313⟩,⟨Z2077,(R (R Z5586 u62 62) u126 126),Z2077,Z2077⟩,⟨Z2831,Z6848,Z2831,Z2831⟩⟩,⟨⟨(R Z695 u16 16),Z4208,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1513,(R Z5080 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2251 43),(R (R Z5723 u62 62) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3102 u92 92),(R (R Z6995 u28 28) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7266,(R u1 Z89 1)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨Z1771,(R (R Z5266 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z5953,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3683,(R (R Z7451 u28 28) u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1168,(R Z4840 u72 72),Z1168,Z1168⟩,⟨Z1979,(R (R Z5441 u62 62) u126 126),Z1979,Z1979⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,(R Z4004 u72 72),(R (R Z7734 u28 28) u92 92),Z512⟩,⟨Z1343,Z4978,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5629,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6875,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z774,(R (R Z4306 u62 62) u126 126),Z774,Z774⟩,⟨Z1536,(R Z5124 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2305 45),(R Z5755 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3248,Z7016,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z152,Z3553,(R (R (R Z7322 u16 16) u28 28) u92 92),Z152⟩,⟨Z1076,(R (R Z4731 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1827 107),Z5295,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6077,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3735,Z7493,Z340⟩,⟨Z1188,(R (R Z4865 u72 72) u96 96),Z1188,Z1188⟩,⟨Z2006,(R Z5522 u96 96),Z2006,Z2006⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6766 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z565,Z4086,(R (R Z7764 u28 28) u92 92),Z565⟩,⟨(R Z1384 u28 28),(R Z5013 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2213 43),Z5662,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2988,(R (R (R Z6922 u16 16) u28 28) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R (R Z5152 u78 78) u96 96),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z5776 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,Z7140,(R u65 Z26 65)⟩,⟨Z953,(R Z4560 u96 96),Z953,Z953⟩,⟨Z1616,Z5196,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5816 u62 62) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z194,Z3614,(R Z7375 u16 16),Z194⟩,⟨Z1115,(R (R Z4774 u72 72) u96 96),Z1115,Z1115⟩,⟨Z1882,Z5362,Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R (R Z6310 u28 28) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3800,(R (R Z7578 u28 28) u92 92),(R u1 Z423 1)⟩,⟨Z1284,(R Z4902 u72 72),Z1284,Z1284⟩,⟨Z2050,Z5565,Z2050,Z2050⟩,⟨(R u120 Z2815 120),Z6809,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4154 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1493,Z5046,Z1493,Z1493⟩,⟨(R u107 Z2239 107),(R (R Z5700 u62 62) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),Z6953,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R (R Z7238 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z1731,Z5246,Z1731,Z1731⟩,⟨(R u49 Z2491 49),Z5851,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3654,Z7419,Z249⟩,⟨Z1140,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1140,Z1140⟩,⟨Z1939,(R (R Z5388 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2662,(R (R Z6557 u28 28) u92 92),Z2662,Z2662⟩⟩,⟨⟨Z488,Z3866,Z7608,Z488⟩,⟨Z1317,Z4941,Z1317,Z1317⟩,⟨(R u120 Z2083 120),Z5603,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6852,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4222,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,(R Z5090 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2271 107),Z5731,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3119 45),(R (R Z6999 u28 28) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R Z7294 u16 16),(R u65 Z115 65)⟩,⟨(R u88 Z1034 88),(R (R Z4702 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1778,(R Z5270 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z5996,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3691,Z7456,(R Z298 u78 78)⟩,⟨(R u88 Z1175 88),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1985,(R (R Z5479 u62 62) u126 126),Z1985,Z1985⟩,⟨(R u49 Z2700 49),Z6723,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4032 u72 72),(R (R Z7738 u28 28) u92 92),(R u43 Z531 43)⟩,⟨Z1353,Z4984,Z1353,Z1353⟩,⟨Z2177,(R (R Z5636 u62 62) u126 126),Z2177,Z2177⟩,⟨Z2946,Z6888,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z4364 u62 62) u126 126),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5128 u78 78) u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2309 45),(R Z5760 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3258 u128 128),Z7027,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3566,(R Z7344 u16 16),Z161⟩,⟨Z1088,(R (R Z4741 u72 72) u96 96),Z1088,Z1088⟩,⟨Z1844,(R (R Z5301 u62 62) u126 126),Z1844,Z1844⟩,⟨(R u113 Z2554 113),Z6094,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z346,Z3758,(R (R Z7523 u28 28) u92 92),Z346⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4870 u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2018,Z5531,Z2018,Z2018⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6775 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4094,Z7772,(R (R Z590 u16 16) u28 28)⟩,⟨Z1399,(R Z5018 u96 96),Z1399,Z1399⟩,⟨(R u43 Z2219 43),(R Z5666 u96 96),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2995 u126 126),(R Z6926 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z901,Z4494,Z901,Z901⟩,⟨Z1586,(R Z5157 u78 78),Z1586,Z1586⟩,⟨(R u109 Z2326 109),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R (R Z7097 u28 28) u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,Z7159,(R u65 Z30 65)⟩,⟨Z967,(R Z4580 u96 96),Z967,Z967⟩,⟨(R Z1620 u96 96),(R (R Z5220 u62 62) u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5826 u62 62) u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R Z7388 u16 16),(R u1 Z207 1)⟩,⟨(R u88 Z1125 88),(R Z4785 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1887,(R (R Z5371 u62 62) u126 126),Z1887,Z1887⟩,⟨Z2626,(R (R Z6361 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R (R Z7592 u28 28) u92 92),(R u65 Z440 65)⟩,⟨Z1293,(R Z4912 u78 78),Z1293,Z1293⟩,⟨Z2056,Z5571,Z2056,Z2056⟩,⟨(R u120 Z2819 120),Z6814,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4166 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1498,(R (R Z5056 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2243 43),(R Z5708 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,Z6965,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R (R Z7249 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z1005,Z4648,Z1005,Z1005⟩,⟨Z1749,Z5250,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z5856,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3671,Z7442,Z262⟩,⟨Z1159,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1159,Z1159⟩,⟨Z1956,Z5400,Z1956,Z1956⟩,⟨(R u120 Z2667 120),Z6586,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z500,Z3881,(R (R Z7691 u28 28) u92 92),Z500⟩,⟨Z1327,(R (R Z4950 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u120 Z2092 120),(R Z5608 u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6857,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z750,Z4241,Z750,Z750⟩,⟨Z1521,(R Z5104 u78 78),Z1521,Z1521⟩,⟨(R u107 Z2275 107),Z5740,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3147 109),Z7004,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,(R Z7300 u16 16),(R u65 Z125 65)⟩,⟨Z1045,Z4708,Z1045,Z1045⟩,⟨Z1782,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6038 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z307,Z3712,Z7464,Z307⟩,⟨(R u88 Z1179 88),(R Z4854 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1990,(R (R Z5501 u62 62) u126 126),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z6732 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4048 u72 72),(R (R Z7744 u28 28) u92 92),(R u107 Z547 107)⟩,⟨(R Z1357 u92 92),(R Z4992 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2201,(R (R Z5652 u62 62) u126 126),Z2201,Z2201⟩,⟨Z2960,Z6897,Z2960,Z2960⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z4382 u96 96),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1574,(R Z5140 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2313 109),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R (R Z7043 u28 28) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3574,(R (R (R Z7356 u16 16) u28 28) u92 92),Z165⟩,⟨Z1093,(R Z4750 u72 72),Z1093,Z1093⟩,⟨Z1856,(R (R Z5312 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6170 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3762,(R (R Z7529 u28 28) u92 92),(R Z350 u72 72)⟩,⟨Z1254,(R Z4878 u72 72),Z1254,Z1254⟩,⟨Z2026,(R (R Z5540 u62 62) u126 126),Z2026,Z2026⟩,⟨(R u120 Z2773 120),(R (R Z6783 u28 28) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z596,(R (R Z4114 u62 62) u126 126),Z7778,Z596⟩,⟨(R Z1408 u92 92),Z5023,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z5678 u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(R (R Z6936 u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z920,Z4512,Z920,Z920⟩,⟨Z1590,(R Z5167 u78 78),Z1590,Z1590⟩,⟨(R u45 Z2330 45),Z5793,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7118 u28 28) u92 92),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R Z7132 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z929,Z4532,Z929,Z929⟩,⟨Z1609,(R Z5177 u78 78),Z1609,Z1609⟩,⟨(R u45 Z2338 45),Z5804,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3593,(R Z7363 u16 16),Z187⟩,⟨Z1102,(R (R (R Z4758 u72 72) u78 78) u96 96),Z1102,Z1102⟩,⟨Z1869,(R (R Z5338 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2587 49),Z6226,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z3771,Z7535,Z366⟩,⟨Z1270,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1270,Z1270⟩,⟨Z2041,(R Z5546 u96 96),Z2041,Z2041⟩,⟨Z2804,Z6793,Z2804,Z2804⟩⟩,⟨⟨(R Z614 u92 92),(R Z4130 u78 78),Z7785,(R Z614 u92 92)⟩,⟨Z1466,Z5033,Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z5690,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),Z6942,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R Z7182 u16 16),(R u1 Z36 1)⟩,⟨Z980,(R Z4586 u96 96),Z980,Z980⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),Z5230,(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨Z2479,(R (R Z5837 u62 62) u126 126),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z231 65),Z3635,Z7405,(R u65 Z231 65)⟩,⟨(R u88 Z1133 88),(R Z4791 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1913,(R Z5376 u96 96),Z1913,Z1913⟩,⟨(R Z2651 u56 56),(R (R Z6494 u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z466,Z3824,Z7598,Z466⟩,⟨Z1306,Z4923,Z1306,Z1306⟩,⟨Z2067,(R (R Z5579 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2827,(R (R Z6843 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1507,(R Z5077 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2248 43),(R Z5716 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3099 u128 128),(R (R Z6992 u28 28) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7257,(R u65 Z70 65)⟩,⟨Z1018,(R (R Z4686 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1768,(R Z5258 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z5867,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z272,Z3679,(R (R Z7448 u28 28) u92 92),Z272⟩,⟨Z1165,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1165,Z1165⟩,⟨Z1967,(R (R Z5415 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u120 Z2673 120),Z6638,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z3978 u72 72) u78 78),Z7702,(R Z508 u78 78)⟩,⟨Z1340,Z4970,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5616 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z6865,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z758,Z4250,Z758,Z758⟩,⟨Z1530,(R Z5114 u78 78),Z1530,Z1530⟩,⟨(R u45 Z2299 45),(R (R Z5752 u62 62) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3213 64),Z7010,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z139,Z3540,(R (R (R Z7310 u16 16) u28 28) u92 92),Z139⟩,⟨Z1067,Z4728,Z1067,Z1067⟩,⟨(R u107 Z1815 107),Z5289,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6069,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z321,Z3721,Z7483,Z321⟩,⟨(R u88 Z1184 88),(R (R Z4860 u72 72) u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1995,Z5516,Z1995,Z1995⟩,⟨(R u113 Z2726 113),Z6756,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4080,(R (R Z7755 u28 28) u92 92),(R u107 Z557 107)⟩,⟨(R Z1381 u28 28),(R (R Z5010 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,Z5658,Z2206,Z2206⟩,⟨Z2982,(R Z6917 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4464 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,(R (R Z5149 u78 78) u96 96),Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7137,(R u65 Z23 65)⟩,⟨Z933,(R (R Z4548 u62 62) u126 126),Z933,Z933⟩,⟨Z1613,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1613,Z1613⟩,⟨(R (R Z2381 u78 78) u126 126),Z5810,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z191,Z3610,(R Z7367 u16 16),Z191⟩,⟨Z1112,(R (R Z4765 u72 72) u78 78),Z1112,Z1112⟩,⟨Z1879,Z5351,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z6266 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3794,Z7552,(R (R Z378 u16 16) u24 24)⟩,⟨Z1280,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1280,Z1280⟩,⟨Z2047,(R (R Z5557 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2811 u56 56),Z6802,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4148 u78 78),Z7797,(R u45 Z622 45)⟩,⟨Z1488,Z5041,Z1488,Z1488⟩,⟨(R u107 Z2235 107),Z5695,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3035 107),(R (R Z6949 u28 28) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z7200,(R u1 Z42 1)⟩,⟨Z985,Z4626,Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5237 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u128 128),(R (R Z5845 u62 62) u126 126),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,Z7415,(R u65 Z239 65)⟩,⟨(R u88 Z1137 88),(R Z4796 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1930 109),Z5384,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2659 120),(R (R Z6550 u28 28) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z475,Z3854,Z7602,Z475⟩,⟨Z1314,Z4930,Z1314,Z1314⟩,⟨(R u120 Z2078 120),(R Z5588 u96 96),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2833,Z6849,Z2833,Z2833⟩⟩,⟨⟨Z696,(R Z4214 u96 96),Z696,Z696⟩,⟨Z1514,(R Z5083 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2252 43),Z5724,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6996 u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,Z7272,(R u1 Z91 1)⟩,⟨(R u88 Z1027 88),Z4698,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1774,Z5267,Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z5962,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3684,Z7453,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1171 u24 24),(R Z4841 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1981,(R (R Z5452 u62 62) u126 126),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z6715 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4012 u72 72) u96 96),(R (R Z7735 u28 28) u92 92),(R u43 Z516 43)⟩,⟨Z1350,Z4979,Z1350,Z1350⟩,⟨Z2155,(R (R Z5630 u62 62) u126 126),Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z6884,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z775,(R (R Z4308 u62 62) u126 126),Z775,Z775⟩,⟨Z1550,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1550,Z1550⟩,⟨(R u45 Z2306 45),(R Z5756 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3250,Z7022,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z158,Z3557,(R Z7323 u16 16),Z158⟩,⟨Z1077,(R (R Z4732 u62 62) u126 126),Z1077,Z1077⟩,⟨(R u107 Z1828 107),(R (R Z5296 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6078,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z341,Z3737,Z7496,Z341⟩,⟨Z1190,(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),Z1190,Z1190⟩,⟨Z2008,Z5527,Z2008,Z2008⟩,⟨(R Z2757 u56 56),(R Z6768 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4088,Z7769,(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),(R Z5014 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2214 43),(R Z5663 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2992,(R Z6923 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z883,Z4480,Z883,Z883⟩,⟨Z1583,(R (R Z5154 u78 78) u96 96),Z1583,Z1583⟩,⟨(R u109 Z2323 109),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R (R Z7085 u28 28) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z7141,(R u65 Z27 65)⟩,⟨Z954,(R Z4566 u96 96),Z954,Z954⟩,⟨Z1617,(R Z5198 u96 96),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5820,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R Z7379 u16 16),(R u1 Z195 1)⟩,⟨(R u88 Z1122 88),(R Z4781 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1884,(R Z5363 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z6312 u28 28) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z429,Z3810,(R (R Z7588 u28 28) u92 92),Z429⟩,⟨Z1286,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1286,Z1286⟩,⟨Z2051,Z5566,Z2051,Z2051⟩,⟨(R u120 Z2816 120),Z6810,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4156 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,(R (R Z5049 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2240 107),Z5701,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R (R Z6961 u28 28) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,Z7239,(R u65 Z62 65)⟩,⟨Z992,(R (R Z4644 u62 62) u126 126),Z992,Z992⟩,⟨Z1742,Z5247,Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R Z5852 u62 62) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z251,Z3656,Z7420,Z251⟩,⟨Z1141,(R (R Z4816 u72 72) u96 96),Z1141,Z1141⟩,⟨Z1943,Z5392,Z1943,Z1943⟩,⟨Z2663,(R (R Z6562 u28 28) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z489,Z3868,Z7619,Z489⟩,⟨Z1324,(R Z4942 u96 96),Z1324,Z1324⟩,⟨Z2086,Z5605,Z2086,Z2086⟩,⟨(R u120 Z2872 120),Z6853,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4224,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2272 107),Z5732,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),Z7001,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R (R (R Z7297 u16 16) u28 28) u92 92),(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),(R (R Z4703 u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1779,(R Z5271 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z5997,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3707,Z7457,(R (R Z299 u72 72) u78 78)⟩,⟨(R u88 Z1176 88),(R Z4848 u72 72),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1986,(R (R Z5486 u62 62) u126 126),Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z6724,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4040 u72 72),(R (R Z7739 u28 28) u92 92),(R u43 Z532 43)⟩,⟨(R Z1354 u92 92),Z4986,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2178,(R (R Z5641 u62 62) u126 126),Z2178,Z2178⟩,⟨Z2949,(R (R Z6891 u28 28) u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4376,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z5136 u62 62) u78 78) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2310 45),(R Z5761 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3260 u128 128),Z7031,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z162,Z3569,(R (R (R Z7353 u16 16) u28 28) u92 92),Z162⟩,⟨Z1089,(R Z4745 u72 72),Z1089,Z1089⟩,⟨Z1849,(R (R Z5305 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z6129 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,(R (R Z7525 u28 28) u92 92),(R Z347 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4873 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2020,(R Z5532 u96 96),Z2020,Z2020⟩,⟨(R u120 Z2763 120),(R Z6776 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4100,Z7773,(R (R Z591 u16 16) u28 28)⟩,⟨Z1401,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1401,Z1401⟩,⟨(R u43 Z2222 43),(R Z5667 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2996,(R Z6928 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z905,Z4496,Z905,Z905⟩,⟨Z1587,(R Z5158 u78 78),Z1587,Z1587⟩,⟨(R u109 Z2327 109),(R Z5782 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3327,Z7098,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3401,Z7161,(R u65 Z31 65)⟩,⟨Z969,(R (R (R Z4581 u62 62) u96 96) u126 126),Z969,Z969⟩,⟨(R Z1621 u96 96),Z5223,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5829,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R Z7392 u16 16),(R u65 Z221 65)⟩,⟨Z1127,(R Z4787 u72 72),Z1127,Z1127⟩,⟨Z1888,Z5372,Z1888,Z1888⟩,⟨Z2628,(R (R Z6364 u28 28) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),Z3818,(R (R Z7593 u28 28) u92 92),(R u65 Z449 65)⟩,⟨Z1301,(R Z4913 u78 78),Z1301,Z1301⟩,⟨Z2058,Z5574,Z2058,Z2058⟩,⟨(R u120 Z2820 120),(R (R Z6839 u28 28) u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4168 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1499,(R Z5057 u78 78),Z1499,Z1499⟩,⟨(R u43 Z2244 43),(R Z5709 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3063 64),Z6966,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R (R Z7250 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R (R Z1010 u24 24) u28 28),(R (R Z4666 u62 62) u126 126),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1752,Z5252,Z1752,Z1752⟩,⟨(R u113 Z2507 113),(R (R Z5860 u62 62) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3672,(R (R Z7444 u28 28) u92 92),Z263⟩,⟨Z1160,(R Z4825 u72 72),Z1160,Z1160⟩,⟨Z1959,(R (R Z5401 u62 62) u126 126),Z1959,Z1959⟩,⟨Z2668,Z6588,Z2668,Z2668⟩⟩,⟨⟨Z501,Z3884,(R (R Z7692 u28 28) u92 92),Z501⟩,⟨(R Z1330 u28 28),Z4951,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2097 u72 72),(R Z5609 u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6858,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z752,Z4243,Z752,Z752⟩,⟨Z1522,(R (R Z5105 u78 78) u96 96),Z1522,Z1522⟩,⟨(R u107 Z2276 107),(R (R Z5741 u62 62) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3150 109),Z7005,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z7301 u16 16),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z4721 u62 62) u126 126),Z1046,Z1046⟩,⟨Z1784,(R Z5276 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3713,Z7474,Z308⟩,⟨(R u88 Z1180 88),(R Z4856 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1991,Z5502,Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R (R Z6738 u28 28) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4050 u78 78),(R (R Z7748 u28 28) u92 92),(R u107 Z548 107)⟩,⟨Z1358,(R (R Z5000 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2202,(R Z5653 u96 96),Z2202,Z2202⟩,⟨Z2962,(R (R Z6907 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4414 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z5145 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z5767 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3270 64),(R Z7053 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z176,Z3575,(R (R (R Z7357 u16 16) u28 28) u92 92),Z176⟩,⟨Z1094,(R (R Z4751 u72 72) u78 78),Z1094,Z1094⟩,⟨Z1858,(R (R Z5325 u62 62) u126 126),Z1858,Z1858⟩,⟨Z2574,(R (R Z6194 u28 28) u92 92),Z2574,Z2574⟩⟩,⟨⟨(R Z351 u72 72),Z3763,Z7531,(R Z351 u72 72)⟩,⟨Z1255,(R Z4880 u72 72),Z1255,Z1255⟩,⟨Z2028,Z5541,Z2028,Z2028⟩,⟨(R u120 Z2776 120),Z6784,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z602,(R (R Z4116 u62 62) u126 126),Z7779,Z602⟩,⟨(R Z1409 u92 92),Z5024,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z5679,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),Z6937,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z923,(R Z4514 u96 96),Z923,Z923⟩,⟨Z1591,(R Z5169 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R (R Z5794 u62 62) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z7119,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R (R Z7133 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z930,(R (R Z4545 u62 62) u126 126),Z930,Z930⟩,⟨Z1610,(R Z5180 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2356 109),(R (R Z5805 u62 62) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3595,(R Z7364 u16 16),(R Z188 u72 72)⟩,⟨Z1103,(R (R Z4759 u72 72) u78 78),Z1103,Z1103⟩,⟨Z1870,Z5339,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R (R (R Z6254 u16 16) u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,Z7536,(R (R Z374 u16 16) u24 24)⟩,⟨Z1275,(R Z4888 u72 72),Z1275,Z1275⟩,⟨Z2043,(R Z5548 u96 96),Z2043,Z2043⟩,⟨Z2807,(R (R Z6796 u28 28) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z615 u92 92),(R Z4142 u78 78),Z7787,(R Z615 u92 92)⟩,⟨Z1471,(R (R Z5034 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R (R Z5691 u62 62) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),Z6943,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7191,(R u1 Z38 1)⟩,⟨Z982,Z4600,Z982,Z982⟩,⟨Z1678,Z5232,Z1678,Z1678⟩,⟨(R Z2482 u128 128),(R (R Z5841 u62 62) u126 126),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7408,(R u65 Z232 65)⟩,⟨(R u88 Z1134 88),(R Z4792 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1918 109),(R Z5377 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,Z6506,Z2652,Z2652⟩⟩,⟨⟨Z469,Z3825,Z7599,Z469⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R Z2072 u56 56),(R (R Z5584 u62 62) u126 126),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2828,(R (R Z6844 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z693 u16 16),Z4190,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1509,(R (R Z5078 u78 78) u96 96),Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z5719,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6993 u28 28) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z7259,(R u65 Z71 65)⟩,⟨(R u88 Z1021 88),(R (R Z4687 u62 62) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1769,Z5262,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R (R Z5868 u62 62) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3680,(R (R Z7449 u28 28) u92 92),Z283⟩,⟨Z1166,(R Z4837 u72 72),Z1166,Z1166⟩,⟨Z1975,(R (R Z5417 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2674,Z6646,Z2674,Z2674⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z3980 u72 72) u78 78),Z7703,(R Z510 u78 78)⟩,⟨Z1341,Z4972,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5623 u62 62) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z6869,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z772,Z4252,Z772,Z772⟩,⟨Z1531,(R Z5116 u78 78),Z1531,Z1531⟩,⟨(R u45 Z2300 45),(R Z5753 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3220 64),Z7011,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z141,Z3542,(R Z7311 u16 16),Z141⟩,⟨Z1068,(R (R Z4729 u62 62) u126 126),Z1068,Z1068⟩,⟨(R u107 Z1818 107),(R (R Z5290 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6073,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z322,Z3724,(R (R Z7491 u28 28) u92 92),Z322⟩,⟨Z1186,(R (R Z4861 u72 72) u96 96),Z1186,Z1186⟩,⟨Z1996,(R (R Z5519 u62 62) u126 126),Z1996,Z1996⟩,⟨Z2731,(R Z6764 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),(R Z4082 u96 96),(R (R Z7759 u28 28) u92 92),(R u107 Z558 107)⟩,⟨(R Z1382 u28 28),Z5011,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2210 43),Z5660,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2986,(R Z6918 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4468,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,(R (R Z5150 u78 78) u96 96),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R Z5773 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R Z7072 u28 28) u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z7138,(R u65 Z24 65)⟩,⟨Z934,Z4552,Z934,Z934⟩,⟨Z1614,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5814 u62 62) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3612,(R Z7368 u16 16),(R Z192 u72 72)⟩,⟨Z1113,(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),Z1113,Z1113⟩,⟨Z1880,Z5354,Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R Z6278 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3795,Z7557,(R (R Z379 u16 16) u24 24)⟩,⟨Z1281,(R Z4897 u72 72),Z1281,Z1281⟩,⟨Z2048,Z5558,Z2048,Z2048⟩,⟨(R Z2812 u56 56),Z6803,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4150 u78 78) u96 96),Z7798,(R u45 Z625 45)⟩,⟨Z1489,Z5044,Z1489,Z1489⟩,⟨(R u107 Z2236 107),(R (R Z5696 u62 62) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z6950,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R (R Z7205 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z986,Z4628,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5244,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u128 128),Z5846,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z244,Z3652,Z7417,Z244⟩,⟨Z1138,(R (R (R Z4797 u62 62) u72 72) u126 126),Z1138,Z1138⟩,⟨(R u109 Z1931 109),Z5385,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2660 120),(R (R Z6552 u28 28) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z477,Z3860,Z7603,Z477⟩,⟨Z1315,(R (R Z4935 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2080,(R (R Z5596 u62 62) u126 126),Z2080,Z2080⟩,⟨Z2839,Z6850,Z2839,Z2839⟩⟩,⟨⟨(R Z697 u16 16),Z4218,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1515,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z5729,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6997 u28 28) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7281,(R u1 Z100 1)⟩,⟨(R u88 Z1028 88),Z4700,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1775,(R Z5268 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R (R Z5990 u28 28) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3686,Z7454,(R Z296 u72 72)⟩,⟨(R Z1172 u24 24),(R Z4844 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1982,(R (R Z5462 u62 62) u126 126),Z1982,Z1982⟩,⟨(R u49 Z2693 49),(R (R Z6721 u28 28) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4016 u72 72),(R (R Z7736 u28 28) u92 92),(R u43 Z519 43)⟩,⟨Z1351,(R Z4981 u96 96),Z1351,Z1351⟩,⟨Z2175,Z5631,Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z6885 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z776,Z4352,Z776,Z776⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5126 u78 78),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2307 45),(R Z5758 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3252,Z7023,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R Z7328 u16 16),Z159⟩,⟨Z1082,(R Z4737 u72 72),Z1082,Z1082⟩,⟨Z1833,Z5297,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6085,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3741,(R (R Z7512 u28 28) u92 92),Z343⟩,⟨Z1193,(R (R Z4867 u72 72) u96 96),Z1193,Z1193⟩,⟨Z2012,Z5529,Z2012,Z2012⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (R Z6769 u16 16) u28 28) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4090,Z7770,(R Z587 u16 16)⟩,⟨Z1397,(R Z5015 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R Z5664 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2993 u126 126),(R Z6924 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z894,Z4484,Z894,Z894⟩,⟨Z1584,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R Z5778 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3324,Z7086,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z7142,(R u65 Z28 65)⟩,⟨Z959,(R Z4570 u96 96),Z959,Z959⟩,⟨Z1618,(R (R Z5206 u62 62) u126 126),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5821 u62 62) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R Z7384 u16 16),(R u1 Z200 1)⟩,⟨(R u88 Z1123 88),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1885,Z5364,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6314,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7590 u28 28) u92 92),(R u65 Z434 65)⟩,⟨Z1287,(R Z4905 u78 78),Z1287,Z1287⟩,⟨Z2053,Z5569,Z2053,Z2053⟩,⟨(R u120 Z2817 120),Z6811,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4160 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1495,(R (R Z5054 u62 62) u126 126),Z1495,Z1495⟩,⟨(R u107 Z2241 107),(R (R Z5705 u62 62) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),Z6962,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z7246,(R u65 Z63 65)⟩,⟨Z993,Z4645,Z993,Z993⟩,⟨Z1743,(R Z5248 u96 96),Z1743,Z1743⟩,⟨(R u49 Z2496 49),Z5854,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z258,Z3660,(R (R Z7434 u28 28) u92 92),Z258⟩,⟨Z1146,(R Z4817 u72 72),Z1146,Z1146⟩,⟨Z1949,(R (R Z5395 u62 62) u126 126),Z1949,Z1949⟩,⟨(R u120 Z2665 120),Z6574,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z495,Z3875,Z7623,Z495⟩,⟨Z1325,Z4946,Z1325,Z1325⟩,⟨(R u120 Z2087 120),(R (R Z5606 u62 62) u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6854,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4232,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,(R Z5102 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2273 107),Z5735,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),Z7002,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7298 u16 16),(R u65 Z117 65)⟩,⟨Z1042,(R (R Z4704 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1780,(R Z5272 u96 96),Z1780,Z1780⟩,⟨Z2522,Z6034,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3708,Z7458,Z300⟩,⟨(R u88 Z1177 88),(R (R Z4849 u72 72) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1987,(R (R Z5492 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u113 Z2712 113),Z6725,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4042 u62 62) u72 72) u126 126),(R (R Z7741 u28 28) u92 92),(R u107 Z542 107)⟩,⟨(R Z1355 u92 92),(R (R Z4989 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2195,(R (R Z5645 u62 62) u126 126),Z2195,Z2195⟩,⟨Z2950,Z6892,Z2950,Z2950⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4378,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1572,(R Z5137 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R Z5763 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3261 u128 128),Z7032,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3570,(R (R (R Z7354 u16 16) u28 28) u92 92),Z163⟩,⟨Z1090,(R Z4748 u72 72),Z1090,Z1090⟩,⟨Z1850,(R (R Z5310 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z6130 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3760,(R (R Z7526 u28 28) u92 92),(R Z348 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2021,Z5537,Z2021,Z2021⟩,⟨(R u120 Z2764 120),(R Z6777 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z592,Z4104,Z7776,Z592⟩,⟨Z1404,(R Z5020 u96 96),Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2997 u126 126),(R Z6930 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z906,(R (R Z4506 u62 62) u126 126),Z906,Z906⟩,⟨Z1588,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R (R (R Z7178 u16 16) u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z970,(R (R (R Z4582 u62 62) u96 96) u126 126),Z970,Z970⟩,⟨(R Z1622 u96 96),Z5224,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨Z2435,(R (R Z5830 u62 62) u126 126),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R (R Z7401 u28 28) u92 92),(R u65 Z225 65)⟩,⟨Z1128,(R Z4788 u72 72),Z1128,Z1128⟩,⟨Z1889,(R Z5373 u96 96),Z1889,Z1889⟩,⟨Z2648,Z6366,Z2648,Z2648⟩⟩,⟨⟨Z455,Z3820,(R (R Z7594 u28 28) u92 92),Z455⟩,⟨Z1302,(R Z4915 u78 78),Z1302,Z1302⟩,⟨Z2060,(R (R Z5575 u62 62) u126 126),Z2060,Z2060⟩,⟨(R u120 Z2821 120),(R (R Z6840 u28 28) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,(R Z5064 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2245 43),(R Z5711 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3076 u28 28),Z6967,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R (R Z7251 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R (R Z1011 u24 24) u28 28),(R (R Z4668 u62 62) u126 126),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1754,Z5255,Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z5861,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3674,(R (R Z7445 u28 28) u92 92),Z267⟩,⟨Z1161,(R (R Z4828 u72 72) u96 96),Z1161,Z1161⟩,⟨Z1962,(R (R Z5406 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2669,Z6592,Z2669,Z2669⟩⟩,⟨⟨Z505,Z3885,(R (R Z7693 u28 28) u92 92),Z505⟩,⟨(R Z1333 u28 28),(R (R Z4964 u62 62) u126 126),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5610 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6859,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z753,Z4244,Z753,Z753⟩,⟨Z1524,(R Z5108 u78 78),Z1524,Z1524⟩,⟨(R u107 Z2277 107),(R (R Z5745 u62 62) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z7006,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R Z7302 u16 16),(R u65 Z127 65)⟩,⟨Z1057,(R (R Z4722 u62 62) u126 126),Z1057,Z1057⟩,⟨(R u43 Z1789 43),Z5282,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R (R Z6061 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,Z3715,Z7475,Z309⟩,⟨(R u88 Z1181 88),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1992,(R (R Z5506 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z6739,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4052 u78 78),(R (R Z7750 u28 28) u92 92),(R u107 Z551 107)⟩,⟨(R Z1359 u92 92),(R Z5002 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,Z5654,Z2203,Z2203⟩,⟨(R Z2968 u62 62),Z6908,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4416 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z5768 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3271 64),(R (R (R Z7058 u16 16) u28 28) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z177,Z3578,(R (R (R Z7358 u16 16) u28 28) u92 92),Z177⟩,⟨Z1095,(R (R Z4752 u72 72) u78 78),Z1095,Z1095⟩,⟨Z1859,(R Z5330 u96 96),Z1859,Z1859⟩,⟨Z2575,Z6198,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3764,Z7532,Z354⟩,⟨Z1257,(R (R (R Z4881 u62 62) u72 72) u126 126),Z1257,Z1257⟩,⟨Z2032,(R Z5542 u96 96),Z2032,Z2032⟩,⟨(R Z2785 u126 126),Z6786,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z609,Z4120,Z7782,Z609⟩,⟨(R Z1410 u92 92),Z5026,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z5684,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),Z6938,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z924,(R Z4516 u96 96),Z924,Z924⟩,⟨Z1592,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1592,Z1592⟩,⟨(R u45 Z2333 45),Z5796,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R (R Z7128 u28 28) u92 92),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39848 ok39848)
